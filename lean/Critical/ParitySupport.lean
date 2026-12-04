import Critical.Locality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-! Cancel repeated parity coordinates before taking the affine support. -/

namespace Critical

open scoped BigOperators

section Support

variable {Coord : Type*} [DecidableEq Coord]

/-- The coordinates occurring an odd number of times in a list. -/
def oddSupport : List Coord → Finset Coord
  | [] => ∅
  | e :: es =>
    let s := oddSupport es
    if e ∈ s then s.erase e else insert e s

theorem oddSupport_subset_toFinset (es : List Coord) :
    oddSupport es ⊆ es.toFinset := by
  induction es with
  | nil => simp [oddSupport]
  | cons e es ih =>
    intro a ha
    rw [oddSupport] at ha
    split at ha
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _
        (List.mem_toFinset.mp (ih (Finset.mem_of_mem_erase ha))))
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · simp
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _
          (List.mem_toFinset.mp (ih ha)))

theorem oddSupport_card_le (es : List Coord) :
    (oddSupport es).card ≤ es.length :=
  (Finset.card_le_card (oddSupport_subset_toFinset es)).trans (List.toFinset_card_le es)

end Support

/-- Interpret a Boolean bit over the field of two elements. -/
def boolToZMod : Bool → ZMod 2
  | false => 0
  | true => 1

@[simp] theorem boolToZMod_false : boolToZMod false = 0 := rfl

@[simp] theorem boolToZMod_true : boolToZMod true = 1 := rfl

theorem boolToZMod_injective : Function.Injective boolToZMod := by
  intro a b h
  cases a <;> cases b <;> simp_all

@[simp] theorem boolToZMod_xor (a b : Bool) :
    boolToZMod (Bool.xor a b) = boolToZMod a + boolToZMod b := by
  cases a <;> cases b <;> decide

/-- Inverse interpretation of a binary scalar. -/
def zmodToBool (z : ZMod 2) : Bool := decide (z = 1)

@[simp] theorem zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> decide

@[simp] theorem boolToZMod_zmodToBool (z : ZMod 2) : boolToZMod (zmodToBool z) = z := by
  have hlt : z.val < 2 := z.val_lt
  have hval : z.val = 0 ∨ z.val = 1 := by omega
  rcases hval with h | h
  · have hz : z = 0 := (ZMod.val_injective 2) (by exact h)
    rw [hz]
    decide
  · have hz : z = 1 := (ZMod.val_injective 2) (by exact h)
    rw [hz]
    decide

private theorem binary_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem sum_boolToZMod_oddSupport {Coord : Type} [DecidableEq Coord]
    (d : Coord → Bool) (es : List Coord) :
    (∑ e ∈ oddSupport es, boolToZMod (d e)) = boolToZMod (LocalityData.parity d es) := by
  induction es with
  | nil => simp [oddSupport, LocalityData.parity]
  | cons e es ih =>
    rw [oddSupport, LocalityData.parity, boolToZMod_xor, ← ih]
    by_cases h : e ∈ oddSupport es
    · rw [ite_eq_left h]
      rw [← Finset.add_sum_erase (oddSupport es) (fun a => boolToZMod (d a)) h]
      rw [← add_assoc, binary_add_self, zero_add]
    · rw [ite_eq_right h, Finset.sum_insert h]

/-- The reference order contributes the right-hand side of the affine check. -/
def affineParityRhs {Coord : Type} (reference : Coord → Bool) (es : List Coord) : ZMod 2 :=
  boolToZMod (LocalityData.parity reference es)

theorem affineParity_iff {Coord : Type} [DecidableEq Coord]
    (reference desired : Coord → Bool) (es : List Coord) :
    (∑ e ∈ oddSupport es, boolToZMod (desired e)) = affineParityRhs reference es ↔
      LocalityData.parity (fun e => Bool.xor (reference e) (desired e)) es = false := by
  have hsum : boolToZMod (LocalityData.parity (fun e => Bool.xor (reference e) (desired e)) es) =
      affineParityRhs reference es + (∑ e ∈ oddSupport es, boolToZMod (desired e)) := by
    rw [← sum_boolToZMod_oddSupport]
    simp only [boolToZMod_xor, Finset.sum_add_distrib, affineParityRhs,
      sum_boolToZMod_oddSupport]
  constructor
  · intro h
    apply boolToZMod_injective
    rw [hsum, h, binary_add_self, boolToZMod_false]
  · intro h
    rw [h, boolToZMod_false] at hsum
    let r := affineParityRhs reference es
    calc
      (∑ e ∈ oddSupport es, boolToZMod (desired e)) =
          (r + r) + (∑ e ∈ oddSupport es, boolToZMod (desired e)) := by
            rw [binary_add_self, zero_add]
      _ = r + (r + (∑ e ∈ oddSupport es, boolToZMod (desired e))) := by
            rw [add_assoc]
      _ = r := by
        change affineParityRhs reference es +
          (affineParityRhs reference es + (∑ e ∈ oddSupport es, boolToZMod (desired e))) = _
        rw [← hsum, add_zero]

namespace LocalityData

variable {Leaf Left Right Edge : Type} [DecidableEq Leaf] [DecidableEq Edge]

/-- The leaves supporting an edge, viewed as a set. -/
def coordinateLeaves (D : LocalityData Leaf Left Right Edge) (e : Edge) : Finset Leaf :=
  {(D.leaves e).1, (D.leaves e).2}

variable {D : LocalityData Leaf Left Right Edge} {es : List Edge} {S : List Leaf}

omit [DecidableEq Leaf] in
theorem TinyCheck.oddSupport_card_le (hc : D.TinyCheck es S) :
    (oddSupport es).card ≤ 4 :=
  (Critical.oddSupport_card_le es).trans hc.coordinates

theorem TinyCheck.oddSupport_leaves_subset (hc : D.TinyCheck es S) :
    (oddSupport es).biUnion D.coordinateLeaves ⊆ S.toFinset := by
  intro a ha
  obtain ⟨e, he, hleaf⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨h1,h2⟩ := hc.supported e
    (List.mem_toFinset.mp (Critical.oddSupport_subset_toFinset es he))
  rcases (by simpa [coordinateLeaves] using hleaf :
      a = (D.leaves e).1 ∨ a = (D.leaves e).2) with rfl | rfl
  · exact List.mem_toFinset.mpr h1
  · exact List.mem_toFinset.mpr h2

theorem TinyCheck.oddSupport_leaves_card_le (hc : D.TinyCheck es S) :
    ((oddSupport es).biUnion D.coordinateLeaves).card ≤ 4 :=
  (Finset.card_le_card hc.oddSupport_leaves_subset).trans
    ((List.toFinset_card_le S).trans hc.scope)

omit [DecidableEq Leaf] in
/-- A realizable crossing mask satisfies the corresponding affine equation with
    coefficient 1 at each coordinate of the odd support. -/
theorem TinyCheck.affine_holds (hc : D.TinyCheck es S)
    (reference : Edge → Bool) (x : Sum Left Right → Bool) :
    (∑ e ∈ oddSupport es, (1 : ZMod 2) * boolToZMod (Bool.xor (reference e)
      (Bool.xor (x (.inl (D.left e))) (x (.inr (D.right e)))))) =
      affineParityRhs reference es := by
  simp only [one_mul]
  apply (affineParity_iff reference _ es).2
  have hfun : (fun e => Bool.xor (reference e) (Bool.xor (reference e)
      (Bool.xor (x (.inl (D.left e))) (x (.inr (D.right e)))))) =
      (fun e => Bool.xor (x (.inl (D.left e))) (x (.inr (D.right e)))) := by
    funext e
    cases reference e <;> cases x (.inl (D.left e)) <;>
      cases x (.inr (D.right e)) <;> rfl
  rw [hfun]
  exact hc.valid x

omit [DecidableEq Leaf] in
theorem TinyCheck.affine_violated (_hc : D.TinyCheck es S)
    (reference desired : Edge → Bool)
    (hbad : parity (fun e => Bool.xor (reference e) (desired e)) es = true) :
    (∑ e ∈ oddSupport es, (1 : ZMod 2) * boolToZMod (desired e)) ≠
      affineParityRhs reference es := by
  intro h
  have hgood := (affineParity_iff reference desired es).1 (by simpa only [one_mul] using h)
  rw [hbad] at hgood
  contradiction

end LocalityData

end Critical

