import Std

/-!
# Locality of an exact edge mask

The endpoint graph is a labelled bipartite multigraph. Each edge represents a
leaf pair. This file gives a local-to-global theorem for a rank-decreasing
system of parent edges, parallel copies and four-leaf squares.
-/

namespace Critical

variable {Leaf Left Right Edge : Type}

def EdgeOn (leaves : Edge → Leaf × Leaf) (S : List Leaf) (e : Edge) : Prop :=
  (leaves e).1 ∈ S ∧ (leaves e).2 ∈ S

/-- The non-parent cases in a triangular elimination of the cycle equations. -/
inductive EdgeReduction (leaves : Edge → Leaf × Leaf)
    (left : Edge → Left) (right : Edge → Right) (rank : Edge → Nat)
    (parentEdge : Edge → Prop) (e : Edge) : Prop
  | parent : parentEdge e → EdgeReduction leaves left right rank parentEdge e
  | parallel (a : Edge) : left a = left e → right a = right e →
      rank a < rank e → EdgeReduction leaves left right rank parentEdge e
  | square (a b c : Edge) : left a = left e → right b = right e →
      right a = right c → left b = left c →
      rank a < rank e → rank b < rank e → rank c < rank e →
      (∃ S : List Leaf, S.length ≤ 4 ∧ EdgeOn leaves S e ∧
        EdgeOn leaves S a ∧ EdgeOn leaves S b ∧ EdgeOn leaves S c) →
      EdgeReduction leaves left right rank parentEdge e

structure LocalityData (Leaf Left Right Edge : Type) where
  leaves : Edge → Leaf × Leaf
  left : Edge → Left
  right : Edge → Right
  vertexRank : Sum Left Right → Nat
  edgeRank : Edge → Nat
  parent : Sum Left Right → Option (Edge × Sum Left Right)
  parent_decreases : ∀ {x e y}, parent x = some (e, y) → vertexRank y < vertexRank x
  parent_incident : ∀ {x e y}, parent x = some (e, y) →
    (x = .inl (left e) ∧ y = .inr (right e)) ∨
      (x = .inr (right e) ∧ y = .inl (left e))
  reduce : ∀ e, EdgeReduction leaves left right edgeRank
    (fun e => ∃ x y, parent x = some (e,y)) e

namespace LocalityData

variable (D : LocalityData Leaf Left Right Edge)

def Satisfies (d : Edge → Bool) (x : Sum Left Right → Bool) (e : Edge) : Prop :=
  Bool.xor (x (.inl (D.left e))) (x (.inr (D.right e))) = d e

def Feasible (d : Edge → Bool) : Prop :=
  ∃ x : Sum Left Right → Bool, ∀ e, D.Satisfies d x e

def FeasibleOn (d : Edge → Bool) (S : List Leaf) : Prop :=
  ∃ x : Sum Left Right → Bool, ∀ e, EdgeOn D.leaves S e → D.Satisfies d x e

/-- Sum of the selected coordinates over the field of two elements. -/
def parity (d : Edge → Bool) : List Edge → Bool
  | [] => false
  | e :: es => Bool.xor (d e) (parity d es)

/-- A homogeneous edge equation and a scope on which it is mandatory. -/
structure TinyCheck (es : List Edge) (S : List Leaf) : Prop where
  coordinates : es.length ≤ 4
  scope : S.length ≤ 4
  supported : ∀ e ∈ es, EdgeOn D.leaves S e
  valid : ∀ x : Sum Left Right → Bool,
    parity (fun e => Bool.xor (x (.inl (D.left e))) (x (.inr (D.right e)))) es = false

private theorem parity_congr (d d' : Edge → Bool) {es : List Edge}
    (h : ∀ e ∈ es, d e = d' e) : parity d es = parity d' es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [parity]
    rw [h e (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem TinyCheck.of_feasibleOn {d : Edge → Bool} {es : List Edge} {S : List Leaf}
    (hc : D.TinyCheck es S) (h : D.FeasibleOn d S) : parity d es = false := by
  obtain ⟨x, hx⟩ := h
  refine (parity_congr _ _ (fun e he => (hx e (hc.supported e he)).symm)).trans ?_
  exact hc.valid x

private def potential (d : Edge → Bool) (x : Sum Left Right) : Bool :=
  match _h : D.parent x with
  | none => false
  | some (e, y) => Bool.xor (d e) (potential d y)
termination_by D.vertexRank x
decreasing_by exact D.parent_decreases _h

private theorem leftCancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem rightCancel (a b : Bool) : Bool.xor b (Bool.xor a b) = a := by
  cases a <;> cases b <;> rfl

private theorem squareIdentity (u v x y : Bool) :
    Bool.xor u v =
      Bool.xor (Bool.xor u y) (Bool.xor (Bool.xor x v) (Bool.xor x y)) := by
  cases u <;> cases v <;> cases x <;> cases y <;> rfl

private theorem xor_zero_eq {a b : Bool} (h : Bool.xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem parallelCheck (e a : Edge)
    (hl : D.left a = D.left e) (hr : D.right a = D.right e) :
    D.TinyCheck [e,a] [(D.leaves e).1, (D.leaves e).2, (D.leaves a).1, (D.leaves a).2] := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro j hj
    rcases (by simpa using hj : j = e ∨ j = a) with rfl | rfl <;> simp [EdgeOn]
  · intro x
    simp [parity, hl, hr]

private theorem squareCheck (e a b c : Edge)
    (ha : D.left a = D.left e) (hb : D.right b = D.right e)
    (hac : D.right a = D.right c) (hbc : D.left b = D.left c)
    {S : List Leaf} (hscope : S.length ≤ 4) (heS : EdgeOn D.leaves S e)
    (haS : EdgeOn D.leaves S a) (hbS : EdgeOn D.leaves S b) (hcS : EdgeOn D.leaves S c) :
    D.TinyCheck [e,a,b,c] S := by
  refine ⟨by simp, hscope, ?_, ?_⟩
  · intro j hj
    rcases (by simpa using hj : j = e ∨ j = a ∨ j = b ∨ j = c) with
      rfl | rfl | rfl | rfl
    · exact heS
    · exact haS
    · exact hbS
    · exact hcS
  · intro f
    simp only [parity, Bool.xor_false, ha, hb, hac, hbc]
    rw [← squareIdentity]
    simp

private theorem potential_parent (d : Edge → Bool) {x y : Sum Left Right} {e : Edge}
    (h : D.parent x = some (e,y)) : D.Satisfies d (D.potential d) e := by
  have hp : D.potential d x = Bool.xor (d e) (D.potential d y) := by
    rw [potential, h]
  rcases D.parent_incident h with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · rw [hl, hr] at hp
    rw [Satisfies, hp]
    exact leftCancel _ _
  · rw [hl, hr] at hp
    rw [Satisfies, hp]
    exact rightCancel _ _

private theorem potential_satisfies (d : Edge → Bool)
    (hlocal : ∀ es S, D.TinyCheck es S → parity d es = false) (e : Edge) :
    D.Satisfies d (D.potential d) e := by
  rcases D.reduce e with h | ⟨a, hl, hr, hlt⟩ |
    ⟨a, b, c, ha, hb, hac, hbc, hta, htb, htc, hscope⟩
  · rcases h with ⟨x, y, hxy⟩
    exact D.potential_parent d hxy
  · have h : Bool.xor (d e) (d a) = false := by
      simpa only [parity, Bool.xor_false] using hlocal _ _ (D.parallelCheck e a hl hr)
    have hvalues : d a = d e := (xor_zero_eq h).symm
    have hpa := potential_satisfies d hlocal a
    unfold Satisfies at hpa ⊢
    rw [hl, hr, hvalues] at hpa
    exact hpa
  · obtain ⟨S, hS, heS, haS, hbS, hcS⟩ := hscope
    have h : Bool.xor (d e) (Bool.xor (d a) (Bool.xor (d b) (d c))) = false := by
      simpa only [parity, Bool.xor_false] using
        hlocal _ _ (D.squareCheck e a b c ha hb hac hbc hS heS haS hbS hcS)
    have hvalues := xor_zero_eq h
    have hpa := potential_satisfies d hlocal a
    have hpb := potential_satisfies d hlocal b
    have hpc := potential_satisfies d hlocal c
    unfold Satisfies at hpa hpb hpc ⊢
    rw [hvalues, ← hpa, ← hpb, ← hpc, ha, hb, hac, hbc]
    exact squareIdentity _ _ _ _
termination_by D.edgeRank e
decreasing_by all_goals assumption

/-- The valid homogeneous checks on up to four coordinates determine feasibility. -/
theorem feasible_iff_tinyChecks (d : Edge → Bool) :
    D.Feasible d ↔ ∀ es S, D.TinyCheck es S → parity d es = false := by
  constructor
  · rintro ⟨x, hx⟩ es S hc
    exact hc.of_feasibleOn D ⟨x, fun e _ => hx e⟩
  · intro h
    exact ⟨D.potential d, D.potential_satisfies d h⟩

/-- A failed exact mask has a parity witness on at most four coordinates
    whose leaf endpoints belong to a scope of at most four leaves. -/
theorem infeasible_tinyCheck (d : Edge → Bool) (h : ¬ D.Feasible d) :
    ∃ es S, D.TinyCheck es S ∧ parity d es = true := by
  classical
  apply Classical.byContradiction
  intro hn
  exact h ((D.feasible_iff_tinyChecks d).2 (by
    intro es S hc
    cases hd : parity d es
    · rfl
    · exact False.elim (hn ⟨es, S, hc, hd⟩)))

/-- Exact, possibly nonzero, masks are determined by scopes of four leaves. -/
theorem exactMask_local (d : Edge → Bool) :
    D.Feasible d ↔ ∀ S : List Leaf, S.length ≤ 4 → D.FeasibleOn d S := by
  constructor
  · rintro ⟨x, hx⟩ S _
    exact ⟨x, fun e _ => hx e⟩
  · intro h
    exact (D.feasible_iff_tinyChecks d).2
      (fun es S hc => hc.of_feasibleOn D (h S hc.scope))

/-- The reference mask may originate from arbitrary orders of children. -/
theorem crossingMask_local (reference desired : Edge → Bool) :
    D.Feasible (fun e => Bool.xor (reference e) (desired e)) ↔
      ∀ S : List Leaf, S.length ≤ 4 →
        D.FeasibleOn (fun e => Bool.xor (reference e) (desired e)) S :=
  D.exactMask_local _

end LocalityData

end Critical

