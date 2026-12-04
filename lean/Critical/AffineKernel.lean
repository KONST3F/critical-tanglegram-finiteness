module

public import Critical.Threshold
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace Critical

open scoped BigOperators

abbrev BinaryScalar := ZMod 2

/-- Local parity equations, with one support of at most four coordinates and at
most four leaf labels per equation. Each coordinate has two endpoint labels. -/
structure AffineChecks (Coord Check Leaf : Type*) [DecidableEq Leaf] where
  support : Check → Finset Coord
  coefficient : Check → Coord → BinaryScalar
  rhs : Check → BinaryScalar
  endpoints : Coord → Finset Leaf
  endpoints_card : ∀ a, (endpoints a).card = 2
  coefficient_ne_zero : ∀ q a, a ∈ support q → coefficient q a ≠ 0
  support_card : ∀ q, (support q).card ≤ 4
  leaves_card : ∀ q, ((support q).biUnion endpoints).card ≤ 4

namespace AffineChecks

variable {Coord Check Leaf : Type*} [DecidableEq Coord] [DecidableEq Check] [DecidableEq Leaf]

variable (data : AffineChecks Coord Check Leaf)

abbrev Vector (Coord : Type*) := Coord → BinaryScalar

def coordinates (H : Finset Check) : Finset Coord := H.biUnion data.support

def checkLeaves (q : Check) : Finset Leaf := (data.support q).biUnion data.endpoints

def leaves (H : Finset Check) : Finset Leaf := H.biUnion data.checkLeaves

private theorem coordinates_insert (q : Check) (H : Finset Check) :
    data.coordinates (insert q H) = data.support q ∪ data.coordinates H := by
  simp [coordinates, Finset.biUnion_insert]

omit [DecidableEq Coord] in
private theorem leaves_insert (q : Check) (H : Finset Check) :
    data.leaves (insert q H) = data.checkLeaves q ∪ data.leaves H := by
  simp [leaves, Finset.biUnion_insert]

omit [DecidableEq Check] in
private theorem support_subset {H : Finset Check} {q : Check} (h : q ∈ H) :
    data.support q ⊆ data.coordinates H :=
  fun _ ha => Finset.mem_biUnion.mpr ⟨q, h, ha⟩

omit [DecidableEq Check] in
private theorem endpoints_subset {H : Finset Check} {a : Coord}
    (h : a ∈ data.coordinates H) : data.endpoints a ⊆ data.leaves H := by
  intro leaf hleaf
  obtain ⟨q, hq, ha⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨a, ha, hleaf⟩⟩

def evaluation (q : Check) : Vector Coord →ₗ[BinaryScalar] BinaryScalar where
  toFun x := ∑ a ∈ data.support q, data.coefficient q a * x a
  map_add' x y := by
    change (∑ a ∈ data.support q, data.coefficient q a * (x a + y a)) = _
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ a ∈ data.support q, data.coefficient q a * (c * x a)) = _
    simp [Finset.mul_sum, mul_left_comm]

def truncate (S : Finset Coord) : Vector Coord →ₗ[BinaryScalar] Vector Coord where
  toFun x a := if a ∈ S then x a else 0
  map_add' x y := by
    funext a
    by_cases h : a ∈ S <;> simp [h]
  map_smul' c x := by
    funext a
    by_cases h : a ∈ S <;> simp [h]

@[simp] private theorem truncate_apply (S : Finset Coord) (x : Vector Coord) (a : Coord) :
    truncate S x a = if a ∈ S then x a else 0 := rfl

omit [DecidableEq Check] in
private theorem evaluation_truncate (q : Check) (S : Finset Coord)
    (hs : data.support q ⊆ S) (x : Vector Coord) :
    data.evaluation q (truncate S x) = data.evaluation q x := by
  change (∑ a ∈ data.support q, data.coefficient q a * truncate S x a) =
    (∑ a ∈ data.support q, data.coefficient q a * x a)
  exact Finset.sum_congr rfl fun a ha => by simp [hs ha]

/-- Homogeneous solution directions, extended by zero off the active coordinates. -/
def directions (H : Finset Check) : Submodule BinaryScalar (Vector Coord) where
  carrier := {x | (∀ a ∉ data.coordinates H, x a = 0) ∧ (∀ q ∈ H, data.evaluation q x = 0)}
  zero_mem' := by
    exact ⟨fun _ _ => rfl, fun q _ => map_zero (data.evaluation q)⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun a ha => ?_, fun q hq => ?_⟩
    · change x a + y a = 0
      simp [hx.1 a ha, hy.1 a ha]
    · rw [map_add, hx.2 q hq, hy.2 q hq, add_zero]
  smul_mem' c x hx := by
    refine ⟨fun a ha => ?_, fun q hq => ?_⟩
    · change c * x a = 0
      simp [hx.1 a ha]
    · rw [LinearMap.map_smul, hx.2 q hq, smul_zero]

private def oldDirection (H : Finset Check) (q : Check) :
    data.directions (insert q H) →ₗ[BinaryScalar] data.directions H where
  toFun x := ⟨truncate (data.coordinates H) x, fun a ha => by simp [ha], fun z hz => by
    rw [data.evaluation_truncate z (data.coordinates H) (data.support_subset hz)]
    exact x.property.2 z (Finset.mem_insert_of_mem hz)⟩
  map_add' x y := Subtype.ext (map_add (truncate (data.coordinates H)) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (truncate (data.coordinates H)) c x.val)

private def sample (S : Finset Coord) (H : Finset Check) :
    data.directions H →ₗ[BinaryScalar] (↑S → BinaryScalar) where
  toFun x a := x.val a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def indicator (E : Finset Coord) : Vector Coord :=
  fun a => if a ∈ E then 1 else 0

omit [DecidableEq Check] in
def toLocalSystem : LocalSystem Coord Check where
  support := data.support
  accepts q E := data.evaluation q (indicator E) = data.rhs q
  localSupport q X Y h := by
    suffices heval : data.evaluation q (indicator X) = data.evaluation q (indicator Y) by
      rw [heval]
    change (∑ a ∈ data.support q, data.coefficient q a * indicator X a) =
      (∑ a ∈ data.support q, data.coefficient q a * indicator Y a)
    apply Finset.sum_congr rfl
    intro a ha
    have hmem : a ∈ X ↔ a ∈ Y := by
      have hh := Finset.ext_iff.mp h a
      simpa only [Finset.mem_inter, ha, and_true] using hh
    simp [indicator, hmem]

section FiniteCoordinates

variable [Fintype Coord]

noncomputable def dimension (H : Finset Check) : Nat :=
  Module.finrank BinaryScalar (data.directions H)

/-- Discard one new coordinate and recover its value from the new homogeneous
equation. With no new coordinate, projection to the old directions suffices. -/
theorem dimension_insert_le (H : Finset Check) (q : Check) :
    data.dimension (insert q H) ≤
      data.dimension H + ((data.support q \ data.coordinates H).card - 1) := by
  classical
  let new := data.support q \ data.coordinates H
  by_cases hn : new.Nonempty
  · obtain ⟨pivot, hpivot⟩ := hn
    let keep := new.erase pivot
    let embed := (data.oldDirection H q).prod (data.sample keep (insert q H))
    have inj : Function.Injective embed := by
      intro x y heq
      let delta := x - y
      have hzero : embed delta = 0 := by rw [show delta = x - y by rfl, map_sub, heq, sub_self]
      have hOld := congrArg Prod.fst hzero
      have hKeep := congrArg Prod.snd hzero
      have hOff (a : Coord) (ha : a ≠ pivot) : delta.val a = 0 := by
        by_cases hOldA : a ∈ data.coordinates H
        · have hz := congrArg (fun z : data.directions H => z.val a) hOld
          simpa [embed, oldDirection, hOldA] using hz
        · by_cases hs : a ∈ data.support q
          · have hm : a ∈ keep := Finset.mem_erase.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨hs, hOldA⟩⟩
            exact congrFun hKeep ⟨a, hm⟩
          · exact delta.property.1 a (by simp [data.coordinates_insert, hs, hOldA])
      have hp : pivot ∈ data.support q := (Finset.mem_sdiff.mp hpivot).1
      have hrow := delta.property.2 q (Finset.mem_insert_self q H)
      change (∑ a ∈ data.support q, data.coefficient q a * delta.val a) = 0 at hrow
      have hsum : (∑ a ∈ data.support q, data.coefficient q a * delta.val a)
          = data.coefficient q pivot * delta.val pivot := by
        apply Finset.sum_eq_single pivot
        · intro a _ ha
          rw [hOff a ha, mul_zero]
        · exact fun h => (h hp).elim
      rw [hsum] at hrow
      have hPivotZero := (mul_eq_zero.mp hrow).resolve_left (data.coefficient_ne_zero q pivot hp)
      apply sub_eq_zero.mp
      apply Subtype.ext
      funext a
      change delta.val a = 0
      by_cases ha : a = pivot
      · simpa [ha] using hPivotZero
      · exact hOff a ha
    have hdim := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe] at hdim
    simpa only [dimension, keep, Finset.card_erase_of_mem hpivot] using hdim
  · have hEmpty : new = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hSubset : data.support q ⊆ data.coordinates H := by
      intro a ha
      by_contra hna
      have hm : a ∈ new := Finset.mem_sdiff.mpr ⟨ha, hna⟩
      simp [hEmpty] at hm
    have hinj : Function.Injective (data.oldDirection H q) := by
      intro x y hxy
      apply Subtype.ext
      funext a
      by_cases ha : a ∈ data.coordinates H
      · have hz := congrArg (fun z : data.directions H => z.val a) hxy
        simpa [oldDirection, ha] using hz
      · have hout : a ∉ data.coordinates (insert q H) := by
          rw [data.coordinates_insert, Finset.union_eq_right.mpr hSubset]
          exact ha
        rw [x.property.1 a hout, y.property.1 a hout]
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    exact (show data.dimension (insert q H) ≤ data.dimension H from hd).trans (Nat.le_add_right _ _)

omit [DecidableEq Check] [Fintype Coord] in
private theorem coordinates_mono {H J : Finset Check} (h : H ⊆ J) :
    data.coordinates H ⊆ data.coordinates J := by
  intro a ha
  obtain ⟨q, hq, hqa⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨q, h hq, hqa⟩

private theorem insert_growth (H : Finset Check) (q : Check) :
    data.dimension (insert q H) ≤ data.dimension H + 3 ∧
      (data.leaves (insert q H)).card ≤ (data.leaves H).card + 4 := by
  have hr := data.dimension_insert_le H q
  have hc := (Finset.card_le_card
    (Finset.sdiff_subset : data.support q \ data.coordinates H ⊆ data.support q)).trans
      (data.support_card q)
  have hl := Finset.card_union_le (data.checkLeaves q) (data.leaves H)
  have hq := data.leaves_card q
  rw [data.leaves_insert]
  change (data.checkLeaves q).card ≤ 4 at hq
  exact ⟨by omega, by omega⟩

private theorem insert_growth_overlap (H : Finset Check) (q : Check)
    (hOverlap : ∃ a ∈ data.support q, a ∈ data.coordinates H) :
    data.dimension (insert q H) ≤ data.dimension H + 2 ∧
      (data.leaves (insert q H)).card ≤ (data.leaves H).card + 2 := by
  obtain ⟨a, hqa, hHa⟩ := hOverlap
  have hcut : data.support q \ data.coordinates H ⊆ (data.support q).erase a := by
    intro b hb
    obtain ⟨hbs, hbo⟩ := Finset.mem_sdiff.mp hb
    exact Finset.mem_erase.mpr ⟨fun h => hbo (h.symm ▸ hHa), hbs⟩
  have hc := Finset.card_le_card hcut
  rw [Finset.card_erase_of_mem hqa] at hc
  have hq := data.support_card q
  have hr := data.dimension_insert_le H q
  have hInter : data.endpoints a ⊆ data.checkLeaves q ∩ data.leaves H := by
    intro leaf hl
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a, hqa, hl⟩, data.endpoints_subset hHa hl⟩
  have hTwo := Finset.card_le_card hInter
  rw [data.endpoints_card a] at hTwo
  have hUnion := Finset.card_union_add_card_inter (data.checkLeaves q) (data.leaves H)
  have hLeaf := data.leaves_card q
  change (data.checkLeaves q).card ≤ 4 at hLeaf
  rw [data.leaves_insert]
  exact ⟨by omega, by omega⟩

private theorem union_growth_overlap (H J : Finset Check)
    (hOverlap : ∀ q ∈ J, ∃ a ∈ data.support q, a ∈ data.coordinates H) :
    data.dimension (H ∪ J) ≤ data.dimension H + 2 * J.card ∧
      (data.leaves (H ∪ J)).card ≤ (data.leaves H).card + 2 * J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert q J hq ih =>
      have hPrevious := ih (fun z hz => hOverlap z (Finset.mem_insert_of_mem hz))
      obtain ⟨a, hqa, hHa⟩ := hOverlap q (Finset.mem_insert_self q J)
      have hUnionA := data.coordinates_mono (J := H ∪ J) Finset.subset_union_left hHa
      have hInsert := data.insert_growth_overlap (H ∪ J) q ⟨a, hqa, hUnionA⟩
      rw [Finset.union_insert, Finset.card_insert_of_notMem hq]
      exact ⟨by omega, by omega⟩

private abbrev Row (H : Finset Check) :=
  Module.Dual BinaryScalar (data.directions H) × BinaryScalar

private def localRow (H : Finset Check) (origin : Vector Coord) (q : Check) :
    data.Row H :=
  ((data.evaluation q).comp (data.directions H).subtype,
    data.evaluation q (truncate (data.coordinates H) origin) - data.rhs q)

private def evaluateAt (H : Finset Check) (u : data.directions H) :
    data.Row H →ₗ[BinaryScalar] BinaryScalar where
  toFun x := x.1 u + x.2
  map_add' x y := by
    change (x.1 u + y.1 u) + (x.2 + y.2) = (x.1 u + x.2) + (y.1 u + y.2)
    abel
  map_smul' c x := by
    change c * (x.1 u) + c * x.2 = c * (x.1 u + x.2)
    rw [mul_add]

private theorem binary_cases (a : BinaryScalar) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : BinaryScalar, a = 0 ∨ a = 1) a

omit [DecidableEq Check] [Fintype Coord] in
private theorem nonconstant_uses_old (H : Finset Check) (origin : Vector Coord) (q : Check)
    (hzero : data.localRow H origin q ≠ 0)
    (hone : data.localRow H origin q ≠ (0, 1)) :
    ∃ a ∈ data.support q, a ∈ data.coordinates H := by
  by_contra hnone
  have hlinear : (data.localRow H origin q).1 = 0 := by
    ext u
    change (∑ a ∈ data.support q, data.coefficient q a * u.val a) = 0
    apply Finset.sum_eq_zero
    intro a ha
    rw [u.property.1 a (fun h => hnone ⟨a, ha, h⟩), mul_zero]
  rcases binary_cases (data.localRow H origin q).2 with hc | hc
  · exact hzero (Prod.ext hlinear hc)
  · exact hone (Prod.ext hlinear hc)

variable [Fintype Check]

private theorem nextRound (H : Finset Check) (origin : Vector Coord)
    (hOrigin : ∀ q, data.evaluation q origin = data.rhs q) :
    ∃ J : Finset Check, H ⊆ J ∧
      data.dimension J + 1 ≤ max (data.dimension H + 1 + 3) (3 * (data.dimension H + 1)) ∧
      (data.leaves J).card ≤ (data.leaves H).card + max 4 (2 * (data.dimension H + 1)) ∧
      ∀ x : Vector Coord, (∀ a ∉ data.coordinates H, x a = 0) →
        (∀ q ∈ J, data.evaluation q x = data.rhs q) → ∀ q, data.evaluation q x = data.rhs q := by
  obtain ⟨selected, hselected, hselect⟩ :=
    exists_affine_check_selection (K := BinaryScalar) (data.localRow H origin)
      ((0, 1) : data.Row H)
  refine ⟨H ∪ selected, Finset.subset_union_left, ?_, ?_, ?_⟩
  · rcases hselected with ⟨q, rfl, _⟩ | ⟨hSize, hall⟩
    · rw [Finset.union_singleton]
      have h := (data.insert_growth H q).1
      exact (by omega : data.dimension (insert q H) + 1 ≤ data.dimension H + 1 + 3)
        |>.trans (le_max_left _ _)
    · have hDimRow : Module.finrank BinaryScalar (data.Row H) = data.dimension H + 1 := by
        rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]
        rfl
      rw [hDimRow] at hSize
      have h := (data.union_growth_overlap H selected
        (fun q hq => data.nonconstant_uses_old H origin q (hall q hq).1 (hall q hq).2)).1
      exact (by omega : data.dimension (H ∪ selected) + 1 ≤ 3 * (data.dimension H + 1))
        |>.trans (le_max_right _ _)
  · rcases hselected with ⟨q, rfl, _⟩ | ⟨hSize, hall⟩
    · rw [Finset.union_singleton]
      exact (data.insert_growth H q).2.trans (Nat.add_le_add_left (le_max_left _ _) _)
    · have hDimRow : Module.finrank BinaryScalar (data.Row H) = data.dimension H + 1 := by
        rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]
        rfl
      rw [hDimRow] at hSize
      have h := (data.union_growth_overlap H selected
        (fun q hq => data.nonconstant_uses_old H origin q (hall q hq).1 (hall q hq).2)).2
      exact h.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left 2 hSize).trans (le_max_right _ _)) _)
  · intro x hx hX
    let base := truncate (data.coordinates H) origin
    have hBase (q : Check) (hq : q ∈ H) : data.evaluation q base = data.rhs q := by
      rw [show base = truncate (data.coordinates H) origin by rfl,
        data.evaluation_truncate q _ (data.support_subset hq)]
      exact hOrigin q
    have hDir : x - base ∈ data.directions H := by
      refine ⟨fun a ha => ?_, fun q hq => ?_⟩
      · change x a - base a = 0
        simp [hx a ha, base, ha]
      · rw [map_sub, hX q (Finset.mem_union_left _ hq), hBase q hq, sub_self]
    let u : data.directions H := ⟨x - base, hDir⟩
    have hEval (q : Check) : data.evaluateAt H u (data.localRow H origin q) =
        data.evaluation q x - data.rhs q := by
      change data.evaluation q (x - base) + (data.evaluation q base - data.rhs q) = _
      rw [map_sub]
      abel
    have hOne : data.evaluateAt H u (0, 1) = 1 := by
      simp [evaluateAt]
    have hz (q : Check) (hq : q ∈ selected) :
        data.evaluateAt H u (data.localRow H origin q) = 0 := by
      rw [hEval, hX q (Finset.mem_union_right _ hq), sub_self]
    intro q
    have hh := hselect (data.evaluateAt H u) hOne hz q
    rw [hEval] at hh
    exact sub_eq_zero.mp hh

omit [DecidableEq Check] [Fintype Coord] [Fintype Check] in
private theorem dimension_empty : data.dimension ∅ = 0 := by
  have h : data.directions ∅ = ⊥ := by
    ext x
    constructor
    · intro hx
      rw [Submodule.mem_bot]
      funext a
      exact hx.1 a (by simp [coordinates])
    · intro hx
      rw [Submodule.mem_bot] at hx
      rw [hx]
      exact (data.directions ∅).zero_mem
  rw [dimension, h, finrank_bot]

/-- Every sparse assignment satisfying the retained checks can be lifted by
deleting coordinates. The retained checks use at most the stated number of leaves. -/
theorem exists_affine_kernel (origin : Vector Coord)
    (hOrigin : ∀ q, data.evaluation q origin = data.rhs q) (r : Nat) (hr : 0 < r) :
    ∃ (W : Finset Leaf) (H : Finset Check),
      W.card ≤ 4 * 3 ^ (r - 1) ∧ (∀ q ∈ H, data.checkLeaves q ⊆ W) ∧
      ∀ X, X.card < r → data.toLocalSystem.AcceptsOnly H X →
        ∃ Y, Y ⊆ X ∧ data.toLocalSystem.Accepts Y := by
  classical
  choose step hStep using (fun H => data.nextRound H origin hOrigin)
  let stages : Nat → Finset Check := Nat.rec ∅ (fun _ H => step H)
  have hNext (j : Nat) : stages (j + 1) = step (stages j) := rfl
  have hNested (j : Nat) : stages j ⊆ stages (j + 1) := by
    rw [hNext]
    exact (hStep (stages j)).1
  have hZero (j : Nat) (X : Finset Coord) (hX : X ⊆ data.coordinates (stages j))
      (hp : data.toLocalSystem.AcceptsOnly (stages (j + 1)) X) :
      data.toLocalSystem.Accepts X := by
    rw [hNext] at hp
    apply (hStep (stages j)).2.2.2 (indicator X)
    · intro a ha
      have hn : a ∉ X := fun h => ha (hX h)
      simp [indicator, hn]
    · exact hp
  let D (j : Nat) := data.dimension (stages (j + 1)) + 1
  let N (j : Nat) := (data.leaves (stages (j + 1))).card
  have hD (j : Nat) : D (j + 1) ≤ max (D j + 3) (3 * D j) := by
    simpa only [D, hNext (j + 1)] using (hStep (stages (j + 1))).2.1
  have hN (j : Nat) : N (j + 1) ≤ N j + max 4 (2 * D j) := by
    simpa only [N, D, hNext (j + 1)] using (hStep (stages (j + 1))).2.2.1
  have hD0 : D 0 ≤ 4 := by
    have h := (hStep ∅).2.1
    simpa [D, stages, data.dimension_empty] using h
  have hN0 : N 0 ≤ 4 := by
    have h := (hStep ∅).2.2.1
    simpa [N, stages, leaves, data.dimension_empty] using h
  have hBounds := affine_round_bounds D N hD0 hN0 hD hN
  refine ⟨data.leaves (stages r), stages r, ?_, ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    simpa [N] using (hBounds s).2
  · intro q hq a ha
    exact Finset.mem_biUnion.mpr ⟨q, hq, ha⟩
  · exact staged_lift data.toLocalSystem stages (data.coordinates ∘ stages) hNested
      (fun _ _ hq => data.support_subset hq) hZero r

/-- A restriction that inherits supported checks preserves all assignments of
weight below the threshold up to deleting coordinates. -/
theorem exists_affine_restriction [Nonempty Leaf] (origin : Vector Coord)
    (hOrigin : ∀ q, data.evaluation q origin = data.rhs q) (r : Nat) (hr : 0 < r)
    (restricted : Finset Leaf → Finset Coord → Prop)
    (hinherits : ∀ W X q, restricted W X → data.checkLeaves q ⊆ W →
      data.toLocalSystem.accepts q X) :
    ∃ W : Finset Leaf, W.Nonempty ∧ W.card ≤ 4 * 3 ^ (r - 1) ∧
      ∀ X, X.card < r → restricted W X → ∃ Y, Y ⊆ X ∧ data.toLocalSystem.Accepts Y := by
  obtain ⟨W, H, hSize, hCover, hLift⟩ := data.exists_affine_kernel origin hOrigin r hr
  have recover (W' : Finset Leaf) (hWW' : W ⊆ W') :
      ∀ X, X.card < r → restricted W' X → ∃ Y, Y ⊆ X ∧ data.toLocalSystem.Accepts Y := by
    intro X hCard hRes
    apply hLift X hCard
    exact fun q hq => hinherits W' X q hRes ((hCover q hq).trans hWW')
  by_cases hn : W.Nonempty
  · exact ⟨W, hn, hSize, recover W Finset.Subset.rfl⟩
  · obtain ⟨leaf⟩ : Nonempty Leaf := inferInstance
    have hEmpty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hPow : 1 ≤ 3 ^ (r - 1) := Nat.pow_pos (by decide)
    refine ⟨{leaf}, Finset.singleton_nonempty _, ?_, recover {leaf} ?_⟩
    · simp only [Finset.card_singleton]
      omega
    · rw [hEmpty]
      exact Finset.empty_subset _

theorem critical_leaf_bound_of_affine [Fintype Leaf] [Nonempty Leaf] (origin : Vector Coord)
    (hOrigin : ∀ q, data.evaluation q origin = data.rhs q) (r : Nat) (hr : 0 < r)
    (restricted : Finset Leaf → Finset Coord → Prop)
    (hinherits : ∀ W X q, restricted W X → data.checkLeaves q ⊆ W →
      data.toLocalSystem.accepts q X)
    (hNo : ∀ X, X.card < r → ¬ data.toLocalSystem.Accepts X)
    (hcritical : ∀ W : Finset Leaf, W.Nonempty → W ≠ Finset.univ →
      ∃ X, X.card < r ∧ restricted W X) :
    Fintype.card Leaf ≤ 4 * 3 ^ (r - 1) := by
  obtain ⟨W, hWne, hWsize, hLift⟩ := data.exists_affine_restriction origin hOrigin r hr
    restricted hinherits
  have hWhole : W = Finset.univ := by
    by_contra hn
    obtain ⟨X, hCard, hRes⟩ := hcritical W hWne hn
    obtain ⟨Y, hSub, hY⟩ := hLift X hCard hRes
    exact hNo Y ((Finset.card_le_card hSub).trans_lt hCard) hY
  simpa [hWhole] using hWsize

end FiniteCoordinates

end AffineChecks

end Critical
