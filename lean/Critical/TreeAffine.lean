import Critical.AffineKernel
import Critical.CriticalBound
import Critical.ParitySupport
import Mathlib.Data.Fintype.Powerset

/-! The finite affine check system of a concrete binary tanglegram. -/

namespace Critical

open Tanglegrams
open scoped BigOperators

/-- Two local check certificates are identified if they give the same support
    and right-hand side. The certificate is kept only as a proposition. -/
def IsTreeAffineCheck (T : Tanglegram) (q : Finset (PairEdge T) × ZMod 2) : Prop :=
  ∃ (es : List (PairEdge T)) (S : List Nat), (treeLocality T).TinyCheck es S ∧
    q.1 = oddSupport es ∧ q.2 = affineParityRhs (referenceMask T) es

abbrev TreeAffineCheck (T : Tanglegram) :=
  {q : Finset (PairEdge T) × ZMod 2 // IsTreeAffineCheck T q}

noncomputable instance (T : Tanglegram) : Fintype (TreeAffineCheck T) :=
  Fintype.ofFinite _

theorem coordinateLeaves_tree (T : Tanglegram) (e : PairEdge T) :
    (treeLocality T).coordinateLeaves e = e.val := by
  exact (pairLabels_spec e).2.symm

/-- At every retained coordinate this system has scalar coefficient one. -/
noncomputable def treeAffine (T : Tanglegram) :
    AffineChecks (PairEdge T) (TreeAffineCheck T) Nat where
  support q := q.val.1
  coefficient q e := if e ∈ q.val.1 then 1 else 0
  rhs q := q.val.2
  endpoints e := e.val
  endpoints_card e := (Finset.mem_powersetCard.mp e.property).2
  coefficient_ne_zero q e he := by simp [he]
  support_card q := by
    obtain ⟨es,S,hc,hs,_⟩ := q.property
    rw [hs]
    exact hc.oddSupport_card_le
  leaves_card q := by
    obtain ⟨es,S,hc,hs,_⟩ := q.property
    rw [hs]
    have hf : (treeLocality T).coordinateLeaves = fun e => e.val :=
      funext (coordinateLeaves_tree T)
    rw [← hf]
    exact hc.oddSupport_leaves_card_le

theorem treeAffine_evaluation (T : Tanglegram) (q : TreeAffineCheck T)
    (z : PairEdge T → ZMod 2) :
    (treeAffine T).evaluation q z = ∑ e ∈ q.val.1, z e := by
  change (∑ e ∈ q.val.1, (if e ∈ q.val.1 then 1 else 0) * z e) = _
  apply Finset.sum_congr rfl
  intro e he
  simp [he]

/-- Every equation obtained from the finite system's checks is met by
    the reference crossing vector. -/
noncomputable def treeAffineOrigin (T : Tanglegram) (e : PairEdge T) : ZMod 2 :=
  boolToZMod (referenceMask T e)

theorem treeAffine_origin_satisfies (T : Tanglegram) (q : TreeAffineCheck T) :
    (treeAffine T).evaluation q (treeAffineOrigin T) = (treeAffine T).rhs q := by
  obtain ⟨es,S,hc,hs,hr⟩ := q.property
  rw [treeAffine_evaluation]
  change (∑ e ∈ q.val.1, boolToZMod (referenceMask T e)) = q.val.2
  rw [hs, hr, sum_boolToZMod_oddSupport]
  rfl

/-- The finite affine system and the full exact Boolean mask have the same
    solution vectors, after interpreting every scalar as its Boolean bit. -/
theorem treeAffine_complete (T : Tanglegram) (z : PairEdge T → ZMod 2) :
    (∀ q : TreeAffineCheck T, (treeAffine T).evaluation q z = (treeAffine T).rhs q) ↔
      (treeLocality T).Feasible (fun e => Bool.xor (referenceMask T e) (zmodToBool (z e))) := by
  rw [LocalityData.feasible_iff_tinyChecks]
  constructor
  · intro hz es S hc
    let q : TreeAffineCheck T :=
      ⟨(oddSupport es, affineParityRhs (referenceMask T) es), es, S, hc, rfl, rfl⟩
    have hq := hz q
    rw [treeAffine_evaluation] at hq
    change (∑ e ∈ oddSupport es, z e) = affineParityRhs (referenceMask T) es at hq
    exact (affineParity_iff (referenceMask T) (fun e => zmodToBool (z e)) es).mp
      (by simpa only [boolToZMod_zmodToBool] using hq)
  · intro hz q
    obtain ⟨es,S,hc,hs,hr⟩ := q.property
    rw [treeAffine_evaluation]
    change (∑ e ∈ q.val.1, z e) = q.val.2
    rw [hs, hr]
    exact (by simpa only [boolToZMod_zmodToBool] using
      (affineParity_iff (referenceMask T) (fun e => zmodToBool (z e)) es).mpr (hz es S hc))

/-- The binary vector of a given set of crossing pairs. -/
def maskVector {T : Tanglegram} (X : Finset (PairEdge T)) (e : PairEdge T) : ZMod 2 :=
  boolToZMod (decide (e ∈ X))

theorem treeAffine_accepts_iff (T : Tanglegram) (X : Finset (PairEdge T)) :
    (∀ q : TreeAffineCheck T, (treeAffine T).evaluation q (maskVector X) =
      (treeAffine T).rhs q) ↔ RestrictedLayout T T.labels X := by
  rw [← feasible_iff_exact_layout]
  change _ ↔ (treeLocality T).Feasible (fun e => Bool.xor (referenceMask T e) (decide (e ∈ X)))
  simpa only [maskVector, zmodToBool_boolToZMod, maskDifference] using
    treeAffine_complete T (maskVector X)

private theorem xor_decode {base left right bit : Bool}
    (h : Bool.xor left right = Bool.xor base bit) :
    bit = Bool.xor base (Bool.xor left right) := by
  cases base <;> cases left <;> cases right <;> cases bit <;> simp_all

theorem treeAffine_checkLeaves_subset (T : Tanglegram) (q : TreeAffineCheck T) :
    (treeAffine T).checkLeaves q ⊆ T.labels := by
  intro a ha
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp ha
  exact edge_subset e he

theorem treeAffine_leaves_subset (T : Tanglegram) (H : Finset (TreeAffineCheck T)) :
    (treeAffine T).leaves H ⊆ T.labels := by
  classical
  intro a ha
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp ha
  exact treeAffine_checkLeaves_subset T q hq

/-- A check is required on a restriction as soon as the endpoints of its
    odd support survive. Discarded even occurrences need not survive. -/
theorem treeAffine_supported_check (T : Tanglegram) (W : Finset Nat)
    (X : Finset (PairEdge T)) (q : TreeAffineCheck T)
    (h : RestrictedLayout T W X) (hq : (treeAffine T).checkLeaves q ⊆ W) :
    (treeAffine T).evaluation q (maskVector X) = (treeAffine T).rhs q := by
  obtain ⟨x, hx⟩ := (feasibleOn_iff_restrictedLayout T W X).mpr h
  obtain ⟨es,S,hc,hs,hr⟩ := q.property
  rw [treeAffine_evaluation]
  change (∑ e ∈ q.val.1, boolToZMod (decide (e ∈ X))) = q.val.2
  rw [hr]
  calc
    (∑ e ∈ q.val.1, boolToZMod (decide (e ∈ X))) =
        ∑ e ∈ q.val.1, boolToZMod (Bool.xor (referenceMask T e)
          (Bool.xor (x (.inl (leftCut e))) (x (.inr (rightCut e))))) := by
      apply Finset.sum_congr rfl
      intro e he
      have hsub : e.val ⊆ W := by
        intro a ha
        exact hq (Finset.mem_biUnion.mpr ⟨e, he, ha⟩)
      have hon : EdgeOn (treeLocality T).leaves W.toList e := by
        change (pairLabels e).1 ∈ W.toList ∧ (pairLabels e).2 ∈ W.toList
        exact (edge_support_iff e).mpr (by simpa using hsub)
      exact congrArg boolToZMod (xor_decode (hx e hon))
    _ = affineParityRhs (referenceMask T) es := by
      rw [hs]
      simpa only [treeLocality, one_mul] using hc.affine_holds (referenceMask T) x

theorem treeAffine_pruned_layout_satisfies (T U : Tanglegram) (W : Finset Nat)
    (hl : T.left.prune W = some U.left) (hr : T.right.prune W = some U.right)
    {l : Tanglegram.Layout} (hlayout : l ∈ U.layouts) (X : Finset (PairEdge T))
    (hMask : ∀ e : PairEdge T, e.val ⊆ W → (e.val ∈ U.crossings l ↔ e ∈ X))
    (q : TreeAffineCheck T) (hq : (treeAffine T).checkLeaves q ⊆ W) :
    (treeAffine T).evaluation q (maskVector X) = (treeAffine T).rhs q := by
  apply treeAffine_supported_check T W X q _ hq
  rw [pruned_layouts T U W hl hr] at hlayout
  obtain ⟨base, hb, rfl⟩ := Finset.mem_image.mp hlayout
  refine ⟨base, hb, ?_⟩
  intro e he
  have hc := hMask e he
  rw [pruned_crossings T U W hl hb] at hc
  simpa only [crossingsOn, Finset.mem_filter, he, and_true] using hc

theorem maskVector_eq_indicator {T : Tanglegram} (X : Finset (PairEdge T)) :
    maskVector X = AffineChecks.indicator X := by
  funext e
  by_cases h : e ∈ X <;> simp [maskVector, AffineChecks.indicator, h]

/-- The retained leaves work simultaneously for every restricted crossing
    set below the threshold. A full layout can use a subset of that set. -/
theorem exists_tree_affine_restriction (T : Tanglegram) (r : Nat) (hr : 0 < r) :
    ∃ W : Finset Nat, W ⊆ T.labels ∧ W.Nonempty ∧ W.card ≤ 4 * 3 ^ (r - 1) ∧
      ∀ X : Finset (PairEdge T), X.card < r → RestrictedLayout T W X →
        ∃ Y, Y ⊆ X ∧ RestrictedLayout T T.labels Y := by
  classical
  obtain ⟨U, H, hSize, hCover, hLift⟩ := (treeAffine T).exists_affine_kernel
    (treeAffineOrigin T) (treeAffine_origin_satisfies T) r hr
  let W := U ∩ T.labels
  have recover (Z : Finset Nat) (hWZ : W ⊆ Z) :
      ∀ X : Finset (PairEdge T), X.card < r → RestrictedLayout T Z X →
        ∃ Y, Y ⊆ X ∧ RestrictedLayout T T.labels Y := by
    intro X hX hLayout
    have hAccept : (treeAffine T).toLocalSystem.AcceptsOnly H X := by
      intro q hq
      have hqZ : (treeAffine T).checkLeaves q ⊆ Z := by
        apply Finset.Subset.trans _ hWZ
        exact Finset.subset_inter (hCover q hq) (treeAffine_checkLeaves_subset T q)
      change (treeAffine T).evaluation q (AffineChecks.indicator X) = (treeAffine T).rhs q
      rw [← maskVector_eq_indicator]
      exact treeAffine_supported_check T Z X q hLayout hqZ
    obtain ⟨Y, hSub, hY⟩ := hLift X hX hAccept
    refine ⟨Y, hSub, (treeAffine_accepts_iff T Y).mp ?_⟩
    intro q
    rw [maskVector_eq_indicator]
    exact hY q
  by_cases hW : W.Nonempty
  · exact ⟨W, Finset.inter_subset_right, hW,
      (Finset.card_le_card Finset.inter_subset_left).trans hSize,
      recover W Finset.Subset.rfl⟩
  · obtain ⟨a, ha⟩ := T.left.leafLabels_nonempty
    have hEmpty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty _, ?_,
      recover {a} ?_⟩
    · have hp : 0 < 3 ^ (r - 1) := Nat.pow_pos (by decide)
      simp only [Finset.card_singleton]
      omega
    · rw [hEmpty]
      exact Finset.empty_subset _

end Critical

