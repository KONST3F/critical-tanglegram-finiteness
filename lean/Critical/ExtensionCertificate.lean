import Critical.ExtensionBounds

/-! A bound in terms of the number of minimum crossing masks on a core. -/

namespace Critical

open Tanglegrams
open scoped BigOperators

/-- Every optimum of the core can be excluded by a separate test on at most
two new labels once the number of new labels exceeds four. For a critical
instance, those excluding tests must jointly cover all the new labels. -/
theorem critical_new_labels_card_le (T : Tanglegram) (q : Nat) (W : Finset Nat)
    (hc : RCritical (q + 1) T) (hW : W ⊆ T.labels) (hcost : crossingNumberOn T W = q)
    (Ω : Finset (Finset (PairEdge T)))
    (hΩ : ∀ X, X ∈ Ω ↔ X.card ≤ q ∧ (∀ e ∈ X, e.val ⊆ W) ∧ RestrictedLayout T W X) :
    (T.labels \ W).card ≤ max 4 (2 * Ω.card) := by
  classical
  let D := T.labels \ W
  have hcover : W ∪ D = T.labels := by
    rw [Finset.union_sdiff_self_eq_union, Finset.union_eq_right.mpr hW]
  by_cases hsmall : D.card ≤ 4
  · exact hsmall.trans (le_max_left _ _)
  have hcheap (J : Finset Nat) (hJD : J ⊆ D) (hne : J ≠ D) : crossingNumberOn T (W ∪ J) ≤ q := by
    have hsub : W ∪ J ⊆ T.labels := by
      rw [← hcover]
      exact Finset.union_subset_union (subset_refl W) hJD
    have hneq : W ∪ J ≠ T.labels := by
      intro heq
      apply hne
      apply Finset.Subset.antisymm hJD
      intro a ha
      obtain ⟨haT, haW⟩ := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp (heq.symm ▸ haT)).resolve_left haW
    rcases (W ∪ J).eq_empty_or_nonempty with hEmpty | hNonempty
    · rw [hEmpty, crossingNumberOn_empty_eq_zero]
      exact Nat.zero_le _
    · exact Nat.le_of_lt_succ (hc.2.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩) hNonempty)
  have hnear (J : Finset Nat) (hJD : J ⊆ D) (hsize : J.card ≤ 4) :
      crossingNumberOn T (W ∪ J) ≤ q :=
    hcheap J hJD (fun heq => hsmall (heq ▸ hsize))
  have hfail : ¬ ∃ X ∈ Ω, ∀ J : Finset Nat, J ⊆ D → J.card ≤ 2 → RestrictedLayout T (W ∪ J) X := by
    rw [← crossingNumber_le_iff_some_core_mask_passes T W D q Ω hcover hcost hΩ hnear]
    exact Nat.not_le_of_lt hc.2.1
  have hbad (X : {X // X ∈ Ω}) :
      ∃ J : Finset Nat, J ⊆ D ∧ J.card ≤ 2 ∧ ¬ RestrictedLayout T (W ∪ J) X.val := by
    by_contra! h
    exact hfail ⟨X.val, X.property, h⟩
  choose test htestD htestSize htestFails using hbad
  let B := Ω.attach.biUnion test
  have hBD : B ⊆ D := by
    intro a ha
    obtain ⟨X, _, hx⟩ := Finset.mem_biUnion.mp ha
    exact htestD X hx
  have hBcard : B.card ≤ 2 * Ω.card := by
    calc
      B.card ≤ ∑ X ∈ Ω.attach, (test X).card := Finset.card_biUnion_le
      _ ≤ ∑ _X ∈ Ω.attach, 2 := Finset.sum_le_sum (fun X _ => htestSize X)
      _ = 2 * Ω.card := by simp [Nat.mul_comm]
  have hB : B = D := by
    by_contra hn
    obtain ⟨X, hsize, hsupport, hx⟩ := exists_supported_optimal_mask T
      (Finset.subset_union_left : W ⊆ W ∪ B) hcost (hcheap B hBD hn)
    have hXΩ := (hΩ X).mpr ⟨hsize, hsupport, hx.of_subset Finset.subset_union_left⟩
    let p : {X // X ∈ Ω} := ⟨X, hXΩ⟩
    have hsub : test p ⊆ B :=
      fun _ ha => Finset.mem_biUnion.mpr ⟨p, Finset.mem_attach _ _, ha⟩
    exact htestFails p (hx.of_subset (Finset.union_subset_union (subset_refl W) hsub))
  exact (hB ▸ hBcard).trans (le_max_right _ _)

theorem twoCritical_size_bound_of_two_core_masks (T : Tanglegram) (W : Finset Nat)
    (hc : RCritical 2 T) (hW : W ⊆ T.labels) (hsize : W.card ≤ 4)
    (hcost : crossingNumberOn T W = 1) (Ω : Finset (Finset (PairEdge T))) (hcard : Ω.card ≤ 2)
    (hΩ : ∀ X, X ∈ Ω ↔ X.card ≤ 1 ∧ (∀ e ∈ X, e.val ⊆ W) ∧ RestrictedLayout T W X) :
    T.labels.card ≤ 8 := by
  have hnew := critical_new_labels_card_le T 1 W hc hW hcost Ω hΩ
  have hmax : max 4 (2 * Ω.card) = 4 := max_eq_left (by omega)
  rw [hmax, Finset.card_sdiff_of_subset hW] at hnew
  omega

end Critical
