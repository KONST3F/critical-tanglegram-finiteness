import Critical.Finiteness
import Critical.TreeAffine

namespace Critical

open Tanglegrams

/-- The smaller induced pair retains the crossing number truncated at r. -/
theorem exists_truncated_crossing_restriction (T : Tanglegram) (r : Nat) (hr : 0 < r) :
    ∃ W : Finset Nat, W ⊆ T.labels ∧ W.Nonempty ∧ W.card ≤ 4 * 3 ^ (r - 1) ∧
      min r (crossingNumberOn T W) = min r T.crossingNumber := by
  obtain ⟨W, hsub, hne, hsize, lift⟩ := exists_tree_affine_restriction T r hr
  refine ⟨W, hsub, hne, hsize, ?_⟩
  have hmono : crossingNumberOn T W ≤ T.crossingNumber := by
    rw [← crossingNumberOn_labels T]
    exact crossingNumberOn_mono T hsub
  by_cases hsmall : crossingNumberOn T W < r
  · let n := crossingNumberOn T W
    obtain ⟨X, hX, hLayout⟩ := (crossingNumberOn_lt_iff T W (n + 1)).mp (Nat.lt_succ_self n)
    have hXn : X.card ≤ n := Nat.lt_succ_iff.mp hX
    obtain ⟨Y, hY, hLifted⟩ := lift X (hXn.trans_lt hsmall) hLayout
    have hYSize : Y.card < n + 1 := (Finset.card_le_card hY).trans_lt hX
    have hle := (crossingNumberOn_lt_iff T T.labels (n + 1)).mpr ⟨Y, hYSize, hLifted⟩
    rw [crossingNumberOn_labels] at hle
    rw [show crossingNumberOn T W = T.crossingNumber from
      le_antisymm hmono (Nat.lt_succ_iff.mp hle)]
  · have hWr := Nat.le_of_not_gt hsmall
    rw [min_eq_left hWr, min_eq_left (hWr.trans hmono)]

/-- The restriction is realised by pruning the two trees, including promotion
of a retained subtree if the old root has only one surviving child. -/
theorem exists_induced_crossing_kernel (T : Tanglegram) (r : Nat) (hr : 0 < r) :
    ∃ (W : Finset Nat) (U : Tanglegram), W ⊆ T.labels ∧ W.Nonempty ∧
      U.labels = W ∧ U.labels.card ≤ 4 * 3 ^ (r - 1) ∧
      T.left.prune W = some U.left ∧ T.right.prune W = some U.right ∧
      min r U.crossingNumber = min r T.crossingNumber := by
  obtain ⟨W, hsub, hne, hsize, hmin⟩ := exists_truncated_crossing_restriction T r hr
  have hinter := Finset.inter_eq_right.mpr hsub
  obtain ⟨U, hl, hrt⟩ := exists_pruned_tanglegram T W (hinter.symm ▸ hne)
  have hlabels := (pruned_labels T U W hl).trans hinter
  exact ⟨W, U, hsub, hne, hlabels, hlabels.symm ▸ hsize, hl, hrt,
    crossingNumberOn_eq_of_prune T U W hl hrt ▸ hmin⟩

theorem rCritical_card_le_three_pow {r : Nat} {T : Tanglegram} (h : RCritical r T) :
    T.labels.card ≤ 4 * 3 ^ (r - 1) := by
  obtain ⟨W, hsub, hne, hsize, hmin⟩ := exists_truncated_crossing_restriction T r h.1
  have hcross : r ≤ crossingNumberOn T W := by
    by_contra hn
    have hw := Nat.lt_of_not_ge hn
    rw [min_eq_right hw.le, min_eq_left h.2.1] at hmin
    exact (Nat.ne_of_lt hw) hmin
  exact h.card_le_of_certificate hsub hne hsize hcross

end Critical
