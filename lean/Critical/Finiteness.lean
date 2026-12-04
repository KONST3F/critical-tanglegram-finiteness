import Critical.CriticalBound
import Critical.FiniteTypes

namespace Critical

open Tanglegrams

/-- Minimality at threshold r with respect to nonempty induced restrictions. -/
def RCritical (r : Nat) (T : Tanglegram) : Prop :=
  0 < r ∧ r ≤ T.crossingNumber ∧
    ∀ W : Finset Nat, W ⊂ T.labels → W.Nonempty → crossingNumberOn T W < r

theorem rCritical_iff_pruned (r : Nat) (T : Tanglegram) :
    RCritical r T ↔ 0 < r ∧ r ≤ T.crossingNumber ∧
      ∀ W : Finset Nat, W ⊂ T.labels → W.Nonempty →
        ∀ U : Tanglegram, T.left.prune W = some U.left →
          T.right.prune W = some U.right → U.crossingNumber < r := by
  constructor
  · rintro ⟨hr, hT, hs⟩
    refine ⟨hr, hT, fun W hW hw U hl hru => ?_⟩
    rw [← crossingNumberOn_eq_of_prune T U W hl hru]
    exact hs W hW hw
  · rintro ⟨hr, hT, hs⟩
    refine ⟨hr, hT, fun W hW hw => ?_⟩
    have hinter : T.labels ∩ W = W :=
      Finset.inter_eq_right.mpr (Finset.ssubset_iff_subset_ne.mp hW).1
    obtain ⟨U, hl, hru⟩ := exists_pruned_tanglegram T W (hinter.symm ▸ hw)
    rw [crossingNumberOn_eq_of_prune T U W hl hru]
    exact hs W hW hw U hl hru

theorem RCritical.card_le_of_certificate {r bound : Nat} {T : Tanglegram}
    (h : RCritical r T) {W : Finset Nat} (hs : W ⊆ T.labels) (hne : W.Nonempty)
    (hsize : W.card ≤ bound) (hcross : r ≤ crossingNumberOn T W) : T.labels.card ≤ bound := by
  have heq : W = T.labels := by
    by_contra hn
    exact (Nat.not_lt_of_ge hcross (h.2.2 W (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hn⟩) hne))
  simpa [heq] using hsize

/-- Every critical rooted binary tanglegram has a bounded number of leaves. -/
theorem rCritical_card_le {r : Nat} {T : Tanglegram} (h : RCritical r T) :
    T.labels.card ≤ 4 * ((4 ^ r - 1) / 3) := by
  obtain ⟨W, hsub, hne, hsize, hcross⟩ :=
    exists_small_restriction_crossing_threshold T r h.1 h.2.1
  exact h.card_le_of_certificate hsub hne hsize hcross

/-- One finite set of jointly relabelled representatives covers every critical
instance, even with ordered reference children on both sides. -/
theorem finite_cover_rCritical (r : Nat) :
    ∃ U : Finset (PlaneTree × PlaneTree), ∀ T : Tanglegram, RCritical r T →
      ∃ f : Nat → Nat, Set.InjOn f (↑T.labels : Set Nat) ∧
        (mapLabels f T.left, mapLabels f T.right) ∈ U := by
  obtain ⟨U, hU⟩ := finite_cover_of_size_bound (4 * ((4 ^ r - 1) / 3))
  refine ⟨U, fun T h => ?_⟩
  obtain ⟨f, hf, _, hpair⟩ := hU T (rCritical_card_le h)
  exact ⟨f, hf, hpair⟩

theorem finite_rCritical_types (r : Nat) :
    Set.Finite {p : PlaneTree × PlaneTree | ∃ T : Tanglegram, RCritical r T ∧ numberedPair T = p} :=
  finite_numbered_types_of_bound (n := 4 * ((4 ^ r - 1) / 3)) (fun _ h => rCritical_card_le h)

end Critical
