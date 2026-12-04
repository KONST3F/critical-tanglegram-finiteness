import Critical.ExtensionCertificate
import Critical.Quartet

/-! The two-crossing size bound for tanglegrams containing the balanced quartet. -/

namespace Critical

open Tanglegrams TreeBridge

private theorem base_quartet_has_distinguished_crossing :
    ∀ l ∈ (quartet 0).layouts, {0, 3} ∈ (quartet 0).crossings l ∨
      {1, 2} ∈ (quartet 0).crossings l := by
  have h : ∀ l ∈ (quartet 0).layouts, Tanglegram.Crosses l {0, 3} ∨
      Tanglegram.Crosses l {1, 2} := by decide +kernel
  intro l hl
  exact (h l hl).imp (fun hx => Finset.mem_filter.mpr ⟨by decide +kernel, hx⟩)
    (fun hx => Finset.mem_filter.mpr ⟨by decide +kernel, hx⟩)

private theorem ambient_crossing_mask_singleton (T : Tanglegram) (W : Finset Nat)
    (e : PairEdge T) (he : e.val ⊆ W) {l : Tanglegram.Layout}
    (hexact : ∀ p : PairEdge T, p.val ⊆ W → (p.val ∈ T.crossings l ↔ p ∈ ({e} : Finset (PairEdge T)))) :
    crossingsOn T W l = {e.val} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp hp
    let pe : PairEdge T := ⟨p, (Finset.mem_filter.mp hx).1⟩
    have heq : pe = e := Finset.mem_singleton.mp ((hexact pe hs).mp hx)
    exact Finset.mem_singleton.mpr (congrArg Subtype.val heq)
  · intro hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact Finset.mem_filter.mpr ⟨(hexact e he).mpr (Finset.mem_singleton_self e), he⟩

/-- Every 2-critical tanglegram containing an induced balanced nonplanar
quartet has at most eight leaves. -/
theorem twoCritical_size_bound_of_balanced_core (T : Tanglegram) (hc : RCritical 2 T)
    (hcontains : ContainsInducedType T ((quartet 0).left, (quartet 0).right)) :
    T.labels.card ≤ 8 := by
  classical
  obtain ⟨W, U, hW, _, hl, hr, hIso⟩ := hcontains
  have hcost : crossingNumberOn T W = 1 := by
    rw [crossingNumberOn_eq_of_prune T U W hl hr, crossingNumber_eq_of_jointlyIsomorphic hIso,
      quartet_crossingNumber]
  obtain ⟨f, hf, hlIso, hrIso⟩ := hIso
  have hWlabels : U.labels = W :=
    (pruned_labels T U W hl).trans (Finset.inter_eq_right.mpr hW)
  have hleft := hlIso.frontiers_eq.symm.trans (frontiers_mapLabels f U.left)
  have hright := hrIso.frontiers_eq.symm.trans (frontiers_mapLabels f U.right)
  have himg : (quartet 0).labels = U.labels.image f := by
    have hmem : U.left.leafOrder.map f ∈ (quartet 0).left.frontiers :=
      hleft.symm ▸ Finset.mem_image_of_mem _ U.left.leafOrder_mem_frontiers
    have hperm := PlaneTree.mem_frontiers_perm hmem
    ext a
    simp only [Tanglegram.labels, List.mem_toFinset, ← hperm.mem_iff, List.mem_map, Finset.mem_image]
  have hsize : W.card ≤ 4 := by
    have hcard := congrArg Finset.card himg
    rw [quartet_labels_card, Finset.card_image_of_injOn hf, hWlabels] at hcard
    omega
  have toBase {l : Tanglegram.Layout} (hm : l ∈ U.layouts) : mapLayout f l ∈ (quartet 0).layouts := by
    obtain ⟨hmL, hmR⟩ := Finset.mem_product.mp hm
    exact Finset.mem_product.mpr ⟨hleft.symm ▸ Finset.mem_image_of_mem _ hmL,
      hright.symm ▸ Finset.mem_image_of_mem _ hmR⟩
  let Ω := (Finset.univ : Finset (Finset (PairEdge T))).filter
    (fun X => X.card ≤ 1 ∧ (∀ e ∈ X, e.val ⊆ W) ∧ RestrictedLayout T W X)
  have hΩ (X : Finset (PairEdge T)) :
      X ∈ Ω ↔ X.card ≤ 1 ∧ (∀ e ∈ X, e.val ⊆ W) ∧ RestrictedLayout T W X := by
    simp [Ω]
  let B : Finset (Finset (Finset Nat)) := {{{0, 3}}, {{1, 2}}}
  let transform (X : Finset (PairEdge T)) : Finset (Finset Nat) :=
    X.image (fun e => e.val.image f)
  have hsingle (X : Finset (PairEdge T)) (hX : X ∈ Ω) : ∃ e : PairEdge T, X = {e} := by
    obtain ⟨hcard, _, hExact⟩ := (hΩ X).mp hX
    have hpos : 0 < X.card := by
      by_contra hn
      have hlt : crossingNumberOn T W < 1 :=
        (crossingNumberOn_lt_iff T W 1).mpr ⟨X, by omega, hExact⟩
      omega
    exact Finset.card_eq_one.mp (by omega)
  have htransform : Ω.image transform ⊆ B := by
    intro p hp
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e, rfl⟩ := hsingle X hX
    obtain ⟨_, hsupport, l, hL, hExact⟩ := (hΩ {e}).mp hX
    have he := hsupport e (Finset.mem_singleton_self e)
    have hpruned : filterLayout W l ∈ U.layouts := by
      rw [pruned_layouts T U W hl hr]
      exact Finset.mem_image_of_mem _ hL
    have hcross : U.crossings (filterLayout W l) = {e.val} :=
      (pruned_crossings T U W hl hL).trans (ambient_crossing_mask_singleton T W e he hExact)
    have hcast := crossings_image_mapLayout U (quartet 0) hf himg hpruned
    have hdist := base_quartet_has_distinguished_crossing _ (toBase hpruned)
    rw [hcast, hcross, Finset.image_singleton] at hdist
    rcases hdist with h₁ | h₂
    · have h₁' := (Finset.mem_singleton.mp h₁).symm
      simp [transform, B, h₁']
    · have h₂' := (Finset.mem_singleton.mp h₂).symm
      simp [transform, B, h₂']
  have hinj : Set.InjOn transform (↑Ω : Set (Finset (PairEdge T))) := by
    intro X hX Y hY heq
    obtain ⟨e, rfl⟩ := hsingle X hX
    obtain ⟨p, rfl⟩ := hsingle Y hY
    have himage : e.val.image f = p.val.image f := by simpa [transform] using heq
    have he : e.val ⊆ U.labels := by
      rw [hWlabels]
      exact ((hΩ {e}).mp hX).2.1 e (Finset.mem_singleton_self e)
    have hp : p.val ⊆ U.labels := by
      rw [hWlabels]
      exact ((hΩ {p}).mp hY).2.1 p (Finset.mem_singleton_self p)
    have hval := (Finset.image_eq_image_iff_of_injOn hf he hp).mp himage
    rw [show e = p from Subtype.ext hval]
  have hcard := Finset.card_le_card htransform
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hB : B.card ≤ 2 := Finset.card_le_two
  exact twoCritical_size_bound_of_two_core_masks T W hc hW hsize hcost Ω (hcard.trans hB) hΩ

end Critical
