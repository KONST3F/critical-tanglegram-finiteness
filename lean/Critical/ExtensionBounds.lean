import Critical.Finiteness

/-! Conditional linear bounds and exact-mask checks at the next crossing threshold. -/

namespace Critical

open Tanglegrams

theorem prune_bind_of_subset (t : PlaneTree) {V W : Finset Nat} (h : V ⊆ W) :
    (t.prune W).bind (PlaneTree.prune V) = t.prune V := by
  induction t with
  | leaf a =>
      by_cases ha : a ∈ V
      · simp [PlaneTree.prune, ha, h ha]
      · by_cases hw : a ∈ W <;> simp [PlaneTree.prune, ha, hw]
  | fork l r ihl ihr =>
      simp only [PlaneTree.prune]
      cases hl : l.prune W <;> cases hr : r.prune W <;>
        rw [hl] at ihl <;> rw [hr] at ihr <;>
        simp [Option.bind, PlaneTree.prune, ← ihl, ← ihr]
      all_goals split <;> simp_all

theorem crossingNumberOn_empty_eq_zero (T : Tanglegram) : crossingNumberOn T ∅ = 0 := by
  obtain ⟨l, hl⟩ := T.layouts_nonempty
  have h : RestrictedLayout T ∅ ∅ := by
    refine ⟨l, hl, fun e he => ?_⟩
    have hc := (Finset.mem_powersetCard.mp e.property).2
    have heq : e.val = ∅ := Finset.subset_empty.mp he
    simp [heq] at hc
  have hn := (crossingNumberOn_lt_iff T ∅ 1).mpr ⟨∅, by simp, h⟩
  omega

theorem crossingNumberOn_nested (T U : Tanglegram) {W V : Finset Nat}
    (hW : W ⊆ T.labels) (hV : V ⊆ W)
    (hl : T.left.prune W = some U.left) (hr : T.right.prune W = some U.right) :
    crossingNumberOn U V = crossingNumberOn T V := by
  rcases V.eq_empty_or_nonempty with hEmpty | hne
  · simp [hEmpty, crossingNumberOn_empty_eq_zero]
  have hlabels : U.labels = W :=
    (pruned_labels T U W hl).trans (Finset.inter_eq_right.mpr hW)
  have hsub : V ⊆ U.labels := hlabels.symm ▸ hV
  have hne' : (U.labels ∩ V).Nonempty := by
    simpa only [Finset.inter_eq_right.mpr hsub] using hne
  obtain ⟨P, hlP, hrP⟩ := exists_pruned_tanglegram U V hne'
  have hlT := prune_bind_of_subset T.left hV
  have hrT := prune_bind_of_subset T.right hV
  rw [hl, Option.bind, hlP] at hlT
  rw [hr, Option.bind, hrP] at hrT
  rw [crossingNumberOn_eq_of_prune U P V hlP hrP,
    crossingNumberOn_eq_of_prune T P V hlT.symm hrT.symm]

/-- Every current restriction of cost q can raise its cost using at most four new labels. -/
def HasFourLeafExtension (T : Tanglegram) (q : Nat) : Prop :=
  ∀ W : Finset Nat, W ⊆ T.labels → crossingNumberOn T W = q → q < T.crossingNumber →
    ∃ V : Finset Nat, W ⊆ V ∧ V ⊆ T.labels ∧ (V \ W).card ≤ 4 ∧ q < crossingNumberOn T V

/-- At threshold one, a nonplanar restriction on at most four labels
can be added to any zero-cost starting restriction. -/
theorem hasFourLeafExtension_zero (T : Tanglegram) : HasFourLeafExtension T 0 := by
  intro W hW _ hpositive
  obtain ⟨S, hS, _, hsize, hcost⟩ :=
    exists_small_restriction_crossing_threshold T 1 Nat.one_pos hpositive
  have hsmall : (S \ W).card ≤ 4 :=
    (Finset.card_le_card (Finset.sdiff_subset : S \ W ⊆ S)).trans (by simpa using hsize)
  refine ⟨W ∪ S, Finset.subset_union_left, Finset.union_subset hW hS, ?_,
    hcost.trans (crossingNumberOn_mono T (Finset.subset_union_right : S ⊆ W ∪ S))⟩
  rw [Finset.union_comm W S, Finset.union_sdiff_self]
  exact hsmall

/-- The extension properties up to threshold r imply a witness on at most 4r labels. -/
theorem exists_linear_threshold_restriction_of_extensions (T : Tanglegram) (r : Nat)
    (hT : r ≤ T.crossingNumber)
    (hext : ∀ q < r, HasFourLeafExtension T q) :
    ∃ W : Finset Nat, W ⊆ T.labels ∧ W.card ≤ 4 * r ∧ r ≤ crossingNumberOn T W := by
  induction r with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, Nat.zero_le _⟩
  | succ r ih =>
      obtain ⟨W, hW, hsize, hcost⟩ := ih (by omega) (fun q hq => hext q (by omega))
      by_cases hdone : r + 1 ≤ crossingNumberOn T W
      · exact ⟨W, hW, by omega, hdone⟩
      · have heq : crossingNumberOn T W = r := by omega
        obtain ⟨V, hWV, hV, hnew, hraised⟩ := hext r (by omega) W hW heq (by omega)
        rw [Finset.card_sdiff_of_subset hWV] at hnew
        have hcard := Finset.card_le_card hWV
        exact ⟨V, hV, by omega, hraised⟩

theorem rCritical_card_le_four_mul_of_extensions {T : Tanglegram} {r : Nat}
    (hc : RCritical r T) (hext : ∀ q < r, HasFourLeafExtension T q) :
    T.labels.card ≤ 4 * r := by
  obtain ⟨W, hW, hsize, hcost⟩ :=
    exists_linear_threshold_restriction_of_extensions T r hc.2.1 hext
  have hne : W.Nonempty := by
    by_contra hn
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hempty, crossingNumberOn_empty_eq_zero] at hcost
    have hpos := hc.1
    omega
  exact hc.card_le_of_certificate hW hne hsize hcost

theorem RestrictedLayout.of_subset {T : Tanglegram} {V W : Finset Nat}
    {X : Finset (PairEdge T)} (h : RestrictedLayout T W X) (hsub : V ⊆ W) :
    RestrictedLayout T V X := by
  obtain ⟨l, hl, hX⟩ := h
  exact ⟨l, hl, fun e he => hX e (he.trans hsub)⟩

private theorem mem_crossingsOn {T : Tanglegram} {W : Finset Nat} {l : Tanglegram.Layout}
    {p : Finset Nat} : p ∈ crossingsOn T W l ↔ p ∈ T.crossings l ∧ p ⊆ W :=
  Finset.mem_filter

private theorem old_crossings_eq_of_minimizer (T : Tanglegram) {W V : Finset Nat} {q : Nat}
    (hWV : W ⊆ V) (hW : crossingNumberOn T W = q) (hV : crossingNumberOn T V ≤ q)
    {l : Tanglegram.Layout} (hl : l ∈ T.layouts)
    (hmin : (crossingsOn T V l).card = crossingNumberOn T V) :
    crossingsOn T W l = crossingsOn T V l := by
  have hsub : crossingsOn T W l ⊆ crossingsOn T V l := by
    intro p hp
    obtain ⟨hc, hs⟩ := mem_crossingsOn.mp hp
    exact mem_crossingsOn.mpr ⟨hc, hs.trans hWV⟩
  have hle : (crossingsOn T V l).card ≤ (crossingsOn T W l).card := by
    rw [hmin]
    exact hV.trans (hW ▸ crossingNumberOn_le T W hl)
  exact Finset.eq_of_subset_of_card_le hsub hle

/-- A cheapest layout of an extension of cost at most q has no extra crossings
when the old restriction already costs q. -/
theorem exists_layout_crossings_supported_in_old (T : Tanglegram) {W V : Finset Nat} {q : Nat}
    (hWV : W ⊆ V) (hW : crossingNumberOn T W = q)
    (hV : crossingNumberOn T V ≤ q) :
    ∃ l ∈ T.layouts, ∀ e : PairEdge T, e.val ⊆ V → e.val ∈ T.crossings l → e.val ⊆ W := by
  obtain ⟨l, hl, hmin⟩ := exists_crossingNumberOn_layout T V
  have heq := old_crossings_eq_of_minimizer T hWV hW hV hl hmin
  refine ⟨l, hl, fun e he hc => ?_⟩
  exact (mem_crossingsOn.mp (heq.symm ▸ mem_crossingsOn.mpr ⟨hc, he⟩)).2

theorem exists_supported_optimal_mask (T : Tanglegram) {W V : Finset Nat} {q : Nat}
    (hWV : W ⊆ V) (hW : crossingNumberOn T W = q) (hV : crossingNumberOn T V ≤ q) :
    ∃ X : Finset (PairEdge T), X.card ≤ q ∧ (∀ e ∈ X, e.val ⊆ W) ∧ RestrictedLayout T V X := by
  obtain ⟨l, hl, hmin⟩ := exists_crossingNumberOn_layout T V
  let X := edgeMask T V l
  have hmem {e : PairEdge T} : e ∈ X ↔ e.val ∈ crossingsOn T V l := by
    simp [X, edgeMask]
  have himg : X.image (fun e => e.val) ⊆ crossingsOn T V l := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact hmem.mp he
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn Subtype.val_injective.injOn, hmin] at hcard
  have heq := old_crossings_eq_of_minimizer T hWV hW hV hl hmin
  refine ⟨X, hcard.trans hV, ?_, l, hl, ?_⟩
  · intro e he
    exact (mem_crossingsOn.mp (heq.symm ▸ hmem.mp he)).2
  · intro e he
    simp only [hmem, mem_crossingsOn, he, and_true]

/-- If each extension by at most four new labels has cost at most q, a mask
supported on the old q-cost core extends exactly when it passes the tests
on the core plus at most two new labels. -/
theorem full_restrictedLayout_iff_small_extensions (T : Tanglegram) (W D : Finset Nat)
    (q : Nat) (X : Finset (PairEdge T)) (hcover : W ∪ D = T.labels)
    (hcost : crossingNumberOn T W = q) (hmask : ∀ e ∈ X, e.val ⊆ W)
    (hnear : ∀ J : Finset Nat, J ⊆ D → J.card ≤ 4 → crossingNumberOn T (W ∪ J) ≤ q) :
    RestrictedLayout T T.labels X ↔
      ∀ J : Finset Nat, J ⊆ D → J.card ≤ 2 → RestrictedLayout T (W ∪ J) X := by
  constructor
  · intro h J hJD _
    apply h.of_subset
    rw [← hcover]
    exact Finset.union_subset_union (subset_refl W) hJD
  · intro h
    apply (exact_layout_iff_four_labels T X).mpr
    intro A hA hsize
    let J := A \ W
    have hAJ : A ⊆ W ∪ J := by
      intro a ha
      by_cases hw : a ∈ W
      · exact Finset.mem_union.mpr (Or.inl hw)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha, hw⟩))
    have hJD : J ⊆ D := by
      intro a ha
      obtain ⟨haA, haW⟩ := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp (hcover.symm ▸ hA haA)).resolve_left haW
    by_cases hsmall : J.card ≤ 2
    · exact (h J hJD hsmall).of_subset hAJ
    have hlt : (A ∩ W).card < 2 := by
      have hsum : J.card + (A ∩ W).card = A.card := Finset.card_sdiff_add_card_inter A W
      omega
    have noInternal (e : PairEdge T) (he : e.val ⊆ A) : ¬ e.val ⊆ W := by
      intro hin
      have hsub : e.val ⊆ A ∩ W :=
        fun a ha => Finset.mem_inter.mpr ⟨he ha, hin ha⟩
      have hcard := Finset.card_le_card hsub
      have ht := (Finset.mem_powersetCard.mp e.property).2
      omega
    have hJsize : J.card ≤ 4 := (Finset.card_le_card (Finset.sdiff_subset : J ⊆ A)).trans hsize
    obtain ⟨l, hl, hsupp⟩ := exists_layout_crossings_supported_in_old T
      (Finset.subset_union_left : W ⊆ W ∪ J) hcost (hnear J hJD hJsize)
    refine ⟨l, hl, fun e he => ?_⟩
    exact ⟨fun hc => (noInternal e he (hsupp e (he.trans hAJ) hc)).elim,
      fun hx => (noInternal e he (hmask e hx)).elim⟩

/-- Interface for a finite set of proposed core masks. The covering hypothesis
allows every genuine old mask, and the remaining conditions use the concrete
meaning of the crossing number and exact layout. -/
theorem crossingNumber_le_iff_some_core_mask_passes (T : Tanglegram) (W D : Finset Nat)
    (q : Nat) (Ω : Finset (Finset (PairEdge T))) (hcover : W ∪ D = T.labels)
    (hcost : crossingNumberOn T W = q)
    (hΩ : ∀ X, X ∈ Ω ↔ X.card ≤ q ∧ (∀ e ∈ X, e.val ⊆ W) ∧ RestrictedLayout T W X)
    (hnear : ∀ J : Finset Nat, J ⊆ D → J.card ≤ 4 → crossingNumberOn T (W ∪ J) ≤ q) :
    T.crossingNumber ≤ q ↔
      ∃ X ∈ Ω, ∀ J : Finset Nat, J ⊆ D → J.card ≤ 2 → RestrictedLayout T (W ∪ J) X := by
  have hsub : W ⊆ T.labels := hcover ▸ Finset.subset_union_left
  constructor
  · intro h
    have hV : crossingNumberOn T T.labels ≤ q := by rwa [crossingNumberOn_labels]
    obtain ⟨X, hcard, hXW, hX⟩ := exists_supported_optimal_mask T hsub hcost hV
    exact ⟨X, (hΩ X).mpr ⟨hcard, hXW, hX.of_subset hsub⟩,
      (full_restrictedLayout_iff_small_extensions T W D q X hcover hcost hXW hnear).mp hX⟩
  · rintro ⟨X, hXΩ, hX⟩
    obtain ⟨hcard, hXW, _⟩ := (hΩ X).mp hXΩ
    have hExact :=
      (full_restrictedLayout_iff_small_extensions T W D q X hcover hcost hXW hnear).mpr hX
    have hlt : crossingNumberOn T T.labels < q + 1 :=
      (crossingNumberOn_lt_iff T T.labels (q + 1)).mpr ⟨X, Nat.lt_succ_of_le hcard, hExact⟩
    rw [crossingNumberOn_labels] at hlt
    exact Nat.le_of_lt_succ hlt

end Critical
