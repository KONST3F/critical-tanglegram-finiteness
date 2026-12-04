import Critical.StrongFiniteness

/-! A finite forbidden induced-subtanglegram form of the fixed crossing threshold. -/

namespace Critical

open Tanglegrams

/-- Isomorphism of rooted trees on a fixed label set, ignoring reference child orders. -/
inductive ChildSwapIso : PlaneTree → PlaneTree → Prop where
  | leaf (a : Nat) : ChildSwapIso (.leaf a) (.leaf a)
  | fork {l r l' r' : PlaneTree} (hl : ChildSwapIso l l') (hr : ChildSwapIso r r') :
      ChildSwapIso (.fork l r) (.fork l' r')
  | swap {l r l' r' : PlaneTree} (hl : ChildSwapIso l r') (hr : ChildSwapIso r l') :
      ChildSwapIso (.fork l r) (.fork l' r')

theorem ChildSwapIso.refl (t : PlaneTree) : ChildSwapIso t t := by
  induction t with
  | leaf a => exact .leaf a
  | fork _ _ hl hr => exact .fork hl hr

theorem ChildSwapIso.frontiers_eq {s t : PlaneTree} (h : ChildSwapIso s t) :
    s.frontiers = t.frontiers := by
  induction h with
  | leaf => rfl
  | fork _ _ ihl ihr => simp only [PlaneTree.frontiers, ihl, ihr]
  | @swap l r l' r' _ _ ihl ihr =>
      simp only [PlaneTree.frontiers, ihl, ihr]
      ext order
      simp only [Finset.mem_union, Finset.mem_image, Prod.exists, Finset.mem_product]
      aesop

/-- An isomorphism uses the same injective renaming for both trees. Its image
is the full target label set because both tree isomorphisms preserve leaves. -/
def JointlyIsomorphic (T : Tanglegram) (p : PlaneTree × PlaneTree) : Prop :=
  ∃ f : Nat → Nat, Set.InjOn f (↑T.labels : Set Nat) ∧
    ChildSwapIso (mapLabels f T.left) p.1 ∧ ChildSwapIso (mapLabels f T.right) p.2

theorem jointlyIsomorphic_numberedPair (T : Tanglegram) :
    JointlyIsomorphic T (numberedPair T) :=
  ⟨labelNumber T, labelNumber_injOn T, .refl _, .refl _⟩

private theorem mem_frontiers_fork {l r : PlaneTree} {s : List Nat} :
    s ∈ (PlaneTree.fork l r).frontiers ↔ ∃ a ∈ l.frontiers, ∃ b ∈ r.frontiers,
      (a ++ b = s ∨ b ++ a = s) := by
  simp only [PlaneTree.frontiers, Finset.mem_union, Finset.mem_image, Prod.exists,
    Finset.mem_product]
  aesop

theorem frontiers_mapLabels (f : Nat → Nat) (t : PlaneTree) :
    (mapLabels f t).frontiers = t.frontiers.image (List.map f) := by
  induction t with
  | leaf a => simp [mapLabels, PlaneTree.frontiers]
  | fork l r hl hr =>
      ext s
      change s ∈ (PlaneTree.fork (mapLabels f l) (mapLabels f r)).frontiers ↔
        s ∈ (PlaneTree.fork l r).frontiers.image (List.map f)
      simp only [mem_frontiers_fork, hl, hr, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he | he⟩
        · exact ⟨a ++ b, ⟨a, ha, b, hb, Or.inl rfl⟩, by simpa using he⟩
        · exact ⟨b ++ a, ⟨a, ha, b, hb, Or.inr rfl⟩, by simpa using he⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl | rfl⟩, rfl⟩
        · exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, Or.inl (List.map_append ..).symm⟩
        · exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, Or.inr (List.map_append ..).symm⟩

/-- Relabel the two leaf orders with the same map. -/
def mapLayout (f : Nat → Nat) (l : Tanglegram.Layout) : Tanglegram.Layout :=
  (l.1.map f, l.2.map f)

private theorem idxOf_map_of_injOn {S : Finset Nat} {f : Nat → Nat}
    (hf : Set.InjOn f (↑S : Set Nat)) {a : Nat} (ha : a ∈ S)
    (order : List Nat) (horder : ∀ b ∈ order, b ∈ S) :
    (order.map f).idxOf (f a) = order.idxOf a := by
  induction order with
  | nil => simp
  | cons b order ih =>
      by_cases h : b = a
      · subst b
        simp
      · have hb : b ∈ S := horder _ (List.mem_cons_self ..)
        have hfb : f b ≠ f a := fun e => h (hf hb ha e)
        simp only [List.map_cons, List.idxOf_cons_ne _ hfb, List.idxOf_cons_ne _ h]
        rw [ih (fun c hc => horder c (List.mem_cons_of_mem _ hc))]

private theorem crosses_mapLayout_iff (T : Tanglegram) {f : Nat → Nat}
    (hf : Set.InjOn f (↑T.labels : Set Nat)) {l : Tanglegram.Layout}
    (hl : l ∈ T.layouts) {p : Finset Nat} (hp : p ⊆ T.labels) :
    Tanglegram.Crosses (mapLayout f l) (p.image f) ↔ Tanglegram.Crosses l p := by
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hl
  have hleft (a : Nat) (ha : a ∈ p) :
      ((mapLayout f l).1).idxOf (f a) = l.1.idxOf a :=
    idxOf_map_of_injOn hf (hp ha) _ fun _ hb =>
      List.mem_toFinset.mpr ((PlaneTree.mem_frontiers_perm hl).mem_iff.mp hb)
  have hright (a : Nat) (ha : a ∈ p) :
      ((mapLayout f l).2).idxOf (f a) = l.2.idxOf a :=
    idxOf_map_of_injOn hf (hp ha) _ fun _ hb => by
      rw [Tanglegram.labels, T.sameLabels]
      exact List.mem_toFinset.mpr ((PlaneTree.mem_frontiers_perm hr).mem_iff.mp hb)
  constructor
  · rintro ⟨_, hfa, _, hfb, hab, hba⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hfa
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hfb
    rw [hleft a ha, hleft b hb] at hab
    rw [hright a ha, hright b hb] at hba
    exact ⟨a, ha, b, hb, hab, hba⟩
  · rintro ⟨a, ha, b, hb, hab, hba⟩
    exact ⟨f a, Finset.mem_image_of_mem _ ha, f b, Finset.mem_image_of_mem _ hb,
      by rw [hleft a ha, hleft b hb]; exact hab,
      by rw [hright a ha, hright b hb]; exact hba⟩

/-- Joint relabelling sends each unordered crossing pair to its image. -/
theorem crossings_image_mapLayout (T U : Tanglegram) {f : Nat → Nat}
    (hf : Set.InjOn f (↑T.labels : Set Nat)) (hlabels : U.labels = T.labels.image f)
    {l : Tanglegram.Layout} (hl : l ∈ T.layouts) :
    U.crossings (mapLayout f l) = (T.crossings l).image (Finset.image f) := by
  have memCrossings (p : Finset Nat) (hp : p ⊆ T.labels) :
      p.image f ∈ U.crossings (mapLayout f l) ↔ p ∈ T.crossings l := by
    simp only [Tanglegram.crossings, Finset.mem_filter, Finset.mem_powersetCard, hlabels,
      Finset.image_subset_image hp, hp, true_and,
      Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr hp)),
      crosses_mapLayout_iff T hf hl hp]
  ext q
  constructor
  · intro hq
    have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).1
    rw [hlabels] at hsub
    obtain ⟨p, hp, rfl⟩ := Finset.subset_image_iff.mp hsub
    exact Finset.mem_image_of_mem _ ((memCrossings p hp).mp hq)
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
    exact (memCrossings p hsub).mpr hp

private theorem crossings_card_mapLayout (T U : Tanglegram) {f : Nat → Nat}
    (hf : Set.InjOn f (↑T.labels : Set Nat)) (hlabels : U.labels = T.labels.image f)
    {l : Tanglegram.Layout} (hl : l ∈ T.layouts) :
    (U.crossings (mapLayout f l)).card = (T.crossings l).card := by
  have labelSubset {p : Finset Nat} (hp : p ∈ T.crossings l) : p ⊆ T.labels :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
  rw [crossings_image_mapLayout T U hf hlabels hl]
  apply Finset.card_image_of_injOn
  exact fun _ hp _ hq he => (Finset.image_eq_image_iff_of_injOn hf
    (labelSubset hp) (labelSubset hq)).mp he

/-- Both the set of attainable crossing counts and its minimum are invariant
under a joint relabelling and independent child interchanges. -/
theorem crossingCounts_eq_of_jointlyIsomorphic {T U : Tanglegram}
    (h : JointlyIsomorphic T (U.left, U.right)) : T.crossingCounts = U.crossingCounts := by
  obtain ⟨f, hf, hl, hr⟩ := h
  have hleft := hl.frontiers_eq.symm.trans (frontiers_mapLabels f T.left)
  have hright := hr.frontiers_eq.symm.trans (frontiers_mapLabels f T.right)
  have hlabels : U.labels = T.labels.image f := by
    have hmem : T.left.leafOrder.map f ∈ U.left.frontiers :=
      hleft.symm ▸ Finset.mem_image_of_mem _ T.left.leafOrder_mem_frontiers
    have hperm := PlaneTree.mem_frontiers_perm hmem
    calc
      U.labels = (T.left.leafOrder.map f).toFinset := by
        ext a
        simp only [Tanglegram.labels, List.mem_toFinset, hperm.mem_iff]
      _ = T.labels.image f := by ext a; simp [Tanglegram.labels]
  have hlayouts : U.layouts = T.layouts.image (mapLayout f) := by
    ext l
    simp only [Tanglegram.layouts, Finset.mem_product, hleft, hright, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
      exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext hea heb⟩
    · rintro ⟨z, ⟨hzl, hzr⟩, rfl⟩
      exact ⟨⟨z.1, hzl, rfl⟩, ⟨z.2, hzr, rfl⟩⟩
  ext c
  simp only [Tanglegram.crossingCounts, hlayouts, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, he⟩
    exact ⟨mapLayout f l, ⟨l, hl, rfl⟩, (crossings_card_mapLayout T U hf hlabels hl).trans he⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, he⟩
    exact ⟨l, hl, (crossings_card_mapLayout T U hf hlabels hl).symm.trans he⟩

theorem crossingNumber_eq_of_jointlyIsomorphic {T U : Tanglegram}
    (h : JointlyIsomorphic T (U.left, U.right)) : T.crossingNumber = U.crossingNumber := by
  unfold Tanglegram.crossingNumber
  simp only [crossingCounts_eq_of_jointlyIsomorphic h]

/-- The numbered pair retains the tanglegram's well-formedness. -/
def numberedTanglegram (T : Tanglegram) : Tanglegram where
  left := (numberedPair T).1
  right := (numberedPair T).2
  leftNodup := by
    change (mapLabels (labelNumber T) T.left).leafOrder.Nodup
    rw [leafOrder_mapLabels]
    exact T.leftNodup.map_on (fun _ ha _ hb => labelNumber_injOn T
      (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb))
  rightNodup := by
    change (mapLabels (labelNumber T) T.right).leafOrder.Nodup
    rw [leafOrder_mapLabels]
    have rightLabel {a : Nat} (ha : a ∈ T.right.leafOrder) : a ∈ T.labels := by
      rw [Tanglegram.labels, T.sameLabels]
      exact List.mem_toFinset.mpr ha
    exact T.rightNodup.map_on (fun _ ha _ hb =>
      labelNumber_injOn T (rightLabel ha) (rightLabel hb))
  sameLabels := by
    change (mapLabels (labelNumber T) T.left).leafOrder.toFinset =
      (mapLabels (labelNumber T) T.right).leafOrder.toFinset
    ext a
    simp only [leafOrder_mapLabels, List.mem_toFinset, List.mem_map]
    have sameLabels (b : Nat) : b ∈ T.left.leafOrder ↔ b ∈ T.right.leafOrder := by
      rw [← List.mem_toFinset, ← List.mem_toFinset, T.sameLabels]
    simp only [sameLabels]

theorem numberedTanglegram_labels (T : Tanglegram) :
    (numberedTanglegram T).labels = Finset.range T.labels.card := by
  have hImage : (numberedTanglegram T).labels = T.labels.image (labelNumber T) := by
    change (mapLabels (labelNumber T) T.left).leafOrder.toFinset = _
    ext a
    simp [leafOrder_mapLabels, Tanglegram.labels]
  rw [hImage]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (labelNumber_lt T hb)
  · rw [Finset.card_range, Finset.card_image_of_injOn (labelNumber_injOn T)]

/-- Containment allows the whole tanglegram and requires an actual nonempty leaf restriction. -/
def ContainsInducedType (T : Tanglegram) (p : PlaneTree × PlaneTree) : Prop :=
  ∃ (W : Finset Nat) (U : Tanglegram), W ⊆ T.labels ∧ W.Nonempty ∧
    T.left.prune W = some U.left ∧ T.right.prune W = some U.right ∧ JointlyIsomorphic U p

/-- The bounded bad instances numbered by their reference left leaf order.
The set can contain several representatives of an unordered isomorphism type. -/
def forbiddenTypes (k : Nat) : Set (PlaneTree × PlaneTree) :=
  {p | ∃ T : Tanglegram, T.labels.card ≤ 4 * 3 ^ k ∧ k < T.crossingNumber ∧
    numberedPair T = p}

theorem finite_forbiddenTypes (k : Nat) : (forbiddenTypes k).Finite := by
  apply (boundedPairs (4 * 3 ^ k)).finite_toSet.subset
  rintro p ⟨T, hT, _, rfl⟩
  exact numberedPair_mem_boundedPairs hT

/-- A solution to Problem 1(i) of Czabarka--Smith--Székely, with an explicit size bound
on the members of the finite forbidden family. -/
theorem crossingNumber_le_iff_avoids_forbiddenTypes (T : Tanglegram) (k : Nat) :
    T.crossingNumber ≤ k ↔ ∀ p ∈ forbiddenTypes k, ¬ ContainsInducedType T p := by
  constructor
  · intro hT p hp hcontains
    obtain ⟨V, _, hV, rfl⟩ := hp
    obtain ⟨W, U, hs, _, hl, hr, hIso⟩ := hcontains
    have hUN : U.crossingNumber = (numberedTanglegram V).crossingNumber :=
      crossingNumber_eq_of_jointlyIsomorphic hIso
    have hVN : V.crossingNumber = (numberedTanglegram V).crossingNumber :=
      crossingNumber_eq_of_jointlyIsomorphic (jointlyIsomorphic_numberedPair V)
    have hUle : U.crossingNumber ≤ T.crossingNumber := by
      rw [← crossingNumberOn_eq_of_prune T U W hl hr, ← crossingNumberOn_labels T]
      exact crossingNumberOn_mono T hs
    exact Nat.not_lt_of_ge ((hVN.trans hUN.symm).le.trans (hUle.trans hT)) hV
  · intro h
    by_contra hn
    have hr : 0 < k + 1 := Nat.succ_pos _
    have hk : k + 1 ≤ T.crossingNumber := by omega
    obtain ⟨W, U, hs, hne, _, hsize, hl, hrt, hmin⟩ :=
      exists_induced_crossing_kernel T (k + 1) hr
    have hU : k < U.crossingNumber := by
      rw [min_eq_left hk] at hmin
      have hle := min_le_right (k + 1) U.crossingNumber
      omega
    exact h (numberedPair U) ⟨U, by simpa using hsize, hU, rfl⟩
      ⟨W, U, hs, hne, hl, hrt, jointlyIsomorphic_numberedPair U⟩

theorem exists_finite_forbidden_types (k : Nat) :
    ∃ B : Set (PlaneTree × PlaneTree), B.Finite ∧
      ∀ T : Tanglegram, T.crossingNumber ≤ k ↔ ∀ p ∈ B, ¬ ContainsInducedType T p :=
  ⟨forbiddenTypes k, finite_forbiddenTypes k, fun T => crossingNumber_le_iff_avoids_forbiddenTypes T k⟩

theorem exists_finset_forbidden_types (k : Nat) :
    ∃ B : Finset (PlaneTree × PlaneTree),
      (∀ p ∈ B, ∃ U : Tanglegram, p = (U.left, U.right) ∧
        U.labels = Finset.range U.labels.card ∧ U.labels.card ≤ 4 * 3 ^ k ∧
        k < U.crossingNumber) ∧
      ∀ T : Tanglegram, T.crossingNumber ≤ k ↔ ∀ p ∈ B, ¬ ContainsInducedType T p := by
  classical
  let h := finite_forbiddenTypes k
  refine ⟨h.toFinset, ?_, ?_⟩
  · intro p hp
    obtain ⟨V, hsize, hbad, rfl⟩ := h.mem_toFinset.mp hp
    have hlabels := numberedTanglegram_labels V
    have hcard : (numberedTanglegram V).labels.card = V.labels.card := by
      rw [hlabels, Finset.card_range]
    have hcross : V.crossingNumber = (numberedTanglegram V).crossingNumber :=
      crossingNumber_eq_of_jointlyIsomorphic (jointlyIsomorphic_numberedPair V)
    exact ⟨numberedTanglegram V, rfl, by rw [hcard, hlabels], hcard ▸ hsize,
      hcross ▸ hbad⟩
  · intro T
    simpa only [Set.Finite.mem_toFinset] using crossingNumber_le_iff_avoids_forbiddenTypes T k

end Critical
