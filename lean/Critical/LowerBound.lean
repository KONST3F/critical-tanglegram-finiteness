import Critical.Quartet

namespace Critical

open Tanglegrams Tanglegrams.PlaneTree Critical.TreeBridge

/-- An identical new top fork on both sides, with the two leaf sets disjoint. -/
def join (A B : Tanglegram) (h : Disjoint A.labels B.labels) : Tanglegram where
  left := .fork A.left B.left
  right := .fork A.right B.right
  leftNodup := by
    refine List.nodup_append.mpr ⟨A.leftNodup, B.leftNodup, ?_⟩
    rintro a ha _ hb rfl
    exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  rightNodup := by
    refine List.nodup_append.mpr ⟨A.rightNodup, B.rightNodup, ?_⟩
    rintro a ha _ hb rfl
    have ha' : a ∈ A.labels := by rw [← right_labels_eq A]; exact List.mem_toFinset.mpr ha
    have hb' : a ∈ B.labels := by rw [← right_labels_eq B]; exact List.mem_toFinset.mpr hb
    exact Finset.disjoint_left.mp h ha' hb'
  sameLabels := by rw [leafOrder, leafOrder, List.toFinset_append, List.toFinset_append,
    A.sameLabels, B.sameLabels]

@[simp] theorem join_labels (A B : Tanglegram) (h : Disjoint A.labels B.labels) :
    (join A B h).labels = A.labels ∪ B.labels := by
  simp [join, Tanglegram.labels, leafOrder, List.toFinset_append]

private theorem prune_all {t : PlaneTree} {W : Finset Nat} (h : t.leafLabels ⊆ W) :
    t.prune W = some t := by
  induction t with
  | leaf a =>
      have ha : a ∈ W := h (by simp [leafLabels, leafOrder])
      simp [prune, ha]
  | fork l r hl hr =>
      rw [leafLabels_fork] at h
      simp [prune, hl (Finset.subset_union_left.trans h), hr (Finset.subset_union_right.trans h)]

private theorem prune_disjoint {t : PlaneTree} {W : Finset Nat} (h : Disjoint t.leafLabels W) :
    t.prune W = none := by
  induction t with
  | leaf a =>
      have ha : a ∉ W := fun hw =>
        Finset.disjoint_left.mp h (by simp [leafLabels, leafOrder]) hw
      simp [prune, ha]
  | fork l r hl hr =>
      rw [leafLabels_fork, Finset.disjoint_union_left] at h
      simp [prune, hl h.1, hr h.2]

private theorem prune_join_left (A B : Tanglegram) (h : Disjoint A.labels B.labels) :
    (join A B h).left.prune A.labels = some A.left ∧
      (join A B h).right.prune A.labels = some A.right := by
  have hl : A.left.leafLabels = A.labels := rfl
  have hr : B.left.leafLabels = B.labels := rfl
  simp [join, prune, prune_all (W := A.labels) (t := A.left) hl.le,
    prune_all (W := A.labels) (t := A.right) (right_labels_eq A).le,
    prune_disjoint (t := B.left) (hr.symm ▸ h.symm),
    prune_disjoint (t := B.right) ((right_labels_eq B).symm ▸ h.symm)]

private theorem prune_join_right (A B : Tanglegram) (h : Disjoint A.labels B.labels) :
    (join A B h).left.prune B.labels = some B.left ∧
      (join A B h).right.prune B.labels = some B.right := by
  have hl : A.left.leafLabels = A.labels := rfl
  have hr : B.left.leafLabels = B.labels := rfl
  simp [join, prune, prune_all (W := B.labels) (t := B.left) hr.le,
    prune_all (W := B.labels) (t := B.right) (right_labels_eq B).le,
    prune_disjoint (t := A.left) (hl.symm ▸ h),
    prune_disjoint (t := A.right) ((right_labels_eq A).symm ▸ h)]

private theorem crosses_in_child (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    {l : Tanglegram.Layout} (hl : l ∈ (join A B h).layouts) (W : Finset Nat) :
    (crossingsOn A W (filterLayout A.labels l) =
      crossingsOn (join A B h) (A.labels ∩ W) l) ∧
    (crossingsOn B W (filterLayout B.labels l) =
      crossingsOn (join A B h) (B.labels ∩ W) l) := by
  have eq {U : Tanglegram} (hp : (join A B h).left.prune U.labels = some U.left) :
      crossingsOn U W (filterLayout U.labels l) =
        crossingsOn (join A B h) (U.labels ∩ W) l := by
    ext pair
    unfold crossingsOn
    rw [Finset.mem_filter, Finset.mem_filter, pruned_crossings _ _ _ hp hl]
    simp only [crossingsOn, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hc, hU⟩, hW⟩
      exact ⟨hc, fun a ha => Finset.mem_inter.mpr ⟨hU ha, hW ha⟩⟩
    · rintro ⟨hc, hp'⟩
      exact ⟨⟨hc, fun a ha => (Finset.mem_inter.mp (hp' ha)).1⟩,
        fun a ha => (Finset.mem_inter.mp (hp' ha)).2⟩
  exact ⟨eq (prune_join_left A B h).1, eq (prune_join_right A B h).1⟩

private theorem child_crossings_disjoint (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    (l : Tanglegram.Layout) (W : Finset Nat) :
    Disjoint (crossingsOn (join A B h) (A.labels ∩ W) l)
      (crossingsOn (join A B h) (B.labels ∩ W) l) := by
  apply Finset.disjoint_left.mpr
  intro pair hA hB
  obtain ⟨he, hAW⟩ := Finset.mem_filter.mp hA
  have hBW := (Finset.mem_filter.mp hB).2
  have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hn : pair.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hn
  exact Finset.disjoint_left.mp h
    (Finset.mem_inter.mp (hAW ha)).1 (Finset.mem_inter.mp (hBW ha)).1

theorem join_crossingNumberOn_ge (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    (W : Finset Nat) :
    crossingNumberOn A W + crossingNumberOn B W ≤ crossingNumberOn (join A B h) W := by
  obtain ⟨l, hl, hcard⟩ := exists_crossingNumberOn_layout (join A B h) W
  have hA := (prune_join_left A B h)
  have hB := (prune_join_right A B h)
  have hlA : filterLayout A.labels l ∈ A.layouts :=
    (pruned_layouts _ _ _ hA.1 hA.2).symm ▸ Finset.mem_image_of_mem (filterLayout A.labels) hl
  have hlB : filterLayout B.labels l ∈ B.layouts :=
    (pruned_layouts _ _ _ hB.1 hB.2).symm ▸ Finset.mem_image_of_mem (filterLayout B.labels) hl
  have hc := crosses_in_child A B h hl W
  have hleA := crossingNumberOn_le A W hlA
  have hleB := crossingNumberOn_le B W hlB
  rw [hc.1] at hleA
  rw [hc.2] at hleB
  have hunion : crossingsOn (join A B h) (A.labels ∩ W) l ∪
      crossingsOn (join A B h) (B.labels ∩ W) l ⊆ crossingsOn (join A B h) W l := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2.trans Finset.inter_subset_right⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2.trans Finset.inter_subset_right⟩
  have hub := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint (child_crossings_disjoint A B h l W), hcard] at hub
  exact (Nat.add_le_add hleA hleB).trans hub

private theorem mem_layout_labels_left {A : Tanglegram} {l : Tanglegram.Layout}
    (hl : l ∈ A.layouts) (a : Nat) : a ∈ l.1 ↔ a ∈ A.labels :=
  (mem_frontiers_perm (Finset.mem_product.mp hl).1).mem_iff.trans List.mem_toFinset.symm

private theorem mem_layout_labels_right {A : Tanglegram} {l : Tanglegram.Layout}
    (hl : l ∈ A.layouts) (a : Nat) : a ∈ l.2 ↔ a ∈ A.labels := by
  rw [← right_labels_eq A]
  exact (mem_frontiers_perm (Finset.mem_product.mp hl).2).mem_iff.trans List.mem_toFinset.symm

private def joinLayout (l r : Tanglegram.Layout) : Tanglegram.Layout :=
  (l.1 ++ r.1, l.2 ++ r.2)

private theorem joinLayout_mem {A B : Tanglegram} (h : Disjoint A.labels B.labels)
    {l r : Tanglegram.Layout} (hl : l ∈ A.layouts) (hr : r ∈ B.layouts) :
    joinLayout l r ∈ (join A B h).layouts := by
  apply Finset.mem_product.mpr
  constructor <;> apply Finset.mem_union.mpr
  · exact Or.inl (Finset.mem_image.mpr ⟨(l.1, r.1),
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hl).1, (Finset.mem_product.mp hr).1⟩, rfl⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨(l.2, r.2),
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hl).2, (Finset.mem_product.mp hr).2⟩, rfl⟩)

private theorem filter_join_left {A B : Finset Nat} {l r : List Nat} (h : Disjoint A B)
    (hl : ∀ a, a ∈ l ↔ a ∈ A) (hr : ∀ a, a ∈ r ↔ a ∈ B) :
    (l ++ r).filter (fun a => decide (a ∈ A)) = l := by
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro a ha
    simpa only [decide_eq_true_eq] using
      (fun hA => Finset.disjoint_left.mp h hA ((hr a).mp ha) : a ∉ A)
  · intro a ha
    exact decide_eq_true ((hl a).mp ha)

private theorem filter_join_right {A B : Finset Nat} {l r : List Nat} (h : Disjoint A B)
    (hl : ∀ a, a ∈ l ↔ a ∈ A) (hr : ∀ a, a ∈ r ↔ a ∈ B) :
    (l ++ r).filter (fun a => decide (a ∈ B)) = r := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append]
  · intro a ha
    exact decide_eq_true ((hr a).mp ha)
  · intro a ha
    simpa only [decide_eq_true_eq] using
      (fun hB => Finset.disjoint_left.mp h ((hl a).mp ha) hB : a ∉ B)

private theorem idxOf_join_lt {l r : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∉ l) :
    (l ++ r).idxOf a < (l ++ r).idxOf b := by
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb]
  have h := List.idxOf_lt_length_of_mem ha
  omega

private theorem no_crossing_between_blocks {A B : Tanglegram} (h : Disjoint A.labels B.labels)
    {l r : Tanglegram.Layout} (hl : l ∈ A.layouts) {a b : Nat}
    (ha : a ∈ A.labels) (hb : b ∈ B.labels) :
    ¬ Tanglegram.Crosses (joinLayout l r) {a, b} := by
  have hn := fun hA => Finset.disjoint_left.mp h hA hb
  have left_order := idxOf_join_lt (r := r.1) ((mem_layout_labels_left hl a).mpr ha)
    (fun hb => hn ((mem_layout_labels_left hl b).mp hb))
  have right_order := idxOf_join_lt (r := r.2) ((mem_layout_labels_right hl a).mpr ha)
    (fun hb => hn ((mem_layout_labels_right hl b).mp hb))
  rintro ⟨x, hx, y, hy, hxy, hyx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (Nat.lt_irrefl _ hxy)
  · exact (Nat.not_lt_of_ge right_order.le) hyx
  · exact (Nat.not_lt_of_ge left_order.le) hxy
  · exact (Nat.lt_irrefl _ hxy)

/-- Joining with a synchronized block order adds crossing costs, even after
restricting to an arbitrary subset of either block. -/
theorem join_crossingNumberOn (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    (W : Finset Nat) :
    crossingNumberOn (join A B h) W = crossingNumberOn A W + crossingNumberOn B W := by
  apply Nat.le_antisymm _ (join_crossingNumberOn_ge A B h W)
  obtain ⟨l, hl, hcl⟩ := exists_crossingNumberOn_layout A W
  obtain ⟨r, hr, hcr⟩ := exists_crossingNumberOn_layout B W
  let j := joinLayout l r
  have hj : j ∈ (join A B h).layouts := joinLayout_mem h hl hr
  have hfilterA : filterLayout A.labels j = l := by
    apply Prod.ext
    · exact filter_join_left h (mem_layout_labels_left hl) (mem_layout_labels_left hr)
    · exact filter_join_left h (mem_layout_labels_right hl) (mem_layout_labels_right hr)
  have hfilterB : filterLayout B.labels j = r := by
    apply Prod.ext
    · exact filter_join_right h (mem_layout_labels_left hl) (mem_layout_labels_left hr)
    · exact filter_join_right h (mem_layout_labels_right hl) (mem_layout_labels_right hr)
  have hcontainer :
      crossingsOn (join A B h) W j ⊆
        crossingsOn (join A B h) (A.labels ∩ W) j ∪
        crossingsOn (join A B h) (B.labels ∩ W) j := by
    intro p hp
    obtain ⟨hc, hW⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpair, hcross⟩ := Finset.mem_filter.mp hc
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair
    rw [join_labels] at hsub
    apply Finset.mem_union.mpr
    by_cases hA : p ⊆ A.labels
    · exact Or.inl (Finset.mem_filter.mpr ⟨hc, Finset.subset_inter hA hW⟩)
    by_cases hB : p ⊆ B.labels
    · exact Or.inr (Finset.mem_filter.mpr ⟨hc, Finset.subset_inter hB hW⟩)
    obtain ⟨a, ha, haB⟩ := Finset.not_subset.mp hB
    obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hA
    have haA := (Finset.mem_union.mp (hsub ha)).resolve_right haB
    have hbB := (Finset.mem_union.mp (hsub hb)).resolve_left hbA
    have hn : a ≠ b := fun heq => hbA (heq ▸ haA)
    have hset : ({a, b} : Finset Nat) = p := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      · rw [hcard, Finset.card_eq_two.mpr ⟨a,b,hn,rfl⟩]
    exact (no_crossing_between_blocks h hl haA hbB (hset.symm ▸ hcross)).elim
  have hcost := Finset.card_le_card hcontainer
  have hc := crosses_in_child A B h hj W
  rw [hfilterA, hfilterB] at hc
  rw [Finset.card_union_of_disjoint (child_crossings_disjoint A B h j W),
    ← hc.1, ← hc.2, hcl, hcr] at hcost
  exact (crossingNumberOn_le (join A B h) W hj).trans hcost

theorem crossingNumberOn_inter_labels (T : Tanglegram) (W : Finset Nat) :
    crossingNumberOn T (W ∩ T.labels) = crossingNumberOn T W := by
  have eq (l : Tanglegram.Layout) : crossingsOn T (W ∩ T.labels) l = crossingsOn T W l := by
    ext p
    simp only [crossingsOn, Finset.mem_filter]
    refine and_congr_right (fun hc => ?_)
    have hlabels := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hc).1).1
    exact ⟨fun h a ha => (Finset.mem_inter.mp (h ha)).1,
      fun h a ha => Finset.mem_inter.mpr ⟨h ha, hlabels ha⟩⟩
  simp only [crossingNumberOn, crossingCountsOn, eq]

theorem crossingNumberOn_of_all {T : Tanglegram} {W : Finset Nat} (h : T.labels ⊆ W) :
    crossingNumberOn T W = T.crossingNumber := by
  rw [← crossingNumberOn_inter_labels T W, Finset.inter_eq_right.mpr h,
    crossingNumberOn_labels]

theorem crossingNumberOn_le_crossingNumber (T : Tanglegram) (W : Finset Nat) :
    crossingNumberOn T W ≤ T.crossingNumber := by
  rw [← crossingNumberOn_inter_labels T W, ← crossingNumberOn_labels T]
  exact crossingNumberOn_mono T Finset.inter_subset_right

private theorem crossingNumberOn_empty' (T : Tanglegram) :
    crossingNumberOn T ∅ = 0 := by
  obtain ⟨l, hl⟩ := T.layouts_nonempty
  have he : crossingsOn T ∅ l = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hc, hsub⟩ := Finset.mem_filter.mp hp
    have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hc).1).2
    have hep := Finset.subset_empty.mp hsub
    simp [hep] at hcard
  have h := crossingNumberOn_le T ∅ hl
  simpa [he] using h

theorem RCritical.crossingNumberOn_lt_of_missing {T : Tanglegram} {r : Nat} {W : Finset Nat}
    (h : RCritical r T) (hmiss : ¬ T.labels ⊆ W) : crossingNumberOn T W < r := by
  let U := W ∩ T.labels
  have hsub : U ⊂ T.labels := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_right, fun he => hmiss (he ▸ Finset.inter_subset_left)⟩
  rw [← crossingNumberOn_inter_labels T W]
  by_cases hn : U.Nonempty
  · exact h.2.2 U hsub hn
  · rw [show W ∩ T.labels = ∅ from Finset.not_nonempty_iff_eq_empty.mp hn,
      crossingNumberOn_empty']
    exact h.1

theorem join_crossingNumber (A B : Tanglegram) (h : Disjoint A.labels B.labels) :
    (join A B h).crossingNumber = A.crossingNumber + B.crossingNumber := by
  rw [← crossingNumberOn_labels (join A B h), join_crossingNumberOn, join_labels,
    crossingNumberOn_of_all Finset.subset_union_left,
    crossingNumberOn_of_all Finset.subset_union_right]

theorem join_critical {A B : Tanglegram} {r s : Nat} (h : Disjoint A.labels B.labels)
    (hA : RCritical r A) (hB : RCritical s B) (hcA : A.crossingNumber = r)
    (hcB : B.crossingNumber = s) : RCritical (r+s) (join A B h) := by
  have hcost : (join A B h).crossingNumber = r+s := by rw [join_crossingNumber, hcA, hcB]
  have hr := hA.1
  refine ⟨by omega, hcost.ge, fun W hsub _ => ?_⟩
  have hboundA := crossingNumberOn_le_crossingNumber A W
  have hboundB := crossingNumberOn_le_crossingNumber B W
  rw [join_crossingNumberOn]
  by_cases hallA : A.labels ⊆ W
  · have hmissB : ¬ B.labels ⊆ W := by
      intro hallB
      have hwhole : (join A B h).labels ⊆ W := by
        rw [join_labels]
        exact Finset.union_subset hallA hallB
      exact (Finset.ssubset_iff_subset_ne.mp hsub).2
        (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hsub).1 hwhole)
    have hb := hB.crossingNumberOn_lt_of_missing hmissB
    omega
  · have ha := hA.crossingNumberOn_lt_of_missing hallA
    omega

private theorem mem_quartet_labels (a x : Nat) :
    x ∈ (quartet a).labels ↔ a ≤ x ∧ x < a + 4 := by
  rw [quartet_labels]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private def quartetBlocks : (n : Nat) →
    {T : Tanglegram // T.labels = Finset.range (4 * (n + 1)) ∧
      T.crossingNumber = n+1 ∧ RCritical (n+1) T}
  | 0 => ⟨quartet 0, by
      refine ⟨?_, quartet_crossingNumber 0, quartet_oneCritical 0⟩
      ext x
      simp [mem_quartet_labels]⟩
  | n + 1 => by
      let p := quartetBlocks n
      let A := p.val
      let B := quartet (4 * (n+1))
      have hA : A.labels = Finset.range (4*(n+1)) := p.property.1
      have hd : Disjoint A.labels B.labels := by
        apply Finset.disjoint_left.mpr
        intro x hxA hxB
        rw [hA, Finset.mem_range] at hxA
        exact (Nat.not_le_of_lt hxA) ((mem_quartet_labels _ _).mp hxB).1
      refine ⟨join A B hd, ?_, ?_, ?_⟩
      · rw [join_labels, hA]
        ext x
        simp only [Finset.mem_union, Finset.mem_range, B, mem_quartet_labels]
        omega
      · rw [join_crossingNumber, p.property.2.1, quartet_crossingNumber]
      · exact join_critical hd p.property.2.2 (quartet_oneCritical _) p.property.2.1
          (quartet_crossingNumber _)

theorem exists_rCritical_four_mul (r : Nat) (hr : 0 < r) :
    ∃ T : Tanglegram, RCritical r T ∧ T.crossingNumber = r ∧ T.labels.card = 4*r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hlabels, hcost, hcrit⟩ := quartetBlocks n
  exact ⟨T, hcrit, hcost, by rw [hlabels, Finset.card_range]⟩

theorem exact_first_critical_maximum :
    (∃ T : Tanglegram, RCritical 1 T ∧ T.labels.card = 4) ∧
      ∀ T : Tanglegram, RCritical 1 T → T.labels.card ≤ 4 :=
  ⟨⟨quartet 0, quartet_oneCritical _, quartet_labels_card _⟩, oneCritical_size_bound⟩

end Critical
