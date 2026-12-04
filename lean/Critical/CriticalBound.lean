import Critical.TreeBridge
import Critical.TreeLocality
import Critical.Threshold

/-! Crossing masks and restricted layouts for the concrete tanglegram model. -/

namespace Critical

open Tanglegrams
open TreeBridge

private def extendCutBits (s : Finset PlaneTree.ForkCut) (bits : ↥s → Bool)
    (c : PlaneTree.ForkCut) : Bool :=
  if h : c ∈ s then bits ⟨c, h⟩ else false

private def leftBits {T : Tanglegram} (x : LeftNode T ⊕ RightNode T → Bool) :=
  extendCutBits T.left.forkCuts (fun c => x (.inl c))

private def rightBits {T : Tanglegram} (x : LeftNode T ⊕ RightNode T → Bool) :=
  extendCutBits T.right.forkCuts (fun c => x (.inr c))

def layoutOfCutBits (T : Tanglegram) (x : LeftNode T ⊕ RightNode T → Bool) :
    Tanglegram.Layout :=
  layoutOf T (ofCutBits T.left (leftBits x)) (ofCutBits T.right (rightBits x))

theorem layoutOfCutBits_mem (T : Tanglegram) (x : LeftNode T ⊕ RightNode T → Bool) :
    layoutOfCutBits T x ∈ T.layouts :=
  layoutOf_mem T _ _

theorem exists_layoutOfCutBits (T : Tanglegram) {layout : Tanglegram.Layout}
    (h : layout ∈ T.layouts) :
    ∃ x : LeftNode T ⊕ RightNode T → Bool, layoutOfCutBits T x = layout := by
  obtain ⟨ol, or, rfl⟩ := (mem_layouts_iff_exists_orientation T layout).mp h
  let x : LeftNode T ⊕ RightNode T → Bool :=
    Sum.elim (fun c => readCutBit T.left ol c.val) (fun c => readCutBit T.right or c.val)
  have hl : ofCutBits T.left (leftBits x) = ol := by
    rw [← ofCutBits_readCutBit T.leftNodup ol]
    apply ofCutBits_congr
    intro c hc
    simp [leftBits, extendCutBits, hc, x]
  have hr : ofCutBits T.right (rightBits x) = or := by
    rw [← ofCutBits_readCutBit T.rightNodup or]
    apply ofCutBits_congr
    intro c hc
    simp [rightBits, extendCutBits, hc, x]
  exact ⟨x, by simp only [layoutOfCutBits, hl, hr]⟩

noncomputable def referenceMask (T : Tanglegram) (e : PairEdge T) : Bool :=
  crossingParity T (reference T.left) (reference T.right) (pairLabels e).1 (pairLabels e).2

theorem crossings_at_edge_iff (T : Tanglegram) (x : LeftNode T ⊕ RightNode T → Bool)
    (e : PairEdge T) :
    e.val ∈ T.crossings (layoutOfCutBits T x) ↔
      ((referenceMask T e ^^ x (.inl (leftCut e))) ^^ x (.inr (rightCut e))) = true := by
  have ha := edge_subset e (pairLabels_mem e).1
  have hb := edge_subset e (pairLabels_mem e).2
  have hne := (pairLabels_spec e).1
  rw [Tanglegram.crossings, Finset.mem_filter]
  refine (and_iff_right e.property).trans ?_
  rw [(pairLabels_spec e).2, layoutOfCutBits,
    crosses_pair_iff T _ _ ha hb hne, crossingParity_eq_ref_xor T _ _ ha hb hne,
    pairFlip_ofCutBits _ T.leftNodup (leftCut e).property (leftCut_separates e),
    pairFlip_ofCutBits _ T.rightNodup (rightCut e).property (rightCut_separates e)]
  simp [referenceMask, leftBits, rightBits, extendCutBits, (leftCut e).property, (rightCut e).property]

def crossingsOn (T : Tanglegram) (W : Finset Nat) (layout : Tanglegram.Layout) :
    Finset (Finset Nat) :=
  (T.crossings layout).filter (fun pair => pair ⊆ W)

def crossingCountsOn (T : Tanglegram) (W : Finset Nat) : Finset Nat :=
  T.layouts.image (fun l => (crossingsOn T W l).card)

theorem crossingCountsOn_nonempty (T : Tanglegram) (W : Finset Nat) :
    (crossingCountsOn T W).Nonempty :=
  T.layouts_nonempty.image _

def crossingNumberOn (T : Tanglegram) (W : Finset Nat) : Nat :=
  (crossingCountsOn T W).min' (crossingCountsOn_nonempty T W)

theorem crossingNumberOn_le (T : Tanglegram) (W : Finset Nat) {l : Tanglegram.Layout}
    (h : l ∈ T.layouts) : crossingNumberOn T W ≤ (crossingsOn T W l).card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ h)

theorem exists_crossingNumberOn_layout (T : Tanglegram) (W : Finset Nat) :
    ∃ l ∈ T.layouts, (crossingsOn T W l).card = crossingNumberOn T W :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem crossingNumberOn_mono (T : Tanglegram) {W V : Finset Nat} (h : W ⊆ V) :
    crossingNumberOn T W ≤ crossingNumberOn T V := by
  obtain ⟨l, hl, hcard⟩ := exists_crossingNumberOn_layout T V
  have pairSubset : crossingsOn T W l ⊆ crossingsOn T V l := by
    intro p hp
    obtain ⟨hcrosses, hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hcrosses, hp'.trans h⟩
  rw [← hcard]
  exact (crossingNumberOn_le T W hl).trans (Finset.card_le_card pairSubset)

theorem crossingNumberOn_labels (T : Tanglegram) : crossingNumberOn T T.labels = T.crossingNumber := by
  have eq (l : Tanglegram.Layout) : crossingsOn T T.labels l = T.crossings l := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
  have counts : crossingCountsOn T T.labels = T.crossingCounts := by
    simp only [crossingCountsOn, eq, Tanglegram.crossingCounts]
  unfold crossingNumberOn Tanglegram.crossingNumber
  simp only [counts]

private theorem prune_some_of_label {t : PlaneTree} {W : Finset Nat} {a : Nat}
    (ht : a ∈ t.leafOrder) (ha : a ∈ W) : ∃ u, t.prune W = some u := by
  cases he : t.prune W with
  | some u => exact ⟨u, rfl⟩
  | none =>
    have h := t.leafOrder_prune W
    rw [he] at h
    change [] = _ at h
    have hm : a ∈ t.leafOrder.filter (fun x => decide (x ∈ W)) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true ha⟩
    rw [← h] at hm
    simp at hm

theorem exists_pruned_tanglegram (T : Tanglegram) (W : Finset Nat)
    (hne : (T.labels ∩ W).Nonempty) :
    ∃ U : Tanglegram, T.left.prune W = some U.left ∧ T.right.prune W = some U.right := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hlabels, hxW⟩ := Finset.mem_inter.mp hx
  obtain ⟨l, hl⟩ := prune_some_of_label (List.mem_toFinset.mp hlabels) hxW
  have hright : x ∈ T.right.leafOrder := by
    change x ∈ T.left.leafOrder.toFinset at hlabels
    exact List.mem_toFinset.mp (T.sameLabels ▸ hlabels)
  obtain ⟨r, hr⟩ := prune_some_of_label hright hxW
  have same : l.leafOrder.toFinset = r.leafOrder.toFinset := by
    ext a
    simp only [List.mem_toFinset, prune_label_mem_iff W hl a, prune_label_mem_iff W hr a]
    have hlr : a ∈ T.left.leafOrder ↔ a ∈ T.right.leafOrder := by
      rw [← List.mem_toFinset, ← List.mem_toFinset, T.sameLabels]
    rw [hlr]
  exact ⟨⟨l, r, prune_nodup W hl T.leftNodup, prune_nodup W hr T.rightNodup, same⟩, hl, hr⟩

theorem pruned_labels (T U : Tanglegram) (W : Finset Nat) (hl : T.left.prune W = some U.left) :
    U.labels = T.labels ∩ W := by
  ext a
  simp only [Tanglegram.labels, Finset.mem_inter, List.mem_toFinset, prune_label_mem_iff W hl a]

theorem pruned_layouts (T U : Tanglegram) (W : Finset Nat)
    (hl : T.left.prune W = some U.left) (hr : T.right.prune W = some U.right) :
    U.layouts = T.layouts.image (filterLayout W) := by
  have hL : T.left.restrictedFrontiers W = U.left.frontiers := by
    rw [PlaneTree.restrictedFrontiers_eq_prune, hl]
    rfl
  have hR : T.right.restrictedFrontiers W = U.right.frontiers := by
    rw [PlaneTree.restrictedFrontiers_eq_prune, hr]
    rfl
  ext z
  constructor
  · intro hz
    obtain ⟨hzl, hzr⟩ := Finset.mem_product.mp hz
    obtain ⟨l, hlf, hlEq⟩ := Finset.mem_image.mp (hL ▸ hzl :
      z.1 ∈ T.left.restrictedFrontiers W)
    obtain ⟨r, hrf, hrEq⟩ := Finset.mem_image.mp (hR ▸ hzr :
      z.2 ∈ T.right.restrictedFrontiers W)
    exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨hlf, hrf⟩,
      Prod.ext hlEq hrEq⟩
  · intro hz
    obtain ⟨l, hf, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlf, hrf⟩ := Finset.mem_product.mp hf
    exact Finset.mem_product.mpr
      ⟨hL ▸ Finset.mem_image_of_mem _ hlf, hR ▸ Finset.mem_image_of_mem _ hrf⟩

theorem pruned_crossings (T U : Tanglegram) (W : Finset Nat)
    (hl : T.left.prune W = some U.left) {l : Tanglegram.Layout} (h : l ∈ T.layouts) :
    U.crossings (filterLayout W l) = crossingsOn T W l := by
  ext pair
  simp only [Tanglegram.crossings, crossingsOn, Finset.mem_filter, Finset.mem_powersetCard,
    pruned_labels T U W hl]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hx⟩
    have ht : pair ⊆ T.labels := fun x hx' => (Finset.mem_inter.mp (hsub hx')).1
    have hw : pair ⊆ W := fun x hx' => (Finset.mem_inter.mp (hsub hx')).2
    exact ⟨⟨⟨ht, hcard⟩, (crosses_filterLayout_iff T W h hsub).mp hx⟩, hw⟩
  · rintro ⟨⟨⟨ht, hcard⟩, hx⟩, hw⟩
    have hsub : pair ⊆ T.labels ∩ W := fun x hx' => Finset.mem_inter.mpr ⟨ht hx', hw hx'⟩
    exact ⟨⟨hsub, hcard⟩, (crosses_filterLayout_iff T W h hsub).mpr hx⟩

theorem crossingNumberOn_eq_of_prune (T U : Tanglegram) (W : Finset Nat)
    (hl : T.left.prune W = some U.left) (hr : T.right.prune W = some U.right) :
    crossingNumberOn T W = U.crossingNumber := by
  have counts : crossingCountsOn T W = U.crossingCounts := by
    ext m
    constructor
    · intro hm
      obtain ⟨l, hlayout, hcard⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr
        ⟨filterLayout W l, (pruned_layouts T U W hl hr).symm ▸ Finset.mem_image_of_mem _ hlayout,
          (congrArg Finset.card (pruned_crossings T U W hl hlayout)).trans hcard⟩
    · intro hm
      obtain ⟨inner, hinner, hc⟩ := Finset.mem_image.mp hm
      obtain ⟨l, hlayout, rfl⟩ := Finset.mem_image.mp (pruned_layouts T U W hl hr ▸ hinner)
      exact Finset.mem_image.mpr
        ⟨l, hlayout, (congrArg Finset.card (pruned_crossings T U W hl hlayout)).symm.trans hc⟩
  unfold crossingNumberOn Tanglegram.crossingNumber
  simp only [counts]

/-- A set of original edges specifies the exact crossings on the retained labels. -/
def RestrictedLayout (T : Tanglegram) (W : Finset Nat) (X : Finset (PairEdge T)) : Prop :=
  ∃ l ∈ T.layouts, ∀ e : PairEdge T, e.val ⊆ W → (e.val ∈ T.crossings l ↔ e ∈ X)

noncomputable def maskDifference (T : Tanglegram) (X : Finset (PairEdge T)) (e : PairEdge T) :
    Bool :=
  referenceMask T e ^^ decide (e ∈ X)

private theorem xor_mask_iff (r l h : Bool) (p : Prop) [Decidable p] :
    ((((r ^^ l) ^^ h) = true) ↔ p) ↔ (l ^^ h) = (r ^^ decide p) := by
  cases r <;> cases l <;> cases h <;> by_cases hp : p <;> simp [hp]

theorem feasibleOn_iff_restrictedLayout (T : Tanglegram) (W : Finset Nat)
    (X : Finset (PairEdge T)) :
    (treeLocality T).FeasibleOn (maskDifference T X) W.toList ↔ RestrictedLayout T W X := by
  have on_iff (e : PairEdge T) : EdgeOn (treeLocality T).leaves W.toList e ↔ e.val ⊆ W := by
    change ((pairLabels e).1 ∈ W.toList ∧ (pairLabels e).2 ∈ W.toList) ↔ e.val ⊆ W
    simpa using edge_support_iff (S := W.toList) e
  have atEdge (x : LeftNode T ⊕ RightNode T → Bool) (e : PairEdge T) :
      (e.val ∈ T.crossings (layoutOfCutBits T x) ↔ e ∈ X) ↔
        (treeLocality T).Satisfies (maskDifference T X) x e := by
    rw [crossings_at_edge_iff]
    exact xor_mask_iff _ _ _ _
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨layoutOfCutBits T x, layoutOfCutBits_mem T x,
      fun e he => (atEdge x e).mpr (hx e ((on_iff e).mpr he))⟩
  · rintro ⟨l, hl, h⟩
    obtain ⟨x, rfl⟩ := exists_layoutOfCutBits T hl
    exact ⟨x, fun e he => (atEdge x e).mp (h e ((on_iff e).mp he))⟩

theorem feasible_iff_exact_layout (T : Tanglegram) (X : Finset (PairEdge T)) :
    (treeLocality T).Feasible (maskDifference T X) ↔ RestrictedLayout T T.labels X := by
  rw [← feasibleOn_iff_restrictedLayout]
  refine ⟨fun ⟨x, h⟩ => ⟨x, fun e _ => h e⟩, fun ⟨x, h⟩ => ⟨x, fun e => h e ?_⟩⟩
  change (pairLabels e).1 ∈ T.labels.toList ∧ (pairLabels e).2 ∈ T.labels.toList
  simpa using And.intro (edge_subset e (pairLabels_mem e).1) (edge_subset e (pairLabels_mem e).2)

/-- Every exact crossing mask is determined by its restrictions to at most four labels. -/
theorem exact_layout_iff_four_labels (T : Tanglegram) (X : Finset (PairEdge T)) :
    RestrictedLayout T T.labels X ↔
      ∀ W : Finset Nat, W ⊆ T.labels → W.card ≤ 4 → RestrictedLayout T W X := by
  constructor
  · rintro ⟨l, hl, h⟩ W hW _
    exact ⟨l, hl, fun e he => h e (he.trans hW)⟩
  · intro h
    apply (feasible_iff_exact_layout T X).mp
    apply ((treeLocality T).exactMask_local (maskDifference T X)).mpr
    intro S hS
    let W := S.toFinset ∩ T.labels
    have hW : W.card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans
      ((List.toFinset_card_le S).trans hS)
    obtain ⟨x, hx⟩ := (feasibleOn_iff_restrictedLayout T W X).mpr
      (h W Finset.inter_subset_right hW)
    refine ⟨x, fun e he => hx e ?_⟩
    change (pairLabels e).1 ∈ S ∧ (pairLabels e).2 ∈ S at he
    change (pairLabels e).1 ∈ W.toList ∧ (pairLabels e).2 ∈ W.toList
    exact ⟨Finset.mem_toList.mpr
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr he.1, edge_subset e (pairLabels_mem e).1⟩),
      Finset.mem_toList.mpr
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr he.2, edge_subset e (pairLabels_mem e).2⟩)⟩

def edgeMask (T : Tanglegram) (W : Finset Nat) (l : Tanglegram.Layout) : Finset (PairEdge T) :=
  (T.labels.powersetCard 2).attach.filter (fun e => e.val ∈ crossingsOn T W l)

private theorem edgeMask_card (T : Tanglegram) (W : Finset Nat) (l : Tanglegram.Layout) :
    (edgeMask T W l).card = (crossingsOn T W l).card := by
  let embed : PairEdge T ↪ Finset Nat := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  have hm : (edgeMask T W l).map embed = crossingsOn T W l := by
    ext pair
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2
    · intro hp
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact ⟨⟨pair, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩, rfl⟩
  rw [← hm, Finset.card_map]

theorem crossingNumberOn_lt_iff (T : Tanglegram) (W : Finset Nat) (r : Nat) :
    crossingNumberOn T W < r ↔
      ∃ X : Finset (PairEdge T), X.card < r ∧ RestrictedLayout T W X := by
  constructor
  · intro hn
    obtain ⟨l, hl, hc⟩ := exists_crossingNumberOn_layout T W
    refine ⟨edgeMask T W l, by rw [edgeMask_card, hc]; exact hn, l, hl, ?_⟩
    intro e he
    simp [edgeMask, crossingsOn, he]
  · rintro ⟨X, hX, l, hl, hx⟩
    have hsub : edgeMask T W l ⊆ X := by
      intro e he
      have h := Finset.mem_filter.mp (Finset.mem_filter.mp he).2
      exact (hx e h.2).mp h.1
    have hc := Finset.card_le_card hsub
    rw [edgeMask_card] at hc
    exact lt_of_le_of_lt (le_trans (crossingNumberOn_le T W hl) hc) hX

private theorem crossingNumberOn_inter (T : Tanglegram) (W : Finset Nat) :
    crossingNumberOn T (T.labels ∩ W) = crossingNumberOn T W := by
  have eq (l : Tanglegram.Layout) : crossingsOn T (T.labels ∩ W) l = crossingsOn T W l := by
    ext pair
    simp only [crossingsOn, Finset.mem_filter]
    refine and_congr_right (fun h => ?_)
    have hp := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).1
    exact ⟨fun h x hx => (Finset.mem_inter.mp (h hx)).2,
      fun h x hx => Finset.mem_inter.mpr ⟨hp hx, h hx⟩⟩
  simp only [crossingNumberOn, crossingCountsOn, eq]

private theorem crossingNumberOn_empty (T : Tanglegram) : crossingNumberOn T ∅ = 0 := by
  obtain ⟨l, hl⟩ := T.layouts_nonempty
  have he : crossingsOn T ∅ l = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pair h
    have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    have hp : pair = ∅ := Finset.subset_empty.mp (Finset.mem_filter.mp h).2
    simp [hp] at hcard
  have hb := crossingNumberOn_le T ∅ hl
  simpa [he] using hb

private abbrev ConcreteCheck (T : Tanglegram) :=
  {p : List (PairEdge T) × List Nat // (treeLocality T).TinyCheck p.1 p.2}

private theorem parity_congr_list {α : Type} {d d' : α → Bool} {es : List α}
    (h : ∀ e ∈ es, d e = d' e) :
    LocalityData.parity d es = LocalityData.parity d' es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [LocalityData.parity]
    rw [h e (by simp), ih (fun a ha => h a (by simp [ha]))]

private noncomputable def checkSystem (T : Tanglegram) : LocalSystem (PairEdge T) (ConcreteCheck T) where
  support q := q.val.1.toFinset
  accepts q X := LocalityData.parity (maskDifference T X) q.val.1 = false
  localSupport q X Y h := by
    have hEq : LocalityData.parity (maskDifference T X) q.val.1 =
        LocalityData.parity (maskDifference T Y) q.val.1 := by
      apply parity_congr_list
      intro e he
      have hs : e ∈ q.val.1.toFinset := List.mem_toFinset.mpr he
      have hmem : e ∈ X ↔ e ∈ Y := by
        have heq : e ∈ X ∩ q.val.1.toFinset ↔ e ∈ Y ∩ q.val.1.toFinset := by rw [h]
        simpa [hs] using heq
      simp [maskDifference, hmem]
    rw [hEq]

private theorem checkSystem_accepts_iff (T : Tanglegram) (X : Finset (PairEdge T)) :
    (checkSystem T).Accepts X ↔ (treeLocality T).Feasible (maskDifference T X) := by
  rw [LocalityData.feasible_iff_tinyChecks]
  exact ⟨fun h es S hc => h ⟨(es, S), hc⟩, fun h q => h q.val.1 q.val.2 q.property⟩

theorem exists_small_restriction_crossing_threshold (T : Tanglegram) (r : Nat)
    (hr : 0 < r) (ht : r ≤ T.crossingNumber) :
    ∃ W : Finset Nat, W ⊆ T.labels ∧ W.Nonempty ∧ W.card ≤ 4 * ((4 ^ r - 1) / 3) ∧
      r ≤ crossingNumberOn T W := by
  classical
  have hno : ∀ X, X.card < r → ¬ (checkSystem T).Accepts X := by
    intro X hx h
    have hR := (feasible_iff_exact_layout T X).mp ((checkSystem_accepts_iff T X).mp h)
    have hc := (crossingNumberOn_lt_iff T T.labels r).mpr ⟨X, hx, hR⟩
    exact (Nat.not_lt_of_ge ht) (crossingNumberOn_labels T ▸ hc)
  have inherits : ∀ W X q, RestrictedLayout T W X → q.val.2.toFinset ⊆ W →
      (checkSystem T).accepts q X := by
    intro W X q h hW
    obtain ⟨x, hx⟩ := (feasibleOn_iff_restrictedLayout T W X).mpr h
    refine q.property.of_feasibleOn (treeLocality T) ⟨x, fun e he => hx e ?_⟩
    change (pairLabels e).1 ∈ W.toList ∧ (pairLabels e).2 ∈ W.toList
    change (pairLabels e).1 ∈ q.val.2 ∧ (pairLabels e).2 ∈ q.val.2 at he
    exact ⟨Finset.mem_toList.mpr (hW (List.mem_toFinset.mpr he.1)),
      Finset.mem_toList.mpr (hW (List.mem_toFinset.mpr he.2))⟩
  obtain ⟨W, _, hw, deny⟩ := exists_nonempty_restriction_threshold (checkSystem T)
    r hr (fun q => q.val.2.toFinset) (RestrictedLayout T)
    (fun q => le_trans (List.toFinset_card_le q.val.1) q.property.coordinates)
    (fun q => le_trans (List.toFinset_card_le q.val.2) q.property.scope) inherits hno
  have hc : r ≤ crossingNumberOn T W := by
    apply Nat.le_of_not_gt
    intro hh
    obtain ⟨X, hx, h⟩ := (crossingNumberOn_lt_iff T W r).mp hh
    exact deny X hx h
  let U := T.labels ∩ W
  have hU : r ≤ crossingNumberOn T U := by
    simpa only [U, crossingNumberOn_inter] using hc
  have nonempty : U.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, crossingNumberOn_empty] at hU
    omega
  exact ⟨U, Finset.inter_subset_left, nonempty,
    le_trans (Finset.card_le_card Finset.inter_subset_right) hw, hU⟩

/-- A crossing-critical tanglegram needs at most the stated number of leaves. -/
theorem crossing_critical_leaf_bound (T : Tanglegram) (r : Nat) (hr : 0 < r)
    (ht : r ≤ T.crossingNumber)
    (critical : ∀ W : Finset Nat, W ⊆ T.labels → W.Nonempty → W ≠ T.labels →
      ∀ U : Tanglegram, T.left.prune W = some U.left → T.right.prune W = some U.right →
        U.crossingNumber < r) :
    T.labels.card ≤ 4 * ((4 ^ r - 1) / 3) := by
  obtain ⟨W, hsub, hne, hcard, hc⟩ := exists_small_restriction_crossing_threshold T r hr ht
  by_cases he : W = T.labels
  · simpa only [he] using hcard
  · obtain ⟨U, hl, hr'⟩ := exists_pruned_tanglegram T W
      (by simpa only [Finset.inter_eq_right.mpr hsub] using hne)
    have hu := critical W hsub hne he U hl hr'
    exact (Nat.not_lt_of_ge (crossingNumberOn_eq_of_prune T U W hl hr' ▸ hc) hu).elim

end Critical
