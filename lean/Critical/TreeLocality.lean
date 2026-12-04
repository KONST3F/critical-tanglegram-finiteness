import Critical.Locality
import Critical.Square
import Critical.TreeEdges

namespace Critical

open Tanglegrams Tanglegrams.PlaneTree

variable {T : Tanglegram}

private noncomputable def parent (v : T.ComparisonVertex) :
    Option (PairEdge T × T.ComparisonVertex) :=
  match v with
  | .inl l =>
      if cutClade l.val = cutClade (spanRight l).val then none
      else some (spanRight_edge l, .inr (spanRight l))
  | .inr r => some (spanLeft_edge r, .inl (spanLeft r))

private def vertexRank (v : T.ComparisonVertex) : Nat :=
  match v with
  | .inl l => 2 * (T.labels.card - (cutClade l.val).card)
  | .inr r => 2 * (T.labels.card - (cutClade r.val).card) + 1

private theorem leftCard_le (l : LeftNode T) : (cutClade l.val).card ≤ T.labels.card :=
  Finset.card_le_card (forkCut_subset l.property)

private theorem rightCard_le (r : RightNode T) : (cutClade r.val).card ≤ T.labels.card := by
  rw [← right_labels_eq T]
  exact Finset.card_le_card (forkCut_subset r.property)

private theorem parent_decreases {x y : T.ComparisonVertex} {e : PairEdge T}
    (h : parent x = some (e,y)) : vertexRank y < vertexRank x := by
  cases x with
  | inl l =>
      by_cases heq : cutClade l.val = cutClade (spanRight l).val
      · simp [parent, heq] at h
      · simp only [parent, ite_eq_right heq, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        have hlt : (cutClade l.val).card < (cutClade (spanRight l).val).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(spansRight l).1, heq⟩)
        have hub := rightCard_le (spanRight l)
        simp only [vertexRank]
        omega
  | inr r =>
      simp only [parent, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      have hle := Finset.card_le_card (spansLeft r).1
      simp only [vertexRank]
      omega

private theorem parent_incident {x y : T.ComparisonVertex} {e : PairEdge T}
    (h : parent x = some (e,y)) :
    (x = .inl (leftCut e) ∧ y = .inr (rightCut e)) ∨
      (x = .inr (rightCut e) ∧ y = .inl (leftCut e)) := by
  cases x with
  | inl l =>
      by_cases heq : cutClade l.val = cutClade (spanRight l).val
      · simp [parent, heq] at h
      · simp only [parent, ite_eq_right heq, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2]
        exact Or.inl ⟨congrArg Sum.inl (spanRight_edge_ends l).1.symm,
          congrArg Sum.inr (spanRight_edge_ends l).2.symm⟩
  | inr r =>
      simp only [parent, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      exact Or.inr ⟨congrArg Sum.inr (spanLeft_edge_ends r).2.symm,
        congrArg Sum.inl (spanLeft_edge_ends r).1.symm⟩

private def ParentEdge (e : PairEdge T) : Prop :=
  ∃ x y, parent x = some (e,y)

private def Comparable (e : PairEdge T) : Prop :=
  cutClade (leftCut e).val ⊆ cutClade (rightCut e).val ∨
    cutClade (rightCut e).val ⊆ cutClade (leftCut e).val

private theorem parent_comparable {e : PairEdge T} (h : ParentEdge e) : Comparable e := by
  obtain ⟨x, y, h⟩ := h
  cases x with
  | inl l =>
      by_cases heq : cutClade l.val = cutClade (spanRight l).val
      · simp [parent, heq] at h
      · simp only [parent, ite_eq_right heq, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        unfold Comparable
        rw [(spanRight_edge_ends l).1, (spanRight_edge_ends l).2]
        exact Or.inl (spansRight l).1
  | inr r =>
      simp only [parent, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      unfold Comparable
      rw [(spanLeft_edge_ends r).1, (spanLeft_edge_ends r).2]
      exact Or.inr (spansLeft r).1

private noncomputable def edgeRank (e : PairEdge T) : Nat := by
  classical
  exact if ParentEdge e then 0 else if Comparable e then 1
    else 2 + (T.labels.card - (cutClade (leftCut e).val).card) +
      (T.labels.card - (cutClade (rightCut e).val).card)

private theorem rank_le_one {e : PairEdge T} (h : Comparable e) : edgeRank e ≤ 1 := by
  classical
  by_cases hp : ParentEdge e <;> simp [edgeRank, hp, h]

private theorem parent_representative {e : PairEdge T} (h : Comparable e) :
    ∃ a : PairEdge T, leftCut a = leftCut e ∧ rightCut a = rightCut e ∧ ParentEdge a := by
  by_cases hr : cutClade (rightCut e).val ⊆ cutClade (leftCut e).val
  · let r := rightCut e
    exact ⟨spanLeft_edge r, (spanLeft_edge_ends r).1.trans (spanLeft_eq hr),
      (spanLeft_edge_ends r).2, .inr r, .inl (spanLeft r), rfl⟩
  · have hl := h.resolve_right hr
    let l := leftCut e
    have hs : spanRight l = rightCut e := spanRight_eq hl
    refine ⟨spanRight_edge l, (spanRight_edge_ends l).1,
      (spanRight_edge_ends l).2.trans hs, .inl l, .inr (spanRight l), ?_⟩
    have hne : cutClade l.val ≠ cutClade (spanRight l).val := by
      rw [hs]
      exact fun heq => hr heq.ge
    simp [parent, hne]

private theorem clade_inside_spanLeft {e : PairEdge T} (h : ¬ Comparable e) :
    cutClade (leftCut e).val ⊆ (spanLeft (rightCut e)).val.1 ∨
      cutClade (leftCut e).val ⊆ (spanLeft (rightCut e)).val.2 := by
  let l := leftCut e
  let r := rightCut e
  let x := spanLeft r
  have ha := (leftCut_separates e).mem.1
  have ha' := (spansLeft r).1 (rightCut_separates e).mem.1
  rcases forkCuts_child_laminar T.leftNodup l.property x.property ⟨_, ha, ha'⟩ with hl | hl | hl
  · exact (h (Or.inr (hl.symm ▸ (spansLeft r).1))).elim
  · exact hl
  · exact (h (Or.inr ((spansLeft r).1.trans
      (hl.elim (·.trans Finset.subset_union_left) (·.trans Finset.subset_union_right))))).elim

private theorem clade_inside_spanRight {e : PairEdge T} (h : ¬ Comparable e) :
    cutClade (rightCut e).val ⊆ (spanRight (leftCut e)).val.1 ∨
      cutClade (rightCut e).val ⊆ (spanRight (leftCut e)).val.2 := by
  let l := leftCut e
  let r := rightCut e
  let y := spanRight l
  have ha := (rightCut_separates e).mem.1
  have ha' := (spansRight l).1 (leftCut_separates e).mem.1
  rcases forkCuts_child_laminar T.rightNodup r.property y.property ⟨_, ha, ha'⟩ with hr | hr | hr
  · exact (h (Or.inl (hr.symm ▸ (spansRight l).1))).elim
  · exact hr
  · exact (h (Or.inl ((spansRight l).1.trans
      (hr.elim (·.trans Finset.subset_union_left) (·.trans Finset.subset_union_right))))).elim

private theorem scope_of_pair {S : List Nat} {e : PairEdge T} {a b : Nat}
    (h : e.val = {a,b}) (ha : a ∈ S) (hb : b ∈ S) :
    EdgeOn pairLabels S e := by
  change (pairLabels e).1 ∈ S ∧ (pairLabels e).2 ∈ S
  rw [edge_support_iff e, h]
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, List.mem_toFinset] using
    And.intro ha hb

private theorem square_case (e : PairEdge T) (h : ¬ Comparable e) :
    EdgeReduction pairLabels leftCut rightCut edgeRank ParentEdge e := by
  classical
  let l := leftCut e
  let r := rightCut e
  let x := spanLeft r
  let y := spanRight l
  let a := (pairLabels e).1
  let b := (pairLabels e).2
  let B := T.comparisonClades
  have hl := clade_inside_spanLeft h
  have hr := clade_inside_spanRight h
  have hlx := spansLeft r
  have hry := spansRight l
  have witness {C D : Finset Nat} (h : (C ∩ D).Nonempty) : ∃ c ∈ C, c ∈ D := by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Finset.mem_inter.mp hc⟩
  obtain ⟨c, _, d, _, p, hp, q, hq, hlpc, hypc, hxqd, hrqd, hxcd, hycd⟩ :=
    lift_square B (u := .inl l) (v := .inr r) (x := .inl x) (y := .inr y)
      (a := a) (b := b) (leftCut_separates e) (rightCut_separates e) hl hr
      (witness hry.2.1) (witness hry.2.2) (witness hlx.2.1) (witness hlx.2.2)
  obtain ⟨f, hf, hfl, hfr⟩ := exists_edge_with_cuts (l := l) (r := y) hlpc hypc
  obtain ⟨g, hg, hgl, hgr⟩ := exists_edge_with_cuts (l := x) (r := r) hxqd hrqd
  obtain ⟨i, hi, hil, hir⟩ := exists_edge_with_cuts (l := x) (r := y) hxcd hycd
  have hple : ¬ ParentEdge e := fun hp => h (parent_comparable hp)
  have hre : edgeRank e = 2 + (T.labels.card - (cutClade l.val).card) +
      (T.labels.card - (cutClade r.val).card) := by
    simp [edgeRank, hple, h, l, r]
  have hrf := rank_le_one (e := f) (by exact Or.inl (hfl.symm ▸ hfr.symm ▸ hry.1))
  have hrg := rank_le_one (e := g) (by exact Or.inr (hgl.symm ▸ hgr.symm ▸ hlx.1))
  have hri : edgeRank i < edgeRank e := by
    by_cases hc : Comparable i
    · have hsmall := rank_le_one hc
      omega
    · have hp : ¬ ParentEdge i := fun hi => hc (parent_comparable hi)
      have hli : (cutClade l.val).card < (cutClade x.val).card := by
        obtain ⟨hn₁, hn₂⟩ := forkCut_children_nonempty x.property
        exact Finset.card_lt_card
          (cutClade_strict_of_child (forkCut_children_disjoint T.leftNodup x.property) hn₁ hn₂ hl)
      have hri : (cutClade r.val).card < (cutClade y.val).card := by
        obtain ⟨hn₁, hn₂⟩ := forkCut_children_nonempty y.property
        exact Finset.card_lt_card
          (cutClade_strict_of_child (forkCut_children_disjoint T.rightNodup y.property) hn₁ hn₂ hr)
      have hx := leftCard_le x
      have hy := rightCard_le y
      rw [hre]
      simp only [edgeRank, hp, hc, ite_false, hil, hir]
      omega
  let S := [a,b,c,d]
  have hpS : p ∈ S := by rcases hp with rfl | rfl <;> simp [S]
  have hqS : q ∈ S := by rcases hq with rfl | rfl <;> simp [S]
  refine .square f g i hfl hgr (hfr.trans hir.symm) (hgl.trans hil.symm)
    (by omega) (by omega) hri ⟨S, by simp [S], ?_, ?_, ?_, ?_⟩
  · exact scope_of_pair (pairLabels_spec e).2 (by simp [S, a]) (by simp [S, b])
  · exact scope_of_pair hf hpS (by simp [S])
  · exact scope_of_pair hg hqS (by simp [S])
  · exact scope_of_pair hi (by simp [S]) (by simp [S])

private theorem reduces (e : PairEdge T) :
    EdgeReduction pairLabels leftCut rightCut edgeRank ParentEdge e := by
  classical
  by_cases hp : ParentEdge e
  · exact .parent hp
  by_cases hc : Comparable e
  · obtain ⟨a, hl, hr, ha⟩ := parent_representative hc
    exact .parallel a hl hr (by simp [edgeRank, ha, hp, hc])
  · exact square_case e hc

/-- Locality data for the exact inversion mask of a pair of full binary trees. -/
noncomputable def treeLocality (T : Tanglegram) :
    LocalityData Nat (LeftNode T) (RightNode T) (PairEdge T) where
  leaves := pairLabels
  left := leftCut
  right := rightCut
  vertexRank := vertexRank
  edgeRank := edgeRank
  parent := parent
  parent_decreases := parent_decreases
  parent_incident := parent_incident
  reduce := reduces

end Critical
