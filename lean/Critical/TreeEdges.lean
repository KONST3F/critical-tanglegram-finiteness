import Critical.CutFacts

namespace Critical

open Tanglegrams Tanglegrams.PlaneTree

abbrev LeftNode (T : Tanglegram) := ↥T.left.forkCuts
abbrev RightNode (T : Tanglegram) := ↥T.right.forkCuts
abbrev PairEdge (T : Tanglegram) := ↥(T.labels.powersetCard 2)

theorem right_labels_eq (T : Tanglegram) : T.right.leafLabels = T.labels :=
  T.sameLabels.symm

theorem edge_subset {T : Tanglegram} (e : PairEdge T) : e.val ⊆ T.labels :=
  (Finset.mem_powersetCard.mp e.property).1

theorem edge_has_two {T : Tanglegram} (e : PairEdge T) :
    ∃ a b : Nat, a ≠ b ∧ e.val = {a, b} :=
  Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2

noncomputable def pairLabels {T : Tanglegram} (e : PairEdge T) : Nat × Nat :=
  ⟨(edge_has_two e).choose, (edge_has_two e).choose_spec.choose⟩

theorem pairLabels_spec {T : Tanglegram} (e : PairEdge T) :
    (pairLabels e).1 ≠ (pairLabels e).2 ∧ e.val = {(pairLabels e).1, (pairLabels e).2} :=
  (edge_has_two e).choose_spec.choose_spec

theorem pairLabels_mem {T : Tanglegram} (e : PairEdge T) :
    (pairLabels e).1 ∈ e.val ∧ (pairLabels e).2 ∈ e.val := by
  rw [(pairLabels_spec e).2]
  simp

def edgeOfPair {T : Tanglegram} {a b : Nat}
    (ha : a ∈ T.labels) (hb : b ∈ T.labels) (hne : a ≠ b) : PairEdge T :=
  ⟨{a, b}, Finset.mem_powersetCard.mpr
    ⟨by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb,
      Finset.card_eq_two.mpr ⟨a, b, hne, rfl⟩⟩⟩

theorem cutSeparates_pair_iff {c : ForkCut} {a b x y : Nat}
    (hab : a ≠ b) (hxy : x ≠ y) (h : ({a, b} : Finset Nat) = {x, y}) :
    CutSeparates c a b ↔ CutSeparates c x y := by
  have ha : a = x ∨ a = y := by
    have : a ∈ ({x, y} : Finset Nat) := by rw [← h]; simp
    simpa using this
  have hb : b = x ∨ b = y := by
    have : b ∈ ({x, y} : Finset Nat) := by rw [← h]; simp
    simpa using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact ⟨CutSeparates.symm, CutSeparates.symm⟩
  · exact (hab rfl).elim

private theorem pair_in_tree {T : Tanglegram} (e : PairEdge T)
    {t : PlaneTree} (h : t.leafLabels = T.labels) :
    ∃ c ∈ t.forkCuts, CutSeparates c (pairLabels e).1 (pairLabels e).2 := by
  exact exists_forkCut_separating
    (h.symm ▸ edge_subset e (pairLabels_mem e).1)
    (h.symm ▸ edge_subset e (pairLabels_mem e).2) (pairLabels_spec e).1

noncomputable def leftCut {T : Tanglegram} (e : PairEdge T) : LeftNode T :=
  ⟨(pair_in_tree e rfl).choose, (pair_in_tree e rfl).choose_spec.1⟩

noncomputable def rightCut {T : Tanglegram} (e : PairEdge T) : RightNode T :=
  ⟨(pair_in_tree e (right_labels_eq T)).choose,
    (pair_in_tree e (right_labels_eq T)).choose_spec.1⟩

theorem leftCut_separates {T : Tanglegram} (e : PairEdge T) :
    CutSeparates (leftCut e).val (pairLabels e).1 (pairLabels e).2 :=
  (pair_in_tree e rfl).choose_spec.2

theorem rightCut_separates {T : Tanglegram} (e : PairEdge T) :
    CutSeparates (rightCut e).val (pairLabels e).1 (pairLabels e).2 :=
  (pair_in_tree e (right_labels_eq T)).choose_spec.2

theorem leftCut_eq_of_separates {T : Tanglegram} {e : PairEdge T}
    {c : LeftNode T} {a b : Nat} (hne : a ≠ b) (hpair : e.val = {a, b})
    (h : CutSeparates c.val a b) : leftCut e = c := by
  apply Subtype.ext
  exact forkCut_separating_unique T.leftNodup (leftCut e).property c.property
    (leftCut_separates e)
    ((cutSeparates_pair_iff (pairLabels_spec e).1 hne
      ((pairLabels_spec e).2.symm.trans hpair)).2 h)

theorem rightCut_eq_of_separates {T : Tanglegram} {e : PairEdge T}
    {c : RightNode T} {a b : Nat} (hne : a ≠ b) (hpair : e.val = {a, b})
    (h : CutSeparates c.val a b) : rightCut e = c := by
  apply Subtype.ext
  exact forkCut_separating_unique T.rightNodup (rightCut e).property c.property
    (rightCut_separates e)
    ((cutSeparates_pair_iff (pairLabels_spec e).1 hne
      ((pairLabels_spec e).2.symm.trans hpair)).2 h)

theorem edge_support_iff {T : Tanglegram} {S : List Nat} (e : PairEdge T) :
    ((pairLabels e).1 ∈ S ∧ (pairLabels e).2 ∈ S) ↔ e.val ⊆ S.toFinset := by
  rw [(pairLabels_spec e).2]
  simp [Finset.insert_subset_iff]

theorem exists_edge_with_cuts {T : Tanglegram} {l : LeftNode T} {r : RightNode T}
    {a b : Nat} (hl : CutSeparates l.val a b) (hr : CutSeparates r.val a b) :
    ∃ e : PairEdge T, e.val = {a,b} ∧ leftCut e = l ∧ rightCut e = r := by
  have hne : a ≠ b := fun heq =>
    not_separates_of_same_child (forkCut_children_disjoint T.leftNodup l.property)
      ((Finset.mem_union.mp hl.mem.1).imp
        (fun h => ⟨h, heq ▸ h⟩) (fun h => ⟨h, heq ▸ h⟩)) hl
  have ha : a ∈ T.labels := forkCut_subset l.property hl.mem.1
  have hb : b ∈ T.labels := forkCut_subset l.property hl.mem.2
  exact ⟨edgeOfPair ha hb hne, rfl, leftCut_eq_of_separates hne rfl hl,
    rightCut_eq_of_separates hne rfl hr⟩

private theorem cut_size {t : PlaneTree} (hd : t.leafOrder.Nodup)
    {c : ForkCut} (hc : c ∈ t.forkCuts) : 2 ≤ (cutClade c).card := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := forkCut_children_nonempty hc
  have hab : a ≠ b := fun h =>
    Finset.disjoint_left.mp (forkCut_children_disjoint hd hc) ha (h ▸ hb)
  have hsub : ({a,b} : Finset Nat) ⊆ cutClade c := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (Finset.mem_union_left c.2 ha) (Finset.mem_union_right c.1 hb)
  rw [← Finset.card_eq_two.mpr ⟨a, b, hab, rfl⟩]
  exact Finset.card_le_card hsub

private theorem span_right_exists {T : Tanglegram} (l : LeftNode T) :
    ∃ c ∈ T.right.forkCuts, CutSpans c (cutClade l.val) :=
  exists_spanning_forkCut ((right_labels_eq T).symm ▸ forkCut_subset l.property)
    (cut_size T.leftNodup l.property)

private theorem span_left_exists {T : Tanglegram} (r : RightNode T) :
    ∃ c ∈ T.left.forkCuts, CutSpans c (cutClade r.val) :=
  exists_spanning_forkCut (t := T.left) (by
    change cutClade r.val ⊆ T.labels
    rw [← right_labels_eq T]
    exact forkCut_subset r.property) (cut_size T.rightNodup r.property)

noncomputable def spanRight {T : Tanglegram} (l : LeftNode T) : RightNode T :=
  ⟨(span_right_exists l).choose, (span_right_exists l).choose_spec.1⟩

noncomputable def spanLeft {T : Tanglegram} (r : RightNode T) : LeftNode T :=
  ⟨(span_left_exists r).choose, (span_left_exists r).choose_spec.1⟩

theorem spansRight {T : Tanglegram} (l : LeftNode T) :
    CutSpans (spanRight l).val (cutClade l.val) :=
  (span_right_exists l).choose_spec.2

theorem spansLeft {T : Tanglegram} (r : RightNode T) :
    CutSpans (spanLeft r).val (cutClade r.val) :=
  (span_left_exists r).choose_spec.2

private theorem spanRight_edge_exists {T : Tanglegram} (l : LeftNode T) :
    ∃ e : PairEdge T, leftCut e = l ∧ rightCut e = spanRight l := by
  obtain ⟨hn₁, hn₂⟩ := forkCut_children_nonempty l.property
  obtain ⟨a, b, hl, hr⟩ := (spansRight l).exists_common_pair hn₁ hn₂
  obtain ⟨e, _, he⟩ := exists_edge_with_cuts hl hr
  exact ⟨e, he⟩

private theorem spanLeft_edge_exists {T : Tanglegram} (r : RightNode T) :
    ∃ e : PairEdge T, leftCut e = spanLeft r ∧ rightCut e = r := by
  obtain ⟨hn₁, hn₂⟩ := forkCut_children_nonempty r.property
  obtain ⟨a, b, hr, hl⟩ := (spansLeft r).exists_common_pair hn₁ hn₂
  obtain ⟨e, _, he⟩ := exists_edge_with_cuts hl hr
  exact ⟨e, he⟩

noncomputable def spanRight_edge {T : Tanglegram} (l : LeftNode T) : PairEdge T :=
  (spanRight_edge_exists l).choose

noncomputable def spanLeft_edge {T : Tanglegram} (r : RightNode T) : PairEdge T :=
  (spanLeft_edge_exists r).choose

theorem spanRight_edge_ends {T : Tanglegram} (l : LeftNode T) :
    leftCut (spanRight_edge l) = l ∧ rightCut (spanRight_edge l) = spanRight l :=
  (spanRight_edge_exists l).choose_spec

theorem spanLeft_edge_ends {T : Tanglegram} (r : RightNode T) :
    leftCut (spanLeft_edge r) = spanLeft r ∧ rightCut (spanLeft_edge r) = r :=
  (spanLeft_edge_exists r).choose_spec

theorem spanRight_eq {T : Tanglegram} {e : PairEdge T} (h :
    cutClade (leftCut e).val ⊆ cutClade (rightCut e).val) :
    spanRight (leftCut e) = rightCut e := by
  apply Subtype.ext
  exact forkCut_spanning_unique T.rightNodup (spanRight (leftCut e)).property
    (rightCut e).property (spansRight (leftCut e))
    ((rightCut_separates e).spans h (leftCut_separates e).mem.1 (leftCut_separates e).mem.2)

theorem spanLeft_eq {T : Tanglegram} {e : PairEdge T} (h :
    cutClade (rightCut e).val ⊆ cutClade (leftCut e).val) :
    spanLeft (rightCut e) = leftCut e := by
  apply Subtype.ext
  exact forkCut_spanning_unique T.leftNodup (spanLeft (rightCut e)).property
    (leftCut e).property (spansLeft (rightCut e))
    ((leftCut_separates e).spans h (rightCut_separates e).mem.1 (rightCut_separates e).mem.2)

end Critical
