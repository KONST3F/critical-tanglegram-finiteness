import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Tanglegrams.Model

namespace Tanglegrams

/-- A pair of binary clade systems. The two sides of a cut are its children;
vertices from both trees share the type `Node` and are distinguished by `side`. -/
structure BinaryClades (Label Node : Type*) [DecidableEq Label] where
  labels : Finset Label
  side : Node → Bool
  left : Node → Finset Label
  right : Node → Finset Label
  left_nonempty : ∀ u, (left u).Nonempty
  right_nonempty : ∀ u, (right u).Nonempty
  children_disjoint : ∀ u, Disjoint (left u) (right u)
  clade_subset : ∀ u, left u ∪ right u ⊆ labels
  laminar : ∀ u v, side u = side v →
    (∃ x, x ∈ left u ∪ right u ∧ x ∈ left v ∪ right v) →
    left u ∪ right u ⊆ left v ∪ right v ∨ left v ∪ right v ⊆ left u ∪ right u
  pair_covered : ∀ (s : Bool) a b, a ∈ labels → b ∈ labels → a ≠ b →
    ∃ u, side u = s ∧
      ((a ∈ left u ∧ b ∈ right u) ∨ (a ∈ right u ∧ b ∈ left u))

namespace BinaryClades

variable {Label Node : Type*} [DecidableEq Label]

def clade (B : BinaryClades Label Node) (u : Node) : Finset Label :=
  B.left u ∪ B.right u

def Separates (B : BinaryClades Label Node) (u : Node) (a b : Label) : Prop :=
  (a ∈ B.left u ∧ b ∈ B.right u) ∨ (a ∈ B.right u ∧ b ∈ B.left u)

theorem Separates.mem_clades {B : BinaryClades Label Node} {u : Node} {a b : Label}
    (h : B.Separates u a b) : a ∈ B.clade u ∧ b ∈ B.clade u := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb⟩
  · exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_left _ hb⟩

theorem Separates.ne {B : BinaryClades Label Node} {u : Node} {a b : Label}
    (h : B.Separates u a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
    exact Finset.disjoint_left.mp (B.children_disjoint u) ha hb

theorem Separates.symm {B : BinaryClades Label Node} {u : Node} {a b : Label}
    (h : B.Separates u a b) : B.Separates u b a := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩
  · exact Or.inl ⟨hb, ha⟩

/-- The simple graph underlying the LCA multigraph, forgetting labels of edges. -/
def graph (B : BinaryClades Label Node) : SimpleGraph Node where
  Adj u v := B.side u ≠ B.side v ∧ ∃ a b, B.Separates u a b ∧ B.Separates v a b
  symm.symm := by
    rintro u v ⟨hs, a, b, hu, hv⟩
    exact ⟨Ne.symm hs, a, b, hv, hu⟩
  loopless.irrefl := by
    rintro u ⟨h, _⟩
    exact h rfl

private theorem pick_opposite (B : BinaryClades Label Node) {u : Node} {a b z : Label}
    (hab : B.Separates u a b) (hz : z ∈ B.clade u) :
    ∃ x, (x = a ∨ x = b) ∧ B.Separates u x z := by
  rcases Finset.mem_union.mp hz with hz | hz <;> rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨b, Or.inr rfl, Or.inr ⟨hb, hz⟩⟩
  · exact ⟨a, Or.inl rfl, Or.inr ⟨ha, hz⟩⟩
  · exact ⟨a, Or.inl rfl, Or.inl ⟨ha, hz⟩⟩
  · exact ⟨b, Or.inr rfl, Or.inl ⟨hb, hz⟩⟩

theorem exists_neighbor (B : BinaryClades Label Node) (u : Node) :
    ∃ v, B.graph.Adj u v := by
  obtain ⟨a, ha⟩ := B.left_nonempty u
  obtain ⟨b, hb⟩ := B.right_nonempty u
  have hsep : B.Separates u a b := Or.inl ⟨ha, hb⟩
  obtain ⟨v, hside, hv⟩ := B.pair_covered (!B.side u) a b
    (B.clade_subset u hsep.mem_clades.1) (B.clade_subset u hsep.mem_clades.2) hsep.ne
  exact ⟨v, by
    refine ⟨?_, a, b, hsep, hv⟩
    rw [hside]
    cases B.side u <;> decide⟩

private theorem subset_of_maximal_same_side (B : BinaryClades Label Node)
    {u v : Node} (hside : B.side v = B.side u)
    (hcommon : ∃ x, x ∈ B.clade v ∧ x ∈ B.clade u)
    (hcard : (B.clade v).card ≤ (B.clade u).card) : B.clade v ⊆ B.clade u := by
  rcases B.laminar v u hside hcommon with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub hcard).symm.subset

private theorem subset_of_adj_to_component_max (B : BinaryClades Label Node)
    {u v w : Node} (hmax : ∀ x, B.graph.Reachable u x → B.side x = B.side u →
      (B.clade x).card ≤ (B.clade u).card)
    (huv : B.graph.Reachable u v) (hv : B.clade v ⊆ B.clade u)
    (hvw : B.graph.Adj v w) : B.clade w ⊆ B.clade u := by
  classical
  rcases hvw with ⟨hside, a, b, habV, habW⟩
  have ha := hv habV.mem_clades.1
  have hb := hv habV.mem_clades.2
  have huw : B.graph.Reachable u w :=
    huv.trans (show B.graph.Adj v w from ⟨hside, a, b, habV, habW⟩).reachable
  by_cases hsame : B.side w = B.side u
  · exact B.subset_of_maximal_same_side hsame ⟨a, habW.mem_clades.1, ha⟩
      (hmax w huw hsame)
  · intro z hz
    by_contra hn
    obtain ⟨x, hx, hxz⟩ := B.pick_opposite habW hz
    have hxu : x ∈ B.clade u := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    obtain ⟨t, hsideT, ht⟩ := B.pair_covered (B.side u) x z
      (B.clade_subset w hxz.mem_clades.1) (B.clade_subset w hxz.mem_clades.2) hxz.ne
    have htSep : B.Separates t x z := ht
    have hwt : B.graph.Adj w t := ⟨fun h => hsame (h.trans hsideT), x, z, hxz, htSep⟩
    have htu := B.subset_of_maximal_same_side hsideT ⟨x, htSep.mem_clades.1, hxu⟩
      (hmax t (huw.trans hwt.reachable) hsideT)
    exact hn (htu htSep.mem_clades.2)

/-- A component maximum on either side contains the clades of all its vertices. -/
theorem exists_component_max [Fintype Node] (B : BinaryClades Label Node) (s : Node) :
    ∃ u, B.graph.Reachable s u ∧ B.side u = B.side s ∧
      ∀ v, B.graph.Reachable s v → B.clade v ⊆ B.clade u := by
  classical
  let candidates := Finset.univ.filter (fun u => B.graph.Reachable s u ∧ B.side u = B.side s)
  have hmem : s ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl, rfl⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image candidates (fun n => (B.clade n).card)
    ⟨s, hmem⟩
  have ⟨hsu, hside⟩ := (Finset.mem_filter.mp hu).2
  have hcard (x : Node) (hx : B.graph.Reachable u x) (hsideX : B.side x = B.side u) :
      (B.clade x).card ≤ (B.clade u).card :=
    hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsu.trans hx, hsideX.trans hside⟩)
  refine ⟨u, hsu, hside, ?_⟩
  intro v hv
  have hrel := (B.graph.reachable_iff_reflTransGen u v).mp (hsu.symm.trans hv)
  clear hv
  induction hrel with
  | refl => exact fun _ h => h
  | @tail w z hw hz ih =>
      exact B.subset_of_adj_to_component_max hcard
        ((B.graph.reachable_iff_reflTransGen u w).mpr hw) ih hz

/-- Every connected component of the LCA graph determines a common clade. -/
theorem exists_common_component_clade [Fintype Node] (B : BinaryClades Label Node)
    (s : Node) :
    ∃ u v, B.graph.Reachable s u ∧ B.graph.Reachable s v ∧
      B.side u ≠ B.side v ∧ B.clade u = B.clade v ∧
      ∀ w, B.graph.Reachable s w → B.clade w ⊆ B.clade u := by
  obtain ⟨u, hsu, hsideU, hu⟩ := B.exists_component_max s
  obtain ⟨r, hur⟩ := B.exists_neighbor u
  obtain ⟨v, hrv, hsideV, hv⟩ := B.exists_component_max r
  have hsr := hsu.trans hur.reachable
  have hsv := hsr.trans hrv
  have huv := Finset.Subset.antisymm (hv u hur.reachable.symm) (hu v hsv)
  exact ⟨u, v, hsu, hsv, fun h => hur.1 (h.trans hsideV), huv, hu⟩

/-- If the only common non-singleton clade is the whole label set, all
LCA vertices lie in one connected component. -/
theorem preconnected_of_no_proper_common_clades [Fintype Node] (B : BinaryClades Label Node)
    (hNo : ∀ u v, B.side u ≠ B.side v → B.clade u = B.clade v → B.clade u = B.labels) :
    B.graph.Preconnected := by
  classical
  intro s t
  obtain ⟨u, v, hsu, hsv, huvSide, huv, _⟩ := B.exists_common_component_clade s
  obtain ⟨x, y, htx, hty, hxySide, hxy, _⟩ := B.exists_common_component_clade t
  have hu := hNo u v huvSide huv
  have hx := hNo x y hxySide hxy
  have hy : B.clade y = B.labels := hxy.symm.trans hx
  have hAdjOfFull (w : Node) (hw : B.clade w = B.labels) (hside : B.side u ≠ B.side w) :
      B.graph.Adj u w := by
    obtain ⟨a, ha⟩ := B.left_nonempty u
    obtain ⟨b, hb⟩ := B.right_nonempty u
    have hab : B.Separates u a b := Or.inl ⟨ha, hb⟩
    have haW : a ∈ B.clade w := by rw [hw, ← hu]; exact hab.mem_clades.1
    have hbW : b ∈ B.clade w := by rw [hw, ← hu]; exact hab.mem_clades.2
    by_cases hsep : B.Separates w a b
    · exact ⟨hside, a, b, hab, hsep⟩
    rcases Finset.mem_union.mp haW with haW | haW
    · obtain ⟨z, hz⟩ := B.right_nonempty w
      have hbW : b ∈ B.left w := by
        rcases Finset.mem_union.mp hbW with hbW | hbW
        · exact hbW
        · exact (hsep (Or.inl ⟨haW, hbW⟩)).elim
      have hzU : z ∈ B.clade u := by
        rw [hu, ← hw]
        exact Finset.mem_union_right (B.left w) hz
      obtain ⟨c, hc, hcz⟩ := B.pick_opposite hab hzU
      have hcW : c ∈ B.left w := hc.elim (fun h => h ▸ haW) (fun h => h ▸ hbW)
      exact ⟨hside, c, z, hcz, Or.inl ⟨hcW, hz⟩⟩
    · obtain ⟨z, hz⟩ := B.left_nonempty w
      have hbW : b ∈ B.right w := by
        rcases Finset.mem_union.mp hbW with hbW | hbW
        · exact (hsep (Or.inr ⟨haW, hbW⟩)).elim
        · exact hbW
      have hzU : z ∈ B.clade u := by
        rw [hu, ← hw]
        exact Finset.mem_union_left (B.right w) hz
      obtain ⟨c, hc, hcz⟩ := B.pick_opposite hab hzU
      have hcW : c ∈ B.right w := hc.elim (fun h => h ▸ haW) (fun h => h ▸ hbW)
      exact ⟨hside, c, z, hcz, Or.inr ⟨hcW, hz⟩⟩
  by_cases hux : B.side u = B.side x
  · exact hsu.trans ((hAdjOfFull y hy (fun h => hxySide (hux.symm.trans h))).reachable.trans hty.symm)
  · exact hsu.trans ((hAdjOfFull x hx hux).reachable.trans htx.symm)

end BinaryClades

namespace PlaneTree

abbrev ForkCut := Finset Nat × Finset Nat

def leafLabels (t : PlaneTree) : Finset Nat :=
  t.leafOrder.toFinset

@[simp] theorem leafLabels_fork (l r : PlaneTree) :
    (PlaneTree.fork l r).leafLabels = l.leafLabels ∪ r.leafLabels := by
  simp [leafLabels, leafOrder]

theorem leafLabels_nonempty (t : PlaneTree) : t.leafLabels.Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp [leafLabels, leafOrder]⟩
  | fork l r hl _ =>
      obtain ⟨x, hx⟩ := hl
      rw [leafLabels_fork]
      exact ⟨x, Finset.mem_union_left _ hx⟩

/-- Every internal node contributes the label sets of its two children. -/
def forkCuts : PlaneTree → Finset ForkCut
  | .leaf _ => ∅
  | .fork l r => insert (l.leafLabels, r.leafLabels) (l.forkCuts ∪ r.forkCuts)

theorem mem_forkCuts_fork {l r : PlaneTree} {cut : ForkCut} :
    cut ∈ (PlaneTree.fork l r).forkCuts ↔
      cut = (l.leafLabels, r.leafLabels) ∨ cut ∈ l.forkCuts ∨ cut ∈ r.forkCuts := by
  simp [forkCuts]

theorem forkCut_subset {t : PlaneTree} {cut : ForkCut} (h : cut ∈ t.forkCuts) :
    cut.1 ∪ cut.2 ⊆ t.leafLabels := by
  induction t with
  | leaf a => simp [forkCuts] at h
  | fork l r hl hr =>
      rw [leafLabels_fork]
      rcases mem_forkCuts_fork.mp h with rfl | hl' | hr'
      · exact fun _ hx => hx
      · intro x hx
        exact Finset.mem_union_left _ (hl hl' hx)
      · intro x hx
        exact Finset.mem_union_right _ (hr hr' hx)

theorem forkCut_children_nonempty {t : PlaneTree} {cut : ForkCut} (h : cut ∈ t.forkCuts) :
    cut.1.Nonempty ∧ cut.2.Nonempty := by
  induction t with
  | leaf a => simp [forkCuts] at h
  | fork l r hl hr =>
      rcases mem_forkCuts_fork.mp h with rfl | hl' | hr'
      · exact ⟨l.leafLabels_nonempty, r.leafLabels_nonempty⟩
      · exact hl hl'
      · exact hr hr'

private theorem children_disjoint {l r : PlaneTree}
    (h : (PlaneTree.fork l r).leafOrder.Nodup) : Disjoint l.leafLabels r.leafLabels := by
  have hne := (List.nodup_append.mp h).2.2
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl

theorem forkCut_children_disjoint {t : PlaneTree} {cut : ForkCut}
    (hd : t.leafOrder.Nodup) (h : cut ∈ t.forkCuts) : Disjoint cut.1 cut.2 := by
  induction t with
  | leaf a => simp [forkCuts] at h
  | fork l r hl hr =>
      rcases mem_forkCuts_fork.mp h with rfl | hl' | hr'
      · exact children_disjoint hd
      · exact hl (List.nodup_append.mp hd).1 hl'
      · exact hr (List.nodup_append.mp hd).2.1 hr'

theorem forkCuts_laminar {t : PlaneTree} (hd : t.leafOrder.Nodup)
    {x y : ForkCut} (hx : x ∈ t.forkCuts) (hy : y ∈ t.forkCuts)
    (hcommon : ∃ a, a ∈ x.1 ∪ x.2 ∧ a ∈ y.1 ∪ y.2) :
    x.1 ∪ x.2 ⊆ y.1 ∪ y.2 ∨ y.1 ∪ y.2 ⊆ x.1 ∪ x.2 := by
  induction t with
  | leaf a => simp [forkCuts] at hx
  | fork l r hl hr =>
      rcases mem_forkCuts_fork.mp hx with rfl | hxl | hxr
      · exact Or.inr (by simpa using forkCut_subset hy)
      · rcases mem_forkCuts_fork.mp hy with rfl | hyl | hyr
        · exact Or.inl (by simpa using forkCut_subset hx)
        · exact hl (List.nodup_append.mp hd).1 hxl hyl
        · obtain ⟨a, ha, hb⟩ := hcommon
          exact (Finset.disjoint_left.mp (children_disjoint hd)
            (forkCut_subset hxl ha) (forkCut_subset hyr hb)).elim
      · rcases mem_forkCuts_fork.mp hy with rfl | hyl | hyr
        · exact Or.inl (by simpa using forkCut_subset hx)
        · obtain ⟨a, ha, hb⟩ := hcommon
          exact (Finset.disjoint_left.mp (children_disjoint hd)
            (forkCut_subset hyl hb) (forkCut_subset hxr ha)).elim
        · exact hr (List.nodup_append.mp hd).2.1 hxr hyr

theorem exists_forkCut_separating {t : PlaneTree} {a b : Nat}
    (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) (hne : a ≠ b) :
    ∃ cut ∈ t.forkCuts,
      (a ∈ cut.1 ∧ b ∈ cut.2) ∨ (a ∈ cut.2 ∧ b ∈ cut.1) := by
  induction t with
  | leaf c =>
      have hca : a = c := by simpa [leafLabels, leafOrder] using ha
      have hcb : b = c := by simpa [leafLabels, leafOrder] using hb
      exact (hne (hca.trans hcb.symm)).elim
  | fork l r hl hr =>
      rw [leafLabels_fork, Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · obtain ⟨cut, hc, hsep⟩ := hl ha hb
        exact ⟨cut, mem_forkCuts_fork.mpr (Or.inr (Or.inl hc)), hsep⟩
      · exact ⟨(l.leafLabels, r.leafLabels), mem_forkCuts_fork.mpr (Or.inl rfl),
          Or.inl ⟨ha, hb⟩⟩
      · exact ⟨(l.leafLabels, r.leafLabels), mem_forkCuts_fork.mpr (Or.inl rfl),
          Or.inr ⟨ha, hb⟩⟩
      · obtain ⟨cut, hc, hsep⟩ := hr ha hb
        exact ⟨cut, mem_forkCuts_fork.mpr (Or.inr (Or.inr hc)), hsep⟩

end PlaneTree

namespace Tanglegram

/-- A comparison vertex is an internal cut of one of the two trees. -/
abbrev ComparisonVertex (T : Tanglegram) :=
  ↥T.left.forkCuts ⊕ ↥T.right.forkCuts

def comparisonClades (T : Tanglegram) : BinaryClades Nat T.ComparisonVertex where
  labels := T.labels
  side := Sum.elim (fun _ => false) (fun _ => true)
  left := Sum.elim (fun c => c.val.1) (fun c => c.val.1)
  right := Sum.elim (fun c => c.val.2) (fun c => c.val.2)
  left_nonempty := by
    rintro (c | c) <;> exact (PlaneTree.forkCut_children_nonempty c.property).1
  right_nonempty := by
    rintro (c | c) <;> exact (PlaneTree.forkCut_children_nonempty c.property).2
  children_disjoint := by
    rintro (c | c)
    · exact PlaneTree.forkCut_children_disjoint T.leftNodup c.property
    · exact PlaneTree.forkCut_children_disjoint T.rightNodup c.property
  clade_subset := by
    rintro (c | c)
    · exact PlaneTree.forkCut_subset c.property
    · change c.val.1 ∪ c.val.2 ⊆ T.left.leafOrder.toFinset
      rw [T.sameLabels]
      exact PlaneTree.forkCut_subset c.property
  laminar := by
    rintro (c | c) (d | d) hs hcommon
    · exact PlaneTree.forkCuts_laminar T.leftNodup c.property d.property hcommon
    · cases hs
    · cases hs
    · exact PlaneTree.forkCuts_laminar T.rightNodup c.property d.property hcommon
  pair_covered := by
    intro s a b ha hb hne
    cases s with
    | false =>
        obtain ⟨c, hc, hsep⟩ := PlaneTree.exists_forkCut_separating ha hb hne
        exact ⟨Sum.inl ⟨c, hc⟩, rfl, hsep⟩
    | true =>
        have ha' : a ∈ T.right.leafLabels := by
          change a ∈ T.right.leafOrder.toFinset
          rw [← T.sameLabels]
          exact ha
        have hb' : b ∈ T.right.leafLabels := by
          change b ∈ T.right.leafOrder.toFinset
          rw [← T.sameLabels]
          exact hb
        obtain ⟨c, hc, hsep⟩ := PlaneTree.exists_forkCut_separating ha' hb' hne
        exact ⟨Sum.inr ⟨c, hc⟩, rfl, hsep⟩

/-- The LCA graph of a tanglegram without a proper common internal clade
has one connected component whenever it has any vertices. -/
theorem comparison_preconnected_of_no_proper_common_clades (T : Tanglegram)
    (hno : ∀ l ∈ T.left.forkCuts, ∀ r ∈ T.right.forkCuts,
      l.1 ∪ l.2 = r.1 ∪ r.2 → l.1 ∪ l.2 = T.labels) :
    T.comparisonClades.graph.Preconnected := by
  apply BinaryClades.preconnected_of_no_proper_common_clades
  rintro (l | r) (l' | r') hs hcl
  · exact (hs rfl).elim
  · exact hno l.val l.property r'.val r'.property hcl
  · exact hcl.trans (hno l'.val l'.property r.val r.property hcl.symm)
  · exact (hs rfl).elim

end Tanglegram

end Tanglegrams
