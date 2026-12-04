import Tanglegrams.CommonClusters

namespace Tanglegrams.PlaneTree

abbrev cutClade (c : ForkCut) : Finset Nat := c.1 ∪ c.2

def CutSeparates (c : ForkCut) (a b : Nat) : Prop :=
  (a ∈ c.1 ∧ b ∈ c.2) ∨ (a ∈ c.2 ∧ b ∈ c.1)

theorem CutSeparates.symm {c : ForkCut} {a b : Nat} :
    CutSeparates c a b → CutSeparates c b a := by
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · exact Or.inr ⟨hb, ha⟩
  · exact Or.inl ⟨hb, ha⟩

theorem CutSeparates.mem {c : ForkCut} {a b : Nat} (h : CutSeparates c a b) :
    a ∈ cutClade c ∧ b ∈ cutClade c := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb⟩
  · exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_left _ hb⟩

theorem not_separates_of_same_child {c : ForkCut} (h : Disjoint c.1 c.2) {a b : Nat}
    (hchild : (a ∈ c.1 ∧ b ∈ c.1) ∨ (a ∈ c.2 ∧ b ∈ c.2)) :
    ¬ CutSeparates c a b := by
  have hd := Finset.disjoint_left.mp h
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rcases hchild with ⟨hca, hcb⟩ | ⟨hca, hcb⟩
  · exact hd hcb hb
  · exact hd ha hca
  · exact hd hca ha
  · exact hd hb hcb

theorem CutSeparates.pick_opposite {c : ForkCut} {a b z : Nat}
    (hab : CutSeparates c a b) (hz : z ∈ cutClade c) :
    ∃ x, (x = a ∨ x = b) ∧ CutSeparates c x z := by
  rcases Finset.mem_union.mp hz with hz | hz <;> rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨b, Or.inr rfl, Or.inr ⟨hb, hz⟩⟩
  · exact ⟨a, Or.inl rfl, Or.inr ⟨ha, hz⟩⟩
  · exact ⟨a, Or.inl rfl, Or.inl ⟨ha, hz⟩⟩
  · exact ⟨b, Or.inr rfl, Or.inl ⟨hb, hz⟩⟩

theorem cutClade_strict_of_child {c d : ForkCut} (h : Disjoint d.1 d.2)
    (h₁ : d.1.Nonempty) (h₂ : d.2.Nonempty)
    (hs : cutClade c ⊆ d.1 ∨ cutClade c ⊆ d.2) :
    cutClade c ⊂ cutClade d := by
  rcases hs with hl | hr
  · refine (Finset.ssubset_iff_subset_ne).2 ⟨hl.trans Finset.subset_union_left, ?_⟩
    rintro heq
    obtain ⟨a, ha⟩ := h₂
    exact Finset.disjoint_left.mp h (hl (heq ▸ Finset.mem_union_right d.1 ha)) ha
  · refine (Finset.ssubset_iff_subset_ne).2 ⟨hr.trans Finset.subset_union_right, ?_⟩
    rintro heq
    obtain ⟨a, ha⟩ := h₁
    exact Finset.disjoint_left.mp h ha (hr (heq ▸ Finset.mem_union_left d.2 ha))

/-- Two internal nodes sharing a label either coincide or one is in one child
of the other. The conclusion records the child, in addition to laminarity. -/
theorem forkCuts_child_laminar {t : PlaneTree} (hd : t.leafOrder.Nodup)
    {c d : ForkCut} (hc : c ∈ t.forkCuts) (hh : d ∈ t.forkCuts)
    (hcommon : ∃ a, a ∈ cutClade c ∧ a ∈ cutClade d) :
    c = d ∨ (cutClade c ⊆ d.1 ∨ cutClade c ⊆ d.2) ∨
      (cutClade d ⊆ c.1 ∨ cutClade d ⊆ c.2) := by
  induction t with
  | leaf a => simp [forkCuts] at hc
  | fork l r hl hr =>
      obtain ⟨hL, hR, hLR⟩ := List.nodup_append.mp hd
      have noOverlap : ∀ a ∈ l.leafLabels, a ∉ r.leafLabels :=
        fun a ha hb => hLR a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
      rcases mem_forkCuts_fork.mp hc with rfl | hcl | hcr <;>
        rcases mem_forkCuts_fork.mp hh with rfl | hdl | hdr
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (forkCut_subset hdl)))
      · exact Or.inr (Or.inr (Or.inr (forkCut_subset hdr)))
      · exact Or.inr (Or.inl (Or.inl (forkCut_subset hcl)))
      · exact hl hL hcl hdl
      · obtain ⟨a, ha, hb⟩ := hcommon
        exact (noOverlap a (forkCut_subset hcl ha) (forkCut_subset hdr hb)).elim
      · exact Or.inr (Or.inl (Or.inr (forkCut_subset hcr)))
      · obtain ⟨a, ha, hb⟩ := hcommon
        exact (noOverlap a (forkCut_subset hdl hb) (forkCut_subset hcr ha)).elim
      · exact hr hR hcr hdr

theorem forkCut_separating_unique {t : PlaneTree} (hd : t.leafOrder.Nodup)
    {c d : ForkCut} (hc : c ∈ t.forkCuts) (hh : d ∈ t.forkCuts)
    {a b : Nat} (hs : CutSeparates c a b) (ht : CutSeparates d a b) : c = d := by
  rcases forkCuts_child_laminar hd hc hh ⟨a, hs.mem.1, ht.mem.1⟩ with rfl | h | h
  · rfl
  · exact (not_separates_of_same_child (forkCut_children_disjoint hd hh)
      (h.elim (fun h => Or.inl ⟨h hs.mem.1, h hs.mem.2⟩)
        (fun h => Or.inr ⟨h hs.mem.1, h hs.mem.2⟩)) ht).elim
  · exact (not_separates_of_same_child (forkCut_children_disjoint hd hc)
      (h.elim (fun h => Or.inl ⟨h ht.mem.1, h ht.mem.2⟩)
        (fun h => Or.inr ⟨h ht.mem.1, h ht.mem.2⟩)) hs).elim

def CutSpans (c : ForkCut) (S : Finset Nat) : Prop :=
  S ⊆ cutClade c ∧ (S ∩ c.1).Nonempty ∧ (S ∩ c.2).Nonempty

theorem exists_spanning_forkCut {t : PlaneTree} {S : Finset Nat}
    (hS : S ⊆ t.leafLabels) (hcard : 2 ≤ S.card) :
    ∃ c ∈ t.forkCuts, CutSpans c S := by
  induction t with
  | leaf a =>
      have h := Finset.card_le_card hS
      simp [leafLabels, leafOrder] at h
      omega
  | fork l r hl hr =>
      rw [leafLabels_fork] at hS
      by_cases hL : S ⊆ l.leafLabels
      · obtain ⟨c, hc, h⟩ := hl hL
        exact ⟨c, mem_forkCuts_fork.mpr (Or.inr (Or.inl hc)), h⟩
      by_cases hR : S ⊆ r.leafLabels
      · obtain ⟨c, hc, h⟩ := hr hR
        exact ⟨c, mem_forkCuts_fork.mpr (Or.inr (Or.inr hc)), h⟩
      obtain ⟨a, ha, hal⟩ := Finset.not_subset.mp hL
      obtain ⟨b, hb, hbr⟩ := Finset.not_subset.mp hR
      exact ⟨(l.leafLabels, r.leafLabels), mem_forkCuts_fork.mpr (Or.inl rfl),
        hS, ⟨b, Finset.mem_inter.mpr ⟨hb, (Finset.mem_union.mp (hS hb)).resolve_right hbr⟩⟩,
        ⟨a, Finset.mem_inter.mpr ⟨ha, (Finset.mem_union.mp (hS ha)).resolve_left hal⟩⟩⟩

theorem CutSpans.not_subset_child {t : PlaneTree} (hd : t.leafOrder.Nodup)
    {c : ForkCut} (hc : c ∈ t.forkCuts) {S : Finset Nat} (h : CutSpans c S) :
    ¬ (S ⊆ c.1 ∨ S ⊆ c.2) := by
  have hdis := Finset.disjoint_left.mp (forkCut_children_disjoint hd hc)
  rintro (h₁ | h₂)
  · obtain ⟨a, ha⟩ := h.2.2
    exact hdis (h₁ (Finset.mem_inter.mp ha).1) (Finset.mem_inter.mp ha).2
  · obtain ⟨a, ha⟩ := h.2.1
    exact hdis (Finset.mem_inter.mp ha).2 (h₂ (Finset.mem_inter.mp ha).1)

theorem forkCut_spanning_unique {t : PlaneTree} (hd : t.leafOrder.Nodup)
    {c d : ForkCut} (hc : c ∈ t.forkCuts) (hh : d ∈ t.forkCuts)
    {S : Finset Nat} (hs : CutSpans c S) (ht : CutSpans d S) : c = d := by
  obtain ⟨a, ha⟩ := hs.2.1
  have haS := (Finset.mem_inter.mp ha).1
  rcases forkCuts_child_laminar hd hc hh ⟨a, hs.1 haS, ht.1 haS⟩ with rfl | h | h
  · rfl
  · exact (ht.not_subset_child hd hh (h.imp (hs.1.trans ·) (hs.1.trans ·))).elim
  · exact (hs.not_subset_child hd hc (h.imp (ht.1.trans ·) (ht.1.trans ·))).elim

theorem CutSeparates.spans {c : ForkCut} {S : Finset Nat} {a b : Nat}
    (h : CutSeparates c a b) (hS : S ⊆ cutClade c) (ha : a ∈ S) (hb : b ∈ S) :
    CutSpans c S := by
  rcases h with ⟨hal, hbr⟩ | ⟨har, hbl⟩
  · exact ⟨hS, ⟨a, Finset.mem_inter.mpr ⟨ha, hal⟩⟩, ⟨b, Finset.mem_inter.mpr ⟨hb, hbr⟩⟩⟩
  · exact ⟨hS, ⟨b, Finset.mem_inter.mpr ⟨hb, hbl⟩⟩, ⟨a, Finset.mem_inter.mpr ⟨ha, har⟩⟩⟩

/-- Two nontrivial cuts on the same restricted set have a common separated pair. -/
theorem CutSpans.exists_common_pair {c d : ForkCut} (h : CutSpans d (cutClade c))
    (h₁ : c.1.Nonempty) (h₂ : c.2.Nonempty) :
    ∃ a b, CutSeparates c a b ∧ CutSeparates d a b := by
  obtain ⟨l, hl⟩ := h₁
  obtain ⟨r, hr⟩ := h₂
  obtain ⟨p, hp⟩ := h.2.1
  obtain ⟨q, hq⟩ := h.2.2
  have hp' := Finset.mem_inter.mp hp
  have hq' := Finset.mem_inter.mp hq
  obtain ⟨x, _, hxp⟩ := (show CutSeparates c l r from Or.inl ⟨hl, hr⟩).pick_opposite hp'.1
  rcases Finset.mem_union.mp (h.1 hxp.mem.1) with hx | hx
  · obtain ⟨y, hy, hyq⟩ := hxp.pick_opposite hq'.1
    have hyl : y ∈ d.1 := hy.elim (· ▸ hx) (· ▸ hp'.2)
    exact ⟨y, q, hyq, Or.inl ⟨hyl, hq'.2⟩⟩
  · exact ⟨x, p, hxp, Or.inr ⟨hx, hp'.2⟩⟩

end Tanglegrams.PlaneTree
