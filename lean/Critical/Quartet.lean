import Critical.Forbidden

/-! A one-crossing quartet on four consecutive labels. -/

namespace Critical

open Tanglegrams

/-- Two balanced trees with different root splits on the same four labels. -/
def quartet (a : Nat) : Tanglegram where
  left := .fork (.fork (.leaf a) (.leaf (a + 1))) (.fork (.leaf (a + 2)) (.leaf (a + 3)))
  right := .fork (.fork (.leaf a) (.leaf (a + 2))) (.fork (.leaf (a + 1)) (.leaf (a + 3)))
  leftNodup := by simp [PlaneTree.leafOrder, List.nodup_cons]
  rightNodup := by simp [PlaneTree.leafOrder, List.nodup_cons]
  sameLabels := by
    ext x
    simp [PlaneTree.leafOrder]
    tauto

theorem quartet_labels (a : Nat) :
    (quartet a).labels = {a, a + 1, a + 2, a + 3} := by
  ext x
  simp [Tanglegram.labels, quartet, PlaneTree.leafOrder]

theorem quartet_labels_card (a : Nat) : (quartet a).labels.card = 4 := by
  rw [quartet_labels]
  simp

private def middleLayout (a : Nat) : Tanglegram.Layout :=
  ([a, a + 1, a + 2, a + 3], [a, a + 2, a + 1, a + 3])

private def outerLayout (a : Nat) : Tanglegram.Layout :=
  ([a + 2, a + 3, a, a + 1], [a + 2, a, a + 3, a + 1])

private theorem quartet_layout_shift (a : Nat) {l : Tanglegram.Layout} (hl : l ∈ (quartet 0).layouts) :
    mapLayout (a + ·) l ∈ (quartet a).layouts := by
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hl
  apply Finset.mem_product.mpr
  change l.1.map (a + ·) ∈ (mapLabels (a + ·) (quartet 0).left).frontiers ∧
    l.2.map (a + ·) ∈ (mapLabels (a + ·) (quartet 0).right).frontiers
  rw [frontiers_mapLabels, frontiers_mapLabels]
  exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hr⟩

private theorem middleLayout_mem (a : Nat) : middleLayout a ∈ (quartet a).layouts :=
  quartet_layout_shift a (show middleLayout 0 ∈ (quartet 0).layouts by decide)

private theorem outerLayout_mem (a : Nat) : outerLayout a ∈ (quartet a).layouts :=
  quartet_layout_shift a (show outerLayout 0 ∈ (quartet 0).layouts by decide)

private theorem quartet_pair_cases {a : Nat} {p : Finset Nat}
    (h : p ∈ (quartet a).labels.powersetCard 2) :
    p = {a, a + 1} ∨ p = {a, a + 2} ∨ p = {a, a + 3} ∨
      p = {a + 1, a + 2} ∨ p = {a + 1, a + 3} ∨ p = {a + 2, a + 3} := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hx := hsub (Finset.mem_insert_self x ({y} : Finset Nat))
  have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [quartet_labels, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;> first | contradiction | simp [Finset.pair_comm]

private theorem middleLayout_crossings (a : Nat) :
    (quartet a).crossings (middleLayout a) = {{a + 1, a + 2}} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hvalid, hcross⟩ := Finset.mem_filter.mp hp
    rcases quartet_pair_cases hvalid with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Tanglegram.Crosses, middleLayout, List.idxOf_cons] at hcross ⊢
  · intro hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact Finset.mem_filter.mpr ⟨by simp [quartet_labels, Finset.insert_subset_iff],
      by simp [Tanglegram.Crosses, middleLayout, List.idxOf_cons]⟩

private theorem outerLayout_crossings (a : Nat) :
    (quartet a).crossings (outerLayout a) = {{a, a + 3}} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hvalid, hcross⟩ := Finset.mem_filter.mp hp
    rcases quartet_pair_cases hvalid with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Tanglegram.Crosses, outerLayout, List.idxOf_cons] at hcross ⊢
  · intro hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact Finset.mem_filter.mpr ⟨by simp [quartet_labels, Finset.insert_subset_iff],
      by simp [Tanglegram.Crosses, outerLayout, List.idxOf_cons]⟩

theorem quartet_crossingNumber (a : Nat) : (quartet a).crossingNumber = 1 := by
  have hiso : JointlyIsomorphic (quartet 0) ((quartet a).left, (quartet a).right) :=
    ⟨(a + ·), (fun _ _ _ _ h => Nat.add_left_cancel h), .refl _, .refl _⟩
  rw [← crossingNumber_eq_of_jointlyIsomorphic hiso]
  decide +kernel

private theorem crossingNumberOn_eq_zero_of_singleton_crossings {T : Tanglegram}
    {W : Finset Nat} {x y : Nat} {l : Tanglegram.Layout} (hl : l ∈ T.layouts)
    (h : T.crossings l = {{x, y}}) (hx : x ∉ W) : crossingNumberOn T W = 0 := by
  have hEmpty : crossingsOn T W l = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hp
    rw [h] at hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact hx (hs (Finset.mem_insert_self _ _))
  have hle := crossingNumberOn_le T W hl
  simpa [hEmpty] using hle

theorem quartet_crossingNumberOn_zero (a : Nat) (W : Finset Nat)
    (h : ¬ (quartet a).labels ⊆ W) : crossingNumberOn (quartet a) W = 0 := by
  obtain ⟨x, hx, hxW⟩ := Finset.not_subset.mp h
  rw [quartet_labels] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h0 | h1 | h2 | h3
  · rw [h0] at hxW
    exact crossingNumberOn_eq_zero_of_singleton_crossings
      (outerLayout_mem a) (outerLayout_crossings a) hxW
  · rw [h1] at hxW
    exact crossingNumberOn_eq_zero_of_singleton_crossings
      (middleLayout_mem a) (middleLayout_crossings a) hxW
  · rw [h2] at hxW
    exact crossingNumberOn_eq_zero_of_singleton_crossings (middleLayout_mem a)
      (by rw [middleLayout_crossings, Finset.pair_comm (a + 1) (a + 2)]) hxW
  · rw [h3] at hxW
    exact crossingNumberOn_eq_zero_of_singleton_crossings (outerLayout_mem a)
      (by rw [outerLayout_crossings, Finset.pair_comm a (a + 3)]) hxW

theorem quartet_oneCritical (a : Nat) : RCritical 1 (quartet a) := by
  refine ⟨Nat.one_pos, by rw [quartet_crossingNumber], fun W hW _ => ?_⟩
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hW
  have hnot : ¬ (quartet a).labels ⊆ W := fun hs => hne (Finset.Subset.antisymm hsub hs)
  rw [quartet_crossingNumberOn_zero a W hnot]
  exact Nat.one_pos

theorem oneCritical_size_bound (T : Tanglegram) (h : RCritical 1 T) : T.labels.card ≤ 4 := by
  simpa using rCritical_card_le_three_pow h

end Critical
