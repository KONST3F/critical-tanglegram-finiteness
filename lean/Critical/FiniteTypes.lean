import Tanglegrams.Model
import Mathlib.Data.Set.Finite.Basic

/-! A finite cover by numbered, ordered pairs of trees under a size bound. -/

namespace Critical

open Tanglegrams

def mapLabels (f : Nat → Nat) : PlaneTree → PlaneTree
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (mapLabels f l) (mapLabels f r)

@[simp] theorem leafOrder_mapLabels (f : Nat → Nat) (t : PlaneTree) :
    (mapLabels f t).leafOrder = t.leafOrder.map f := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp [mapLabels, PlaneTree.leafOrder, hl, hr]

private theorem leafOrder_positive (t : PlaneTree) : 0 < t.leafOrder.length := by
  induction t with
  | leaf a => simp [PlaneTree.leafOrder]
  | fork l r hl hr =>
      simp only [PlaneTree.leafOrder, List.length_append]
      omega

/-- All shapes with reference child orders up to the given recursive depth,
    over labels smaller than n. Repeated labels are allowed in this cover. -/
def treesUpTo (n : Nat) : Nat → Finset PlaneTree
  | 0 => ∅
  | h + 1 => (Finset.range n).image PlaneTree.leaf ∪
      ((treesUpTo n h).product (treesUpTo n h)).image (fun p => .fork p.1 p.2)

theorem mem_treesUpTo {n h : Nat} {t : PlaneTree}
    (hSize : t.leafOrder.length ≤ h) (hLabels : ∀ a ∈ t.leafOrder, a < n) :
    t ∈ treesUpTo n h := by
  induction h generalizing t with
  | zero =>
      have hp := leafOrder_positive t
      omega
  | succ h ih =>
      cases t with
      | leaf a =>
          exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (hLabels a (by
              simp [PlaneTree.leafOrder])), rfl⟩))
      | fork l r =>
          simp only [PlaneTree.leafOrder, List.length_append] at hSize
          have hl := leafOrder_positive l
          have hr := leafOrder_positive r
          have hLeft : l ∈ treesUpTo n h := ih (by omega)
            (fun a ha => hLabels a (by simp [PlaneTree.leafOrder, ha]))
          have hRight : r ∈ treesUpTo n h := ih (by omega)
            (fun a ha => hLabels a (by simp [PlaneTree.leafOrder, ha]))
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨(l,r), Finset.mem_product.mpr ⟨hLeft,hRight⟩, rfl⟩))

/-- Number a common label by its position in the reference left order. -/
def labelNumber (T : Tanglegram) (a : Nat) : Nat := T.left.leafOrder.idxOf a

theorem labelNumber_injOn (T : Tanglegram) :
    Set.InjOn (labelNumber T) (↑T.labels : Set Nat) := by
  intro a ha b _hb hab
  have ha' : a ∈ T.left.leafOrder := by simpa [Tanglegram.labels] using ha
  exact (List.idxOf_inj ha').mp hab

theorem labelNumber_lt (T : Tanglegram) {a : Nat} (ha : a ∈ T.labels) :
    labelNumber T a < T.labels.card := by
  have hcard : T.labels.card = T.left.leafOrder.length :=
    List.toFinset_card_of_nodup T.leftNodup
  have ha' : a ∈ T.left.leafOrder := by simpa [Tanglegram.labels] using ha
  rw [hcard]
  exact List.idxOf_lt_length_iff.mpr ha'

def numberedPair (T : Tanglegram) : PlaneTree × PlaneTree :=
  (mapLabels (labelNumber T) T.left, mapLabels (labelNumber T) T.right)

def boundedPairs (n : Nat) : Finset (PlaneTree × PlaneTree) :=
  (treesUpTo n n).product (treesUpTo n n)

theorem numberedPair_mem_boundedPairs {T : Tanglegram} {n : Nat}
    (hn : T.labels.card ≤ n) : numberedPair T ∈ boundedPairs n := by
  have hleft : T.labels.card = T.left.leafOrder.length :=
    List.toFinset_card_of_nodup T.leftNodup
  have hright : T.labels.card = T.right.leafOrder.length := by
    change T.left.leafOrder.toFinset.card = T.right.leafOrder.length
    rw [T.sameLabels, List.toFinset_card_of_nodup T.rightNodup]
  refine Finset.mem_product.mpr ⟨mem_treesUpTo ?_ ?_, mem_treesUpTo ?_ ?_⟩
  · simpa [numberedPair, ← hleft] using hn
  · intro a ha
    simp only [numberedPair, leafOrder_mapLabels] at ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact (labelNumber_lt T (by simpa [Tanglegram.labels] using hc)).trans_le hn
  · simpa [numberedPair, ← hright] using hn
  · intro a ha
    simp only [numberedPair, leafOrder_mapLabels] at ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have hc' : c ∈ T.labels := by
      change c ∈ T.left.leafOrder.toFinset
      rw [T.sameLabels]
      simpa using hc
    exact (labelNumber_lt T hc').trans_le hn

theorem finite_cover_of_size_bound (n : Nat) :
    ∃ U : Finset (PlaneTree × PlaneTree), ∀ T : Tanglegram, T.labels.card ≤ n →
      ∃ f : Nat → Nat, Set.InjOn f (↑T.labels : Set Nat) ∧
        (∀ a ∈ T.labels, f a < n) ∧ (mapLabels f T.left, mapLabels f T.right) ∈ U := by
  refine ⟨boundedPairs n, ?_⟩
  intro T hn
  exact ⟨labelNumber T, labelNumber_injOn T,
    fun _ ha => (labelNumber_lt T ha).trans_le hn, numberedPair_mem_boundedPairs hn⟩

/-- Apply this to a criticality predicate once its size bound is proved.
    Keeping reference orders still gives finiteness. -/
theorem finite_numbered_types_of_bound {P : Tanglegram → Prop} {n : Nat}
    (bound : ∀ T, P T → T.labels.card ≤ n) :
    Set.Finite {p : PlaneTree × PlaneTree | ∃ T : Tanglegram, P T ∧ numberedPair T = p} := by
  apply (boundedPairs n).finite_toSet.subset
  rintro p ⟨T, hT, rfl⟩
  exact numberedPair_mem_boundedPairs (bound T hT)

end Critical

