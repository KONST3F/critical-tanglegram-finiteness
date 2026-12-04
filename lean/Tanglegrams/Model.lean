import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Basic

/-!
# Binary tanglegrams and the question of Czabarka, Helm and Székely

The order of the children is a reference order. Every internal node can be
reversed independently when choosing a layout.
-/

namespace Tanglegrams

/-- A rooted full binary tree with labelled leaves. -/
inductive PlaneTree where
  | leaf (label : Nat)
  | fork (left right : PlaneTree)
  deriving DecidableEq, Repr

namespace PlaneTree

/-- The left-to-right leaf order before making any reversals. -/
def leafOrder : PlaneTree → List Nat
  | .leaf a => [a]
  | .fork left right => left.leafOrder ++ right.leafOrder

/-- All leaf orders obtainable by independently reversing children. -/
def frontiers : PlaneTree → Finset (List Nat)
  | .leaf a => {[a]}
  | .fork left right =>
      let layouts := left.frontiers ×ˢ right.frontiers
      layouts.image (fun p => p.1 ++ p.2) ∪
        layouts.image (fun p => p.2 ++ p.1)

theorem leafOrder_mem_frontiers (tree : PlaneTree) : tree.leafOrder ∈ tree.frontiers := by
  induction tree with
  | leaf a => simp [leafOrder, frontiers]
  | fork left right ihl ihr =>
      apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr ⟨(left.leafOrder, right.leafOrder),
        Finset.mem_product.mpr ⟨ihl, ihr⟩, rfl⟩)

theorem frontiers_nonempty (tree : PlaneTree) : tree.frontiers.Nonempty :=
  ⟨tree.leafOrder, tree.leafOrder_mem_frontiers⟩

theorem mem_frontiers_perm {tree : PlaneTree} {order : List Nat}
    (h : order ∈ tree.frontiers) : order.Perm tree.leafOrder := by
  induction tree generalizing order with
  | leaf a =>
      have heq : order = [a] := by simpa [frontiers] using h
      subst order
      exact List.Perm.refl _
  | fork left right ihl ihr =>
      change order ∈
        ((left.frontiers ×ˢ right.frontiers).image (fun p => p.1 ++ p.2) ∪
          (left.frontiers ×ˢ right.frontiers).image (fun p => p.2 ++ p.1)) at h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hmem, rfl⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
        exact (ihl ha).append (ihr hb)
      · rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hmem, rfl⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
        exact List.perm_append_comm.trans ((ihl ha).append (ihr hb))

/-- The possible orders on a set of retained leaves, after deleting the others. -/
def restrictedFrontiers (tree : PlaneTree) (labels : Finset Nat) : Finset (List Nat) :=
  tree.frontiers.image (fun order => order.filter (fun a => decide (a ∈ labels)))

end PlaneTree

/-- The common labels encode the leaf matching. Each occurs once in each tree. -/
structure Tanglegram where
  left : PlaneTree
  right : PlaneTree
  leftNodup : left.leafOrder.Nodup
  rightNodup : right.leafOrder.Nodup
  sameLabels : left.leafOrder.toFinset = right.leafOrder.toFinset

namespace Tanglegram

def labels (T : Tanglegram) : Finset Nat :=
  T.left.leafOrder.toFinset

/-- A layout consists of one admissible order on each side. -/
abbrev Layout := List Nat × List Nat

def layouts (T : Tanglegram) : Finset Layout :=
  T.left.frontiers ×ˢ T.right.frontiers

theorem layouts_nonempty (T : Tanglegram) : T.layouts.Nonempty :=
  ⟨(T.left.leafOrder, T.right.leafOrder), Finset.mem_product.mpr
    ⟨T.left.leafOrder_mem_frontiers, T.right.leafOrder_mem_frontiers⟩⟩

/-- A pair of matching edges crosses when their leaf labels occur in opposite orders. -/
def Crosses (layout : Layout) (pair : Finset Nat) : Prop :=
  ∃ a ∈ pair, ∃ b ∈ pair,
    layout.1.idxOf a < layout.1.idxOf b ∧ layout.2.idxOf b < layout.2.idxOf a

instance (layout : Layout) (pair : Finset Nat) : Decidable (Crosses layout pair) := by
  unfold Crosses
  infer_instance

/-- The set of unordered crossing pairs in a particular layout. -/
def crossings (T : Tanglegram) (layout : Layout) : Finset (Finset Nat) :=
  (T.labels.powersetCard 2).filter (Crosses layout)

def crossingCounts (T : Tanglegram) : Finset Nat :=
  T.layouts.image (fun layout => (T.crossings layout).card)

theorem crossingCounts_nonempty (T : Tanglegram) : T.crossingCounts.Nonempty :=
  T.layouts_nonempty.image _

/-- The minimum crossing count over all layouts. -/
def crossingNumber (T : Tanglegram) : Nat :=
  T.crossingCounts.min' T.crossingCounts_nonempty

theorem crossingNumber_le (T : Tanglegram) {layout : Layout} (h : layout ∈ T.layouts) :
    T.crossingNumber ≤ (T.crossings layout).card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ h)

/-- A restriction is planar if its two trees share an admissible leaf order. -/
def planarOn (T : Tanglegram) (S : Finset Nat) : Prop :=
  (T.left.restrictedFrontiers S ∩ T.right.restrictedFrontiers S).Nonempty

/-- The cross-responsible sets in arXiv:2505.00163. -/
def badQuartets (T : Tanglegram) : Finset (Finset Nat) :=
  (T.labels.powersetCard 4).filter (fun S =>
    T.left.restrictedFrontiers S ∩ T.right.restrictedFrontiers S = ∅)

theorem mem_badQuartets (T : Tanglegram) (S : Finset Nat) :
    S ∈ T.badQuartets ↔ S ⊆ T.labels ∧ S.card = 4 ∧ ¬ T.planarOn S := by
  simp [badQuartets, planarOn, Finset.not_nonempty_iff_eq_empty, and_assoc]

/-- All labels contained in at least one cross-responsible set. -/
def dirtyLabels (T : Tanglegram) : Finset Nat :=
  T.badQuartets.biUnion id

/-- All crossings lie between labels in the supplied set. -/
def CrossingsWithin (T : Tanglegram) (layout : Layout) (S : Finset Nat) : Prop :=
  ∀ pair ∈ T.crossings layout, pair ⊆ S

/-- There is a layout in which no crossing touches a clean label. -/
def CleanLayout (T : Tanglegram) : Prop :=
  ∃ layout ∈ T.layouts, T.CrossingsWithin layout T.dirtyLabels

end Tanglegram

/-- The question at the end of §1 of arXiv:2505.00163. -/
def BoundedByBadQuartets : Prop :=
  ∃ bound : Nat → Nat, ∀ T : Tanglegram,
    T.crossingNumber ≤ bound T.badQuartets.card

/-- The explicit bound obtained in the accompanying manuscript. -/
def QuadraticBound : Prop :=
  ∀ T : Tanglegram, T.crossingNumber ≤ (4 * T.badQuartets.card).choose 2

end Tanglegrams
