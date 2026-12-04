import Tanglegrams.Model

/-! Filtering leaf orders agrees with taking the induced rooted subtree. -/

namespace Tanglegrams
namespace PlaneTree

/-- Take the subtree induced by the retained leaves, suppressing unary vertices. -/
def prune (S : Finset Nat) : PlaneTree → Option PlaneTree
  | .leaf a => if a ∈ S then some (.leaf a) else none
  | .fork left right =>
      match left.prune S, right.prune S with
      | some a, some b => some (.fork a b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none

/-- The unique order of an empty subtree is the empty list. -/
def emptyOrFrontiers : Option PlaneTree → Finset (List Nat)
  | some tree => tree.frontiers
  | none => {[]}

private def joins (A B : Finset (List Nat)) : Finset (List Nat) :=
  (A ×ˢ B).image (fun p => p.1 ++ p.2) ∪
    (A ×ˢ B).image (fun p => p.2 ++ p.1)

private theorem mem_joins {A B : Finset (List Nat)} {order : List Nat} :
    order ∈ joins A B ↔
      ∃ a ∈ A, ∃ b ∈ B, a ++ b = order ∨ b ++ a = order := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨a, b⟩, hmem, hp⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
      exact ⟨a, ha, b, hb, Or.inl hp⟩
    · obtain ⟨⟨a, b⟩, hmem, hp⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
      exact ⟨a, ha, b, hb, Or.inr hp⟩
  · rintro ⟨a, ha, b, hb, hp | hp⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hp⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hp⟩))

private theorem joins_singleton_nil_left (B : Finset (List Nat)) : joins {[]} B = B := by
  ext order
  simp [mem_joins]

private theorem joins_singleton_nil_right (A : Finset (List Nat)) : joins A {[]} = A := by
  ext order
  simp [mem_joins]

private theorem restrictedFrontiers_fork (left right : PlaneTree) (S : Finset Nat) :
    (PlaneTree.fork left right).restrictedFrontiers S =
      joins (left.restrictedFrontiers S) (right.restrictedFrontiers S) := by
  ext order
  constructor
  · intro h
    obtain ⟨whole, hw, rfl⟩ := Finset.mem_image.mp h
    change whole ∈ joins left.frontiers right.frontiers at hw
    obtain ⟨a, ha, b, hb, hab | hba⟩ := mem_joins.mp hw
    · subst whole
      exact mem_joins.mpr ⟨_, Finset.mem_image_of_mem _ ha, _,
        Finset.mem_image_of_mem _ hb, Or.inl (by simp)⟩
    · subst whole
      exact mem_joins.mpr ⟨_, Finset.mem_image_of_mem _ ha, _,
        Finset.mem_image_of_mem _ hb, Or.inr (by simp)⟩
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := mem_joins.mp h
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
    rcases hab with hab | hba
    · exact Finset.mem_image.mpr ⟨A ++ B, mem_joins.mpr ⟨A, hA, B, hB, Or.inl rfl⟩,
        by simpa only [List.filter_append] using hab⟩
    · exact Finset.mem_image.mpr ⟨B ++ A, mem_joins.mpr ⟨A, hA, B, hB, Or.inr rfl⟩,
        by simpa only [List.filter_append] using hba⟩

theorem restrictedFrontiers_eq_prune (tree : PlaneTree) (S : Finset Nat) :
    tree.restrictedFrontiers S = emptyOrFrontiers (tree.prune S) := by
  induction tree with
  | leaf a =>
      by_cases h : a ∈ S <;> simp [restrictedFrontiers, prune, frontiers, emptyOrFrontiers, h]
  | fork left right ihl ihr =>
      rw [restrictedFrontiers_fork, ihl, ihr, prune]
      cases left.prune S <;> cases right.prune S
      · simp [emptyOrFrontiers, joins_singleton_nil_left]
      · simp [emptyOrFrontiers, joins_singleton_nil_left]
      · simp [emptyOrFrontiers, joins_singleton_nil_right]
      · rfl

/-- Natural leaf order of an induced subtree, with the empty case included. -/
def emptyOrLeaves : Option PlaneTree → List Nat
  | some tree => tree.leafOrder
  | none => []

theorem leafOrder_prune (tree : PlaneTree) (S : Finset Nat) :
    emptyOrLeaves (tree.prune S) = tree.leafOrder.filter (fun a => decide (a ∈ S)) := by
  induction tree with
  | leaf a =>
      by_cases h : a ∈ S <;> simp [prune, leafOrder, emptyOrLeaves, h]
  | fork left right ihl ihr =>
      simp only [leafOrder, List.filter_append, ← ihl, ← ihr, prune]
      cases left.prune S <;> cases right.prune S <;> simp [emptyOrLeaves, leafOrder]

end PlaneTree
end Tanglegrams
