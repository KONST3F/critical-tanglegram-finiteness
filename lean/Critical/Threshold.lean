module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace Critical

/-- Constraints on subsets of a coordinate set, with a finite support for each check. -/
structure LocalSystem (Coord Check : Type*) [DecidableEq Coord] where
  support : Check → Finset Coord
  accepts : Check → Finset Coord → Prop
  localSupport : ∀ q X Y, X ∩ support q = Y ∩ support q → (accepts q X ↔ accepts q Y)

variable {Coord Check Leaf : Type*} [DecidableEq Coord]

def LocalSystem.Accepts (sys : LocalSystem Coord Check) (X : Finset Coord) : Prop :=
  ∀ q, sys.accepts q X

def LocalSystem.AcceptsOnly (sys : LocalSystem Coord Check) (H : Finset Check)
    (X : Finset Coord) : Prop :=
  ∀ q ∈ H, sys.accepts q X

/-- The number of internal nodes in the complete search tree with this budget. -/
def searchNodes (width : Nat) : Nat → Nat
  | 0 => 0
  | budget + 1 => 1 + width * searchNodes width budget

open scoped BigOperators

theorem exists_subfamily_above_prefix [DecidableEq Check]
    (sys : LocalSystem Coord Check) (width budget : Nat) (E : Finset Coord)
    (hwidth : ∀ q, (sys.support q).card ≤ width)
    (hno : ∀ X, E ⊆ X → X.card < E.card + budget → ¬ sys.Accepts X) :
    ∃ H, H.card ≤ searchNodes width budget ∧
      ∀ X, E ⊆ X → X.card < E.card + budget → ¬ sys.AcceptsOnly H X := by
  classical
  induction budget generalizing E with
  | zero =>
      refine ⟨∅, by simp [searchNodes], ?_⟩
      intro X hEX hcard
      have h := Finset.card_le_card hEX
      omega
  | succ budget ih =>
      have hbad : ¬ sys.Accepts E := hno E (Finset.Subset.rfl) (by omega)
      obtain ⟨q, hq⟩ : ∃ q, ¬ sys.accepts q E := Classical.not_forall.mp hbad
      let candidates := sys.support q \ E
      have outside (e : ↑candidates) : (e : Coord) ∉ E :=
        (Finset.mem_sdiff.mp e.property).2
      have descendants (e : ↑candidates) :
          ∃ H, H.card ≤ searchNodes width budget ∧
            ∀ X, insert e.val E ⊆ X → X.card < (insert e.val E).card + budget →
              ¬ sys.AcceptsOnly H X := by
        apply ih (insert e.val E)
        intro X hEX hcard
        apply hno X
        · exact fun a ha => hEX (Finset.mem_insert_of_mem ha)
        · rw [Finset.card_insert_of_notMem (outside e)] at hcard
          omega
      choose H hHbound hHdeny using descendants
      let rest := candidates.attach.biUnion H
      refine ⟨insert q rest, ?_, ?_⟩
      · have hcandidates : candidates.card ≤ width :=
          (Finset.card_le_card Finset.sdiff_subset).trans (hwidth q)
        have hrest : rest.card ≤ width * searchNodes width budget := by
          calc
            rest.card ≤ ∑ e ∈ candidates.attach, (H e).card := Finset.card_biUnion_le
            _ ≤ ∑ _e ∈ candidates.attach, searchNodes width budget :=
              Finset.sum_le_sum (fun e _ => hHbound e)
            _ = candidates.card * searchNodes width budget := by simp
            _ ≤ width * searchNodes width budget := Nat.mul_le_mul_right _ hcandidates
        exact (Finset.card_insert_le q rest).trans (by
          rw [searchNodes]
          omega)
      · intro X hEX hcard hgood
        have hqX : sys.accepts q X := hgood q (Finset.mem_insert_self q rest)
        have hextra : ∃ a ∈ candidates, a ∈ X := by
          by_contra hn
          have hinters : X ∩ sys.support q = E ∩ sys.support q := by
            apply Finset.Subset.antisymm
            · intro a ha
              obtain ⟨haX, haS⟩ := Finset.mem_inter.mp ha
              have haE : a ∈ E := by
                by_contra haE
                exact hn ⟨a, Finset.mem_sdiff.mpr ⟨haS, haE⟩, haX⟩
              exact Finset.mem_inter.mpr ⟨haE, haS⟩
            · intro a ha
              obtain ⟨haE, haS⟩ := Finset.mem_inter.mp ha
              exact Finset.mem_inter.mpr ⟨hEX haE, haS⟩
          exact hq ((sys.localSupport q X E hinters).mp hqX)
        obtain ⟨a, ha, haX⟩ := hextra
        let e : ↑candidates := ⟨a, ha⟩
        apply hHdeny e X
        · exact Finset.insert_subset_iff.mpr ⟨haX, hEX⟩
        · rw [Finset.card_insert_of_notMem (outside e)]
          omega
        · intro z hz
          apply hgood z
          apply Finset.mem_insert_of_mem
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_attach candidates e, hz⟩

/-- The same threshold obstruction is certified by a bounded subfamily of checks. -/
theorem exists_threshold_subfamily [DecidableEq Check]
    (sys : LocalSystem Coord Check) (width r : Nat)
    (hwidth : ∀ q, (sys.support q).card ≤ width)
    (hno : ∀ X, X.card < r → ¬ sys.Accepts X) :
    ∃ H, H.card ≤ searchNodes width r ∧
      ∀ X, X.card < r → ¬ sys.AcceptsOnly H X := by
  simpa using
    exists_subfamily_above_prefix sys width r ∅ hwidth (fun X _ h => hno X (by simpa using h))

/-- Collecting the leaf supports of selected checks yields a small leaf certificate. -/
theorem exists_threshold_leaf_set [DecidableEq Check] [DecidableEq Leaf]
    (sys : LocalSystem Coord Check) (width leafWidth r : Nat)
    (checkLeaves : Check → Finset Leaf)
    (hwidth : ∀ q, (sys.support q).card ≤ width)
    (hleaves : ∀ q, (checkLeaves q).card ≤ leafWidth)
    (hno : ∀ X, X.card < r → ¬ sys.Accepts X) :
    ∃ W, W.card ≤ leafWidth * searchNodes width r ∧
      ∀ X, X.card < r → ¬ (∀ q, checkLeaves q ⊆ W → sys.accepts q X) := by
  obtain ⟨H, hHcard, hH⟩ := exists_threshold_subfamily sys width r hwidth hno
  let W := H.biUnion checkLeaves
  refine ⟨W, ?_, ?_⟩
  · calc
      W.card ≤ ∑ q ∈ H, (checkLeaves q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ H, leafWidth := Finset.sum_le_sum (fun q _ => hleaves q)
      _ = H.card * leafWidth := by simp
      _ ≤ searchNodes width r * leafWidth := Nat.mul_le_mul_right _ hHcard
      _ = leafWidth * searchNodes width r := Nat.mul_comm _ _
  · intro X hX hall
    apply hH X hX
    intro q hq
    exact hall q (fun z hz => Finset.mem_biUnion.mpr ⟨q, hq, hz⟩)

theorem searchNodes_four (r : Nat) : 3 * searchNodes 4 r + 1 = 4 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [searchNodes, Nat.pow_succ]
      omega

theorem searchNodes_four_div (r : Nat) : searchNodes 4 r = (4 ^ r - 1) / 3 := by
  have h := searchNodes_four r
  omega

/-- A restriction inherits all checks supported on the retained leaves. At width
four this gives the explicit nonempty leaf bound from the branching argument. -/
theorem exists_nonempty_restriction_threshold [DecidableEq Check] [DecidableEq Leaf]
    [Nonempty Leaf] (sys : LocalSystem Coord Check) (r : Nat) (hr : 0 < r)
    (checkLeaves : Check → Finset Leaf) (restricted : Finset Leaf → Finset Coord → Prop)
    (hwidth : ∀ q, (sys.support q).card ≤ 4)
    (hleaves : ∀ q, (checkLeaves q).card ≤ 4)
    (hinherits : ∀ W X q, restricted W X → checkLeaves q ⊆ W → sys.accepts q X)
    (hno : ∀ X, X.card < r → ¬ sys.Accepts X) :
    ∃ W, W.Nonempty ∧ W.card ≤ 4 * ((4 ^ r - 1) / 3) ∧
      ∀ X, X.card < r → ¬ restricted W X := by
  obtain ⟨W, hW, hDeny⟩ := exists_threshold_leaf_set sys 4 4 r checkLeaves hwidth hleaves hno
  rw [← searchNodes_four_div]
  obtain ⟨leaf⟩ : Nonempty Leaf := inferInstance
  by_cases hn : W.Nonempty
  · refine ⟨W, hn, hW, ?_⟩
    exact fun X hX hR => hDeny X hX (fun q hq => hinherits W X q hR hq)
  · refine ⟨{leaf}, Finset.singleton_nonempty _, ?_, ?_⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      simp only [Finset.card_singleton, searchNodes]
      omega
    · intro X hX hR
      have hEmpty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hDeny X hX
      intro q hq
      apply hinherits {leaf} X q hR
      exact hq.trans (hEmpty ▸ Finset.empty_subset _)

/-- In a critical instance every nonempty threshold certificate is the full leaf set. -/
theorem critical_leaf_bound [DecidableEq Check] [DecidableEq Leaf]
    [Fintype Leaf] [Nonempty Leaf] (sys : LocalSystem Coord Check) (r : Nat) (hr : 0 < r)
    (checkLeaves : Check → Finset Leaf) (restricted : Finset Leaf → Finset Coord → Prop)
    (hwidth : ∀ q, (sys.support q).card ≤ 4)
    (hleaves : ∀ q, (checkLeaves q).card ≤ 4)
    (hinherits : ∀ W X q, restricted W X → checkLeaves q ⊆ W → sys.accepts q X)
    (hno : ∀ X, X.card < r → ¬ sys.Accepts X)
    (hcritical : ∀ W : Finset Leaf, W.Nonempty → W ≠ Finset.univ →
      ∃ X, X.card < r ∧ restricted W X) :
    Fintype.card Leaf ≤ 4 * ((4 ^ r - 1) / 3) := by
  obtain ⟨W, hWne, hWcard, hDeny⟩ :=
    exists_nonempty_restriction_threshold sys r hr checkLeaves restricted
      hwidth hleaves hinherits hno
  have hWhole : W = Finset.univ := by
    by_contra hn
    obtain ⟨X, hX, hR⟩ := hcritical W hWne hn
    exact hDeny X hX hR
  simpa [hWhole] using hWcard

/-- Lifting sparse solutions through nested stages, assuming the zero-extension test
at each stage. The stages can be supplied by an affine basis selection. -/
theorem staged_lift
    (sys : LocalSystem Coord Check) (checks : Nat → Finset Check) (coords : Nat → Finset Coord)
    (hNested : ∀ j, checks j ⊆ checks (j + 1))
    (hSupport : ∀ j q, q ∈ checks j → sys.support q ⊆ coords j)
    (hZero : ∀ j X, X ⊆ coords j → sys.AcceptsOnly (checks (j + 1)) X → sys.Accepts X)
    (r : Nat) (X : Finset Coord) (hCard : X.card < r) (hAccept : sys.AcceptsOnly (checks r) X) :
    ∃ Y, Y ⊆ X ∧ sys.Accepts Y := by
  induction r generalizing X with
  | zero => omega
  | succ r ih =>
      by_cases hOld : X ⊆ coords r
      · exact ⟨X, Finset.Subset.rfl, hZero r X hOld hAccept⟩
      · let old := X ∩ coords r
        have hSub : old ⊆ X := Finset.inter_subset_left
        have hStrict : old ⊂ X := by
          refine ssubset_iff_subset_ne.mpr ⟨hSub, ?_⟩
          intro heq
          apply hOld
          rw [← heq]
          exact Finset.inter_subset_right
        have hShrink := Finset.card_lt_card hStrict
        have hOldAccept : sys.AcceptsOnly (checks r) old := by
          intro q hq
          have hsame : old ∩ sys.support q = X ∩ sys.support q := by
            ext a
            simp only [old, Finset.mem_inter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hSupport r q hq h.2⟩, h.2⟩⟩
          exact (sys.localSupport q old X hsame).mpr (hAccept q (hNested r hq))
        obtain ⟨Y, hY, hReal⟩ := ih old (by omega) hOldAccept
        exact ⟨Y, hY.trans hSub, hReal⟩

theorem staged_threshold
    (sys : LocalSystem Coord Check) (checks : Nat → Finset Check) (coords : Nat → Finset Coord)
    (hNested : ∀ j, checks j ⊆ checks (j + 1))
    (hSupport : ∀ j q, q ∈ checks j → sys.support q ⊆ coords j)
    (hZero : ∀ j X, X ⊆ coords j → sys.AcceptsOnly (checks (j + 1)) X → sys.Accepts X)
    (r : Nat) (hno : ∀ X, X.card < r → ¬ sys.Accepts X) :
    ∀ X, X.card < r → ¬ sys.AcceptsOnly (checks r) X := by
  intro X hX hAccept
  obtain ⟨Y, hSub, hY⟩ := staged_lift sys checks coords hNested hSupport hZero r X hX hAccept
  exact hno Y ((Finset.card_le_card hSub).trans_lt hX) hY

/-- Arithmetic envelope for the round estimates. Index zero denotes the first
nontrivial round, D denotes affine dimension plus one, and N the leaf count. -/
theorem affine_round_bounds (D N : Nat → Nat)
    (hD0 : D 0 ≤ 4) (hN0 : N 0 ≤ 4)
    (hD : ∀ j, D (j + 1) ≤ max (D j + 3) (3 * D j))
    (hN : ∀ j, N (j + 1) ≤ N j + max 4 (2 * D j)) :
    ∀ j, D j ≤ 4 * 3 ^ j ∧ N j ≤ 4 * 3 ^ j := by
  intro j
  induction j with
  | zero => simpa using And.intro hD0 hN0
  | succ j ih =>
      have hPow : 1 ≤ 3 ^ j := Nat.pow_pos (by decide)
      have hDnext : D (j + 1) ≤ 4 * 3 ^ (j + 1) := by
        apply (hD j).trans
        rw [Nat.pow_succ]
        apply max_le
        · omega
        · omega
      have hNnext : N (j + 1) ≤ 4 * 3 ^ (j + 1) := by
        apply (hN j).trans
        rw [Nat.pow_succ]
        have hGrows : max 4 (2 * D j) ≤ 8 * 3 ^ j := by
          apply max_le <;> omega
        omega
      exact ⟨hDnext, hNnext⟩

/-- Select original rows that detect exactly whether a linear functional
annihilates every row. Each selected row is nonzero. -/
theorem exists_linear_check_basis {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] [Module.Finite K M] [Fintype Check] [DecidableEq Check]
    (row : Check → M) :
    ∃ H : Finset Check, H.card ≤ Module.finrank K M ∧ (∀ q ∈ H, row q ≠ 0) ∧
      ∀ ev : M →ₗ[K] K, (∀ q ∈ H, ev (row q) = 0) → ∀ q, ev (row q) = 0 := by
  classical
  obtain ⟨I, pick, hpick, hspan, hind⟩ := exists_linearIndependent' K row
  let _ : Finite I := Finite.of_injective pick hpick
  let _ : Fintype I := Fintype.ofFinite I
  let map : I ↪ Check := ⟨pick, hpick⟩
  let H := Finset.univ.map map
  refine ⟨H, ?_, ?_, ?_⟩
  · simpa [H] using hind.fintype_card_le_finrank
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq
    exact hind.ne_zero i
  · intro ev hzero q
    have hker : Submodule.span K (Set.range (row ∘ pick)) ≤ LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hzero (pick i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [hspan] at hker
    exact hker (Submodule.subset_span ⟨q, rfl⟩)

/-- The two alternatives in a round of affine selection. Rows are represented
in affine coordinates including the constant row. -/
theorem exists_affine_check_selection {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] [Module.Finite K M] [Fintype Check] [DecidableEq Check]
    (row : Check → M) (constantRow : M) :
    ∃ H : Finset Check,
      ((∃ q, H = {q} ∧ row q = constantRow) ∨
        (H.card ≤ Module.finrank K M ∧ ∀ q ∈ H, row q ≠ 0 ∧ row q ≠ constantRow)) ∧
      ∀ ev : M →ₗ[K] K, ev constantRow = 1 →
        (∀ q ∈ H, ev (row q) = 0) → ∀ q, ev (row q) = 0 := by
  by_cases hconstant : ∃ q, row q = constantRow
  · obtain ⟨q, hq⟩ := hconstant
    refine ⟨{q}, Or.inl ⟨q, rfl, hq⟩, ?_⟩
    intro ev hev hzero q'
    have h₀ := hzero q (Finset.mem_singleton_self q)
    rw [hq, hev] at h₀
    exact (one_ne_zero h₀).elim
  · obtain ⟨H, hcard, hnonzero, hzero⟩ := exists_linear_check_basis (K := K) row
    refine ⟨H, Or.inr ⟨hcard, ?_⟩, fun ev _ => hzero ev⟩
    exact fun q hq => ⟨hnonzero q hq, fun heq => hconstant ⟨q, heq⟩⟩

end Critical
