import Tanglegrams.Restriction
import Tanglegrams.CommonClusters

/-! Independent binary orientations and the crossing predicate of the concrete model. -/

namespace Critical.TreeBridge

open Tanglegrams

/-- One bit at each internal fork. A true bit exchanges the two child blocks. -/
def Orientation : PlaneTree → Type
  | .leaf _ => PUnit
  | .fork l r => Bool × Orientation l × Orientation r

def orientedFrontier : (t : PlaneTree) → Orientation t → List Nat
  | .leaf a, _ => [a]
  | .fork l r, (flip, ol, or) =>
    if flip then orientedFrontier r or ++ orientedFrontier l ol
    else orientedFrontier l ol ++ orientedFrontier r or

private theorem mem_frontiers_fork {l r : PlaneTree} {o : List Nat} :
    o ∈ (PlaneTree.fork l r).frontiers ↔
      ∃ ol ∈ l.frontiers, ∃ or ∈ r.frontiers, o = ol ++ or ∨ o = or ++ ol := by
  simp only [PlaneTree.frontiers, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  aesop

theorem orientedFrontier_mem (t : PlaneTree) (o : Orientation t) :
    orientedFrontier t o ∈ t.frontiers := by
  induction t with
  | leaf a => simp [orientedFrontier, PlaneTree.frontiers]
  | fork l r ihl ihr =>
    rcases o with ⟨flip, ol, or⟩
    cases flip
    · exact mem_frontiers_fork.mpr ⟨_, ihl ol, _, ihr or, Or.inl rfl⟩
    · exact mem_frontiers_fork.mpr ⟨_, ihl ol, _, ihr or, Or.inr rfl⟩

theorem mem_frontiers_iff_exists_orientation (t : PlaneTree) (order : List Nat) :
    order ∈ t.frontiers ↔ ∃ o : Orientation t, orientedFrontier t o = order := by
  constructor
  · intro h
    induction t generalizing order with
    | leaf a =>
      have he : order = [a] := by simpa [PlaneTree.frontiers] using h
      exact ⟨PUnit.unit, he.symm⟩
    | fork l r ihl ihr =>
      obtain ⟨ol, hol, or, hor, hp | hp⟩ := mem_frontiers_fork.mp h
      · obtain ⟨lbits, hl⟩ := ihl ol hol
        obtain ⟨rbits, hr⟩ := ihr or hor
        exact ⟨(false, lbits, rbits), by simp [orientedFrontier, hl, hr, hp]⟩
      · obtain ⟨lbits, hl⟩ := ihl ol hol
        obtain ⟨rbits, hr⟩ := ihr or hor
        exact ⟨(true, lbits, rbits), by simp [orientedFrontier, hl, hr, hp]⟩
  · rintro ⟨o, rfl⟩
    exact orientedFrontier_mem t o

theorem filtered_frontier_iff (t : PlaneTree) (S : Finset Nat) (order : List Nat) :
    order ∈ PlaneTree.emptyOrFrontiers (t.prune S) ↔
      ∃ o : Orientation t, (orientedFrontier t o).filter (fun a => decide (a ∈ S)) = order := by
  rw [← PlaneTree.restrictedFrontiers_eq_prune]
  constructor
  · intro h
    obtain ⟨whole, hw, hfilter⟩ := Finset.mem_image.mp h
    obtain ⟨o, rfl⟩ := (mem_frontiers_iff_exists_orientation t whole).mp hw
    exact ⟨o, hfilter⟩
  · rintro ⟨o, rfl⟩
    exact Finset.mem_image_of_mem _ (orientedFrontier_mem t o)

theorem prune_nodup {t u : PlaneTree} (S : Finset Nat) (h : t.prune S = some u)
    (unique : t.leafOrder.Nodup) : u.leafOrder.Nodup := by
  have hleaf := t.leafOrder_prune S
  rw [h] at hleaf
  change u.leafOrder = _ at hleaf
  rw [hleaf]
  exact unique.filter _

theorem prune_label_mem_iff {t u : PlaneTree} (S : Finset Nat) (h : t.prune S = some u)
    (a : Nat) : a ∈ u.leafOrder ↔ a ∈ t.leafOrder ∧ a ∈ S := by
  have hleaf := t.leafOrder_prune S
  rw [h] at hleaf
  change u.leafOrder = _ at hleaf
  simp [hleaf]

/-- Reference left-to-right orientation at every fork. -/
def reference : (t : PlaneTree) → Orientation t
  | .leaf _ => PUnit.unit
  | .fork l r => (false, reference l, reference r)

theorem orientedFrontier_reference (t : PlaneTree) :
    orientedFrontier t (reference t) = t.leafOrder := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp [orientedFrontier, reference, PlaneTree.leafOrder, ihl, ihr]

abbrev Address := List Bool

/-- Read any actual fork address. At a leaf the value is irrelevant. -/
def bitAt : (t : PlaneTree) → Orientation t → Address → Bool
  | .leaf _, _, _ => false
  | .fork _ _, (bit, _, _), [] => bit
  | .fork l _, (_, ol, _), false :: path => bitAt l ol path
  | .fork _ r, (_, _, or), true :: path => bitAt r or path

/-- A prefix of false descends to the left child and true to the right child. -/
def ofBits : (t : PlaneTree) → (Address → Bool) → Orientation t
  | .leaf _, _ => PUnit.unit
  | .fork l r, bits =>
    (bits [], ofBits l (fun path => bits (false :: path)),
      ofBits r (fun path => bits (true :: path)))

def IsForkAddress : PlaneTree → Address → Prop
  | .leaf _, _ => False
  | .fork _ _, [] => True
  | .fork l _, false :: path => IsForkAddress l path
  | .fork _ r, true :: path => IsForkAddress r path

theorem bitAt_ofBits (t : PlaneTree) (bits : Address → Bool) (p : Address)
    (h : IsForkAddress t p) : bitAt t (ofBits t bits) p = bits p := by
  induction t generalizing p bits with
  | leaf a => exact h.elim
  | fork l r ihl ihr =>
    cases p with
    | nil => rfl
    | cons d p =>
      cases d
      · exact ihl _ p h
      · exact ihr _ p h

theorem ofBits_bitAt (t : PlaneTree) (o : Orientation t) :
    ofBits t (bitAt t o) = o := by
  induction t with
  | leaf a => cases o; rfl
  | fork l r ihl ihr =>
    rcases o with ⟨bit, ol, or⟩
    change (bit, ofBits l (bitAt l ol), ofBits r (bitAt r or)) = (bit, ol, or)
    rw [ihl ol, ihr or]

/-- The least common ancestor address for distinct present labels. -/
def pairAddress : PlaneTree → Nat → Nat → Address
  | .leaf _, _, _ => []
  | .fork l r, a, b =>
    if a ∈ l.leafOrder ∧ b ∈ l.leafOrder then false :: pairAddress l a b
    else if a ∈ r.leafOrder ∧ b ∈ r.leafOrder then true :: pairAddress r a b else []

theorem pairAddress_isFork {t : PlaneTree} {a b : Nat}
    (ha : a ∈ t.leafOrder) (hb : b ∈ t.leafOrder) (hne : a ≠ b) :
    IsForkAddress t (pairAddress t a b) := by
  induction t with
  | leaf c =>
    have ea : a = c := by simpa [PlaneTree.leafOrder] using ha
    have eb : b = c := by simpa [PlaneTree.leafOrder] using hb
    exact (hne (ea.trans eb.symm)).elim
  | fork l r ihl ihr =>
    by_cases hL : a ∈ l.leafOrder ∧ b ∈ l.leafOrder
    · simpa [pairAddress, hL, IsForkAddress] using ihl hL.1 hL.2
    · by_cases hR : a ∈ r.leafOrder ∧ b ∈ r.leafOrder
      · simpa [pairAddress, hL, hR, IsForkAddress] using ihr hR.1 hR.2
      · simp [pairAddress, hL, hR, IsForkAddress]

def pairFlip (t : PlaneTree) (o : Orientation t) (a b : Nat) : Bool :=
  bitAt t o (pairAddress t a b)

theorem pairFlip_ofBits {t : PlaneTree} (bits : Address → Bool) {a b : Nat}
    (ha : a ∈ t.leafOrder) (hb : b ∈ t.leafOrder) (hne : a ≠ b) :
    pairFlip t (ofBits t bits) a b = bits (pairAddress t a b) :=
  bitAt_ofBits t bits _ (pairAddress_isFork ha hb hne)

/-- Comparison at the unique separating fork of two different present labels. -/
def pairBefore : (t : PlaneTree) → Orientation t → Nat → Nat → Bool
  | .leaf _, _, _, _ => false
  | .fork l r, (flip, ol, or), a, b =>
    if a ∈ l.leafOrder ∧ b ∈ l.leafOrder then pairBefore l ol a b
    else if a ∈ r.leafOrder ∧ b ∈ r.leafOrder then pairBefore r or a b
    else decide (a ∈ l.leafOrder) ^^ flip

theorem pairBefore_eq_xor {t : PlaneTree} (o : Orientation t) {a b : Nat}
    (ha : a ∈ t.leafOrder) (hb : b ∈ t.leafOrder) (hne : a ≠ b) :
    pairBefore t o a b = (pairBefore t (reference t) a b ^^ pairFlip t o a b) := by
  induction t with
  | leaf c =>
    have ea : a = c := by simpa [PlaneTree.leafOrder] using ha
    have eb : b = c := by simpa [PlaneTree.leafOrder] using hb
    exact (hne (ea.trans eb.symm)).elim
  | fork l r ihl ihr =>
    rcases o with ⟨f, ol, or⟩
    by_cases hL : a ∈ l.leafOrder ∧ b ∈ l.leafOrder
    · simpa [pairBefore, pairFlip, pairAddress, bitAt, reference, hL] using ihl ol hL.1 hL.2
    · by_cases hR : a ∈ r.leafOrder ∧ b ∈ r.leafOrder
      · simpa [pairBefore, pairFlip, pairAddress, bitAt, reference, hL, hR] using
          ihr or hR.1 hR.2
      · simp [pairBefore, pairFlip, pairAddress, bitAt, reference, hL, hR]

private theorem mem_orientedFrontier {t : PlaneTree} (o : Orientation t) (a : Nat) :
    a ∈ orientedFrontier t o ↔ a ∈ t.leafOrder :=
  (PlaneTree.mem_frontiers_perm (orientedFrontier_mem t o)).mem_iff

private theorem idxOf_append_before {L R : List Nat} {a b : Nat} (ha : a ∈ L) (hb : b ∉ L) :
    (L ++ R).idxOf a < (L ++ R).idxOf b := by
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb]
  have h := List.idxOf_lt_length_of_mem ha
  omega

theorem pairBefore_iff_index {t : PlaneTree} (o : Orientation t) {a b : Nat}
    (unique : t.leafOrder.Nodup) (ha : a ∈ t.leafOrder) (hb : b ∈ t.leafOrder)
    (hne : a ≠ b) :
    pairBefore t o a b = true ↔ (orientedFrontier t o).idxOf a < (orientedFrontier t o).idxOf b := by
  induction t with
  | leaf c =>
    have ea : a = c := by simpa [PlaneTree.leafOrder] using ha
    have eb : b = c := by simpa [PlaneTree.leafOrder] using hb
    exact (hne (ea.trans eb.symm)).elim
  | fork l r ihl ihr =>
    rcases o with ⟨f, ol, or⟩
    have hd := List.nodup_append.mp unique
    have splitA : a ∈ l.leafOrder ∨ a ∈ r.leafOrder := List.mem_append.mp ha
    have splitB : b ∈ l.leafOrder ∨ b ∈ r.leafOrder := List.mem_append.mp hb
    let L := orientedFrontier l ol
    let R := orientedFrontier r or
    have lmem (x : Nat) : x ∈ L ↔ x ∈ l.leafOrder := mem_orientedFrontier ol x
    have rmem (x : Nat) : x ∈ R ↔ x ∈ r.leafOrder := mem_orientedFrontier or x
    have apart (x : Nat) (hx : x ∈ l.leafOrder) (hy : x ∈ r.leafOrder) : False :=
      hd.2.2 x hx x hy rfl
    change (if a ∈ l.leafOrder ∧ b ∈ l.leafOrder then pairBefore l ol a b
      else if a ∈ r.leafOrder ∧ b ∈ r.leafOrder then pairBefore r or a b
      else decide (a ∈ l.leafOrder) ^^ f) = true ↔
        (if f then R ++ L else L ++ R).idxOf a < (if f then R ++ L else L ++ R).idxOf b
    rcases splitA with haL | haR <;> rcases splitB with hbL | hbR
    · have ha' : a ∉ R := fun h => apart a haL ((rmem a).mp h)
      have hb' : b ∉ R := fun h => apart b hbL ((rmem b).mp h)
      have cmp := ihl ol hd.1 haL hbL
      change pairBefore l ol a b = true ↔ L.idxOf a < L.idxOf b at cmp
      rw [ite_eq_left ⟨haL, hbL⟩, cmp]
      cases f
      · simp [List.idxOf_append_of_mem ((lmem a).mpr haL),
          List.idxOf_append_of_mem ((lmem b).mpr hbL)]
      · simp [List.idxOf_append_of_notMem ha', List.idxOf_append_of_notMem hb']
    · have hbNL : b ∉ l.leafOrder := fun h => apart b h hbR
      have haNR : a ∉ r.leafOrder := fun h => apart a haL h
      have forward := idxOf_append_before (R := R) ((lmem a).mpr haL)
        ((lmem b).not.mpr hbNL)
      have back := idxOf_append_before (R := L) ((rmem b).mpr hbR)
        ((rmem a).not.mpr haNR)
      cases f <;> simp [haL, hbNL, haNR, forward, Nat.not_lt_of_ge (Nat.le_of_lt back)]
    · have haNL : a ∉ l.leafOrder := fun h => apart a h haR
      have hbNR : b ∉ r.leafOrder := fun h => apart b hbL h
      have forward := idxOf_append_before (R := L) ((rmem a).mpr haR)
        ((rmem b).not.mpr hbNR)
      have back := idxOf_append_before (R := R) ((lmem b).mpr hbL)
        ((lmem a).not.mpr haNL)
      cases f <;> simp [haNL, hbNR, forward, Nat.not_lt_of_ge (Nat.le_of_lt back)]
    · have haNL : a ∉ l.leafOrder := fun h => apart a h haR
      have hbNL : b ∉ l.leafOrder := fun h => apart b h hbR
      have ha' := (lmem a).not.mpr haNL
      have hb' := (lmem b).not.mpr hbNL
      have cmp := ihr or hd.2.1 haR hbR
      change pairBefore r or a b = true ↔ R.idxOf a < R.idxOf b at cmp
      rw [ite_eq_right (fun h => haNL h.1), ite_eq_left ⟨haR, hbR⟩, cmp]
      cases f
      · simp [List.idxOf_append_of_notMem ha', List.idxOf_append_of_notMem hb']
      · simp [List.idxOf_append_of_mem ((rmem a).mpr haR),
          List.idxOf_append_of_mem ((rmem b).mpr hbR)]

theorem pairBefore_swap {t : PlaneTree} (o : Orientation t) {a b : Nat}
    (unique : t.leafOrder.Nodup) (ha : a ∈ t.leafOrder) (hb : b ∈ t.leafOrder) (hne : a ≠ b) :
    pairBefore t o b a = !pairBefore t o a b := by
  induction t with
  | leaf c =>
    have ea : a = c := by simpa [PlaneTree.leafOrder] using ha
    have eb : b = c := by simpa [PlaneTree.leafOrder] using hb
    exact (hne (ea.trans eb.symm)).elim
  | fork l r ihl ihr =>
    rcases o with ⟨f, ol, or⟩
    have hd := List.nodup_append.mp unique
    have splitA : a ∈ l.leafOrder ∨ a ∈ r.leafOrder := List.mem_append.mp ha
    have splitB : b ∈ l.leafOrder ∨ b ∈ r.leafOrder := List.mem_append.mp hb
    have apart (x : Nat) (hx : x ∈ l.leafOrder) (hy : x ∈ r.leafOrder) : False :=
      hd.2.2 x hx x hy rfl
    rcases splitA with haL | haR <;> rcases splitB with hbL | hbR
    · simpa [pairBefore, haL, hbL] using ihl ol hd.1 haL hbL
    · have hbNL : b ∉ l.leafOrder := fun h => apart b h hbR
      have haNR : a ∉ r.leafOrder := fun h => apart a haL h
      cases f <;> simp [pairBefore, haL, hbNL, haNR]
    · have haNL : a ∉ l.leafOrder := fun h => apart a h haR
      have hbNR : b ∉ r.leafOrder := fun h => apart b hbL h
      cases f <;> simp [pairBefore, haNL, hbL, hbNR]
    · have haNL : a ∉ l.leafOrder := fun h => apart a h haR
      have hbNL : b ∉ l.leafOrder := fun h => apart b h hbR
      simpa [pairBefore, haNL, hbNL, haR, hbR] using ihr or hd.2.1 haR hbR

/-- In the reference order, every fork contributing to a comparison is unswapped. -/
def crossingParity (T : Tanglegram) (ol : Orientation T.left) (or : Orientation T.right)
    (a b : Nat) : Bool :=
  pairBefore T.left ol a b ^^ pairBefore T.right or a b

theorem crossingParity_eq_ref_xor (T : Tanglegram) (ol : Orientation T.left)
    (or : Orientation T.right) {a b : Nat} (ha : a ∈ T.labels) (hb : b ∈ T.labels)
    (hne : a ≠ b) :
    crossingParity T ol or a b =
      ((crossingParity T (reference T.left) (reference T.right) a b ^^
        pairFlip T.left ol a b) ^^ pairFlip T.right or a b) := by
  have hr {x : Nat} (hx : x ∈ T.labels) : x ∈ T.right.leafOrder :=
    List.mem_toFinset.mp (T.sameLabels ▸ hx)
  unfold crossingParity
  rw [pairBefore_eq_xor ol (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne,
    pairBefore_eq_xor or (hr ha) (hr hb) hne]
  cases pairBefore T.left (reference T.left) a b <;>
    cases pairBefore T.right (reference T.right) a b <;>
    cases pairFlip T.left ol a b <;> cases pairFlip T.right or a b <;> decide

private theorem xor_true_iff (p q : Bool) :
    (p ^^ q) = true ↔ (p = true ∧ q = false) ∨ (p = false ∧ q = true) := by
  cases p <;> cases q <;> decide

private theorem pairBefore_false_iff_index {t : PlaneTree} (o : Orientation t)
    {a b : Nat} (unique : t.leafOrder.Nodup) (ha : a ∈ t.leafOrder) (hb : b ∈ t.leafOrder)
    (hne : a ≠ b) :
    pairBefore t o a b = false ↔ (orientedFrontier t o).idxOf b < (orientedFrontier t o).idxOf a := by
  rw [← pairBefore_iff_index o unique hb ha hne.symm, pairBefore_swap o unique ha hb hne]
  cases pairBefore t o a b <;> decide

theorem crossingParity_true_iff (T : Tanglegram) (ol : Orientation T.left)
    (or : Orientation T.right) {a b : Nat} (ha : a ∈ T.labels) (hb : b ∈ T.labels)
    (hne : a ≠ b) :
    crossingParity T ol or a b = true ↔
      ((orientedFrontier T.left ol).idxOf a < (orientedFrontier T.left ol).idxOf b ∧
        (orientedFrontier T.right or).idxOf b < (orientedFrontier T.right or).idxOf a) ∨
      ((orientedFrontier T.left ol).idxOf b < (orientedFrontier T.left ol).idxOf a ∧
        (orientedFrontier T.right or).idxOf a < (orientedFrontier T.right or).idxOf b) := by
  have hl {x : Nat} (hx : x ∈ T.labels) : x ∈ T.left.leafOrder := List.mem_toFinset.mp hx
  have hr {x : Nat} (hx : x ∈ T.labels) : x ∈ T.right.leafOrder :=
    List.mem_toFinset.mp (T.sameLabels ▸ hx)
  rw [crossingParity, xor_true_iff,
    pairBefore_iff_index ol T.leftNodup (hl ha) (hl hb) hne,
    pairBefore_iff_index or T.rightNodup (hr ha) (hr hb) hne,
    pairBefore_false_iff_index ol T.leftNodup (hl ha) (hl hb) hne,
    pairBefore_false_iff_index or T.rightNodup (hr ha) (hr hb) hne]

def layoutOf (T : Tanglegram) (ol : Orientation T.left) (or : Orientation T.right) :
    Tanglegram.Layout :=
  (orientedFrontier T.left ol, orientedFrontier T.right or)

theorem layoutOf_mem (T : Tanglegram) (ol : Orientation T.left) (or : Orientation T.right) :
    layoutOf T ol or ∈ T.layouts :=
  Finset.mem_product.mpr ⟨orientedFrontier_mem T.left ol, orientedFrontier_mem T.right or⟩

theorem mem_layouts_iff_exists_orientation (T : Tanglegram) (layout : Tanglegram.Layout) :
    layout ∈ T.layouts ↔ ∃ ol or, layoutOf T ol or = layout := by
  constructor
  · intro h
    rcases layout with ⟨l, r⟩
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
    obtain ⟨ol, hL⟩ := (mem_frontiers_iff_exists_orientation T.left l).mp hl
    obtain ⟨or, hR⟩ := (mem_frontiers_iff_exists_orientation T.right r).mp hr
    exact ⟨ol, or, by simp [layoutOf, hL, hR]⟩
  · rintro ⟨ol, or, rfl⟩
    exact layoutOf_mem T ol or

/-- Compute the parity contribution on an unordered pair of retained labels. -/
def ParityCrosses (T : Tanglegram) (ol : Orientation T.left) (or : Orientation T.right)
    (pair : Finset Nat) : Prop :=
  ∃ a ∈ pair, ∃ b ∈ pair, a ≠ b ∧ crossingParity T ol or a b = true

instance (T : Tanglegram) (ol : Orientation T.left) (or : Orientation T.right)
    (pair : Finset Nat) : Decidable (ParityCrosses T ol or pair) := by
  unfold ParityCrosses
  infer_instance

theorem crosses_iff_parityCrosses (T : Tanglegram) (ol : Orientation T.left)
    (or : Orientation T.right) {pair : Finset Nat} (hp : pair ⊆ T.labels) :
    Tanglegram.Crosses (layoutOf T ol or) pair ↔ ParityCrosses T ol or pair := by
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    have hne : a ≠ b := fun h => (Nat.lt_irrefl _ (h ▸ h1))
    exact ⟨a, ha, b, hb, hne,
      (crossingParity_true_iff T ol or (hp ha) (hp hb) hne).mpr (Or.inl ⟨h1, h2⟩)⟩
  · rintro ⟨a, ha, b, hb, hne, h⟩
    rcases (crossingParity_true_iff T ol or (hp ha) (hp hb) hne).mp h with h | h
    · exact ⟨a, ha, b, hb, h.1, h.2⟩
    · exact ⟨b, hb, a, ha, h.1, h.2⟩

theorem crosses_pair_iff (T : Tanglegram) (ol : Orientation T.left) (or : Orientation T.right)
    {a b : Nat} (ha : a ∈ T.labels) (hb : b ∈ T.labels) (hne : a ≠ b) :
    Tanglegram.Crosses (layoutOf T ol or) {a, b} ↔ crossingParity T ol or a b = true := by
  rw [crossingParity_true_iff T ol or ha hb hne]
  constructor
  · rintro ⟨x, hx, y, hy, h1, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (Nat.lt_irrefl _ h1).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (Nat.lt_irrefl _ h1).elim
  · rintro (h | h)
    · exact ⟨a, by simp, b, by simp, h.1, h.2⟩
    · exact ⟨b, by simp, a, by simp, h.1, h.2⟩

theorem crossings_eq_parityMask (T : Tanglegram) (ol : Orientation T.left)
    (or : Orientation T.right) :
    T.crossings (layoutOf T ol or) = (T.labels.powersetCard 2).filter (ParityCrosses T ol or) := by
  ext pair
  rw [Tanglegram.crossings, Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right (fun h => crosses_iff_parityCrosses T ol or (Finset.mem_powersetCard.mp h).1)

/-- Identify an internal fork by the ordered sets of its children's labels. -/
def ofCutBits : (t : PlaneTree) → (PlaneTree.ForkCut → Bool) → Orientation t
  | .leaf _, _ => PUnit.unit
  | .fork l r, bits => (bits (l.leafLabels, r.leafLabels), ofCutBits l bits, ofCutBits r bits)

theorem ofCutBits_congr (t : PlaneTree) (f g : PlaneTree.ForkCut → Bool)
    (agree : ∀ c ∈ t.forkCuts, f c = g c) :
    ofCutBits t f = ofCutBits t g := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
    have hroot := agree _ (PlaneTree.mem_forkCuts_fork.mpr (Or.inl rfl))
    have hleft := ihl (fun c hc => agree c (PlaneTree.mem_forkCuts_fork.mpr (Or.inr (Or.inl hc))))
    have hright := ihr (fun c hc => agree c (PlaneTree.mem_forkCuts_fork.mpr (Or.inr (Or.inr hc))))
    simp [ofCutBits, hroot, hleft, hright]
    rfl

private theorem pairAddress_swap (t : PlaneTree) (a b : Nat) :
    pairAddress t b a = pairAddress t a b := by
  induction t with
  | leaf c => rfl
  | fork l r ihl ihr =>
    simp [pairAddress, ihl, ihr, and_comm]

/-- On a retained left-to-right pair of a cut, the flip is the assigned bit at that cut. -/
theorem pairFlip_ofCutBits_forward {t : PlaneTree} (bits : PlaneTree.ForkCut → Bool)
    {a b : Nat} {cut : PlaneTree.ForkCut} (unique : t.leafOrder.Nodup)
    (hc : cut ∈ t.forkCuts) (ha : a ∈ cut.1) (hb : b ∈ cut.2) :
    pairFlip t (ofCutBits t bits) a b = bits cut := by
  induction t with
  | leaf c => simp [PlaneTree.forkCuts] at hc
  | fork l r ihl ihr =>
    have h := List.nodup_append.mp unique
    rcases PlaneTree.mem_forkCuts_fork.mp hc with rfl | hl | hr
    · have ha' := List.mem_toFinset.mp ha
      have hb' := List.mem_toFinset.mp hb
      have hbNL : b ∉ l.leafOrder := fun hbL => h.2.2 b hbL b hb' rfl
      have haNR : a ∉ r.leafOrder := fun haR => h.2.2 a ha' a haR rfl
      simp [pairFlip, pairAddress, ofCutBits, bitAt, hbNL, haNR]
    · have haL := List.mem_toFinset.mp (PlaneTree.forkCut_subset hl (Finset.mem_union_left _ ha))
      have hbL := List.mem_toFinset.mp (PlaneTree.forkCut_subset hl (Finset.mem_union_right _ hb))
      simpa [pairFlip, pairAddress, ofCutBits, bitAt, haL, hbL] using ihl h.1 hl
    · have haR := List.mem_toFinset.mp (PlaneTree.forkCut_subset hr (Finset.mem_union_left _ ha))
      have hbR := List.mem_toFinset.mp (PlaneTree.forkCut_subset hr (Finset.mem_union_right _ hb))
      have haNL : a ∉ l.leafOrder := fun haL => h.2.2 a haL a haR rfl
      simpa [pairFlip, pairAddress, ofCutBits, bitAt, haNL, haR, hbR] using ihr h.2.1 hr

theorem pairFlip_ofCutBits {t : PlaneTree} (bits : PlaneTree.ForkCut → Bool)
    {a b : Nat} {cut : PlaneTree.ForkCut} (unique : t.leafOrder.Nodup)
    (hc : cut ∈ t.forkCuts) (hsep : (a ∈ cut.1 ∧ b ∈ cut.2) ∨ (a ∈ cut.2 ∧ b ∈ cut.1)) :
    pairFlip t (ofCutBits t bits) a b = bits cut := by
  rcases hsep with hf | hr
  · exact pairFlip_ofCutBits_forward bits unique hc hf.1 hf.2
  · have other := pairFlip_ofCutBits_forward bits unique hc hr.2 hr.1
    simpa [pairFlip, pairAddress_swap t a b] using other

/-- Read the bit of a cut. Values outside the tree's internal cuts are unused. -/
def readCutBit : (t : PlaneTree) → Orientation t → PlaneTree.ForkCut → Bool
  | .leaf _, _, _ => false
  | .fork l r, (flip, ol, or), cut =>
    if cut = (l.leafLabels, r.leafLabels) then flip
    else if cut ∈ l.forkCuts then readCutBit l ol cut else readCutBit r or cut

theorem ofCutBits_readCutBit {t : PlaneTree} (unique : t.leafOrder.Nodup) (o : Orientation t) :
    ofCutBits t (readCutBit t o) = o := by
  induction t with
  | leaf a => cases o; rfl
  | fork l r ihl ihr =>
    rcases o with ⟨flip, ol, or⟩
    have h := List.nodup_append.mp unique
    have apart (x : Nat) (hx : x ∈ l.leafLabels) (hy : x ∈ r.leafLabels) : False :=
      h.2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
    have hleft : ofCutBits l (readCutBit (.fork l r) (flip, ol, or)) = ofCutBits l (readCutBit l ol) := by
      apply ofCutBits_congr
      intro c hc
      have neq : c ≠ (l.leafLabels, r.leafLabels) := by
        rintro rfl
        obtain ⟨x, hx⟩ := r.leafLabels_nonempty
        exact apart x (PlaneTree.forkCut_subset hc (Finset.mem_union_right _ hx)) hx
      simp [readCutBit, neq, hc]
    have hright : ofCutBits r (readCutBit (.fork l r) (flip, ol, or)) = ofCutBits r (readCutBit r or) := by
      apply ofCutBits_congr
      intro c hc
      have neq : c ≠ (l.leafLabels, r.leafLabels) := by
        rintro rfl
        obtain ⟨x, hx⟩ := l.leafLabels_nonempty
        exact apart x hx (PlaneTree.forkCut_subset hc (Finset.mem_union_left _ hx))
      have notL : c ∉ l.forkCuts := by
        intro hcL
        obtain ⟨x, hx⟩ := (PlaneTree.forkCut_children_nonempty hc).1
        have hmem : x ∈ c.1 ∪ c.2 := Finset.mem_union_left _ hx
        exact apart x (PlaneTree.forkCut_subset hcL hmem) (PlaneTree.forkCut_subset hc hmem)
      simp [readCutBit, neq, notL]
    change (readCutBit (.fork l r) (flip, ol, or) (l.leafLabels, r.leafLabels),
      ofCutBits l (readCutBit (.fork l r) (flip, ol, or)),
      ofCutBits r (readCutBit (.fork l r) (flip, ol, or))) = (flip, ol, or)
    rw [hleft, hright, ihl h.1, ihr h.2.1]
    simp [readCutBit]

/-- Filtering preserves the index comparison of retained labels.
Adapted from Tanglegrams/AnchoredLayouts.lean. -/
theorem filter_preserves_idxOf_lt (keep : Nat → Bool) (x y : Nat)
    (order : List Nat) (hx : x ∈ order.filter keep) (hy : y ∈ order.filter keep) :
    (order.filter keep).idxOf x < (order.filter keep).idxOf y ↔
      order.idxOf x < order.idxOf y := by
  induction order with
  | nil => simp at hx
  | cons a rest ih =>
    have kx := (List.mem_filter.mp hx).2
    have ky := (List.mem_filter.mp hy).2
    cases kept : keep a
    · have nax : a ≠ x := fun equal => by simp [equal, kx] at kept
      have nay : a ≠ y := fun equal => by simp [equal, ky] at kept
      simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false] at hx hy ⊢
      rw [List.idxOf_cons_ne _ nax, List.idxOf_cons_ne _ nay, ih hx hy]
      exact Nat.succ_lt_succ_iff.symm
    · simp only [List.filter_cons, kept, ite_true] at hx hy ⊢
      by_cases equalX : a = x
      · subst x
        by_cases equalY : a = y
        · subst y
          simp
        · rw [List.idxOf_cons_self, List.idxOf_cons_self,
            List.idxOf_cons_ne _ equalY, List.idxOf_cons_ne _ equalY]
          omega
      · by_cases equalY : a = y
        · subst y
          simp [List.idxOf_cons_ne _ equalX]
        · have xRest : x ∈ rest.filter keep := (List.mem_cons.mp hx).resolve_left (Ne.symm equalX)
          have yRest : y ∈ rest.filter keep := (List.mem_cons.mp hy).resolve_left (Ne.symm equalY)
          simpa [List.idxOf_cons_ne _ equalX, List.idxOf_cons_ne _ equalY] using ih xRest yRest

def filterLayout (S : Finset Nat) (layout : Tanglegram.Layout) : Tanglegram.Layout :=
  (layout.1.filter (fun a => decide (a ∈ S)), layout.2.filter (fun a => decide (a ∈ S)))

theorem crosses_filterLayout_iff (T : Tanglegram) (S : Finset Nat) {layout : Tanglegram.Layout}
    (hlayout : layout ∈ T.layouts) {pair : Finset Nat} (hpair : pair ⊆ T.labels ∩ S) :
    Tanglegram.Crosses (filterLayout S layout) pair ↔ Tanglegram.Crosses layout pair := by
  have hl := PlaneTree.mem_frontiers_perm (Finset.mem_product.mp hlayout).1
  have hr := PlaneTree.mem_frontiers_perm (Finset.mem_product.mp hlayout).2
  have leftMem {x : Nat} (hx : x ∈ pair) : x ∈ (filterLayout S layout).1 := by
    have hp := Finset.mem_inter.mp (hpair hx)
    exact List.mem_filter.mpr ⟨hl.mem_iff.mpr (List.mem_toFinset.mp hp.1), decide_eq_true hp.2⟩
  have rightMem {x : Nat} (hx : x ∈ pair) : x ∈ (filterLayout S layout).2 := by
    have hp := Finset.mem_inter.mp (hpair hx)
    exact List.mem_filter.mpr ⟨hr.mem_iff.mpr (List.mem_toFinset.mp (T.sameLabels ▸ hp.1)),
      decide_eq_true hp.2⟩
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    exact ⟨a, ha, b, hb,
      (filter_preserves_idxOf_lt _ a b _ (leftMem ha) (leftMem hb)).mp h1,
      (filter_preserves_idxOf_lt _ b a _ (rightMem hb) (rightMem ha)).mp h2⟩
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    exact ⟨a, ha, b, hb,
      (filter_preserves_idxOf_lt _ a b _ (leftMem ha) (leftMem hb)).mpr h1,
      (filter_preserves_idxOf_lt _ b a _ (rightMem hb) (rightMem ha)).mpr h2⟩

end Critical.TreeBridge
