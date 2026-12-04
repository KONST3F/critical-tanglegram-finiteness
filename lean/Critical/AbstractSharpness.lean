import Std.Tactic

namespace Critical.AbstractSharpness

/-! The parity equations along the attachment history of the abstract example.
Each node is an edge of the abstract graph, with three children when that
edge is expanded. The four trees below correspond to the four initial edges. -/

inductive Expansion : Nat → Type where
  | terminal : Bool → Expansion 0
  | extend {depth : Nat} : Bool → Expansion depth → Expansion depth →
      Expansion depth → Expansion (depth + 1)

def Expansion.bit : Expansion depth → Bool
  | .terminal value | .extend value .. => value

def bitWeight (value : Bool) : Nat := if value then 1 else 0

def Expansion.weight : Expansion depth → Nat
  | .terminal value => bitWeight value
  | .extend value first second third =>
      bitWeight value + first.weight + second.weight + third.weight

def Expansion.valid : Expansion depth → Prop
  | .terminal _ => True
  | .extend value first second third =>
      first.valid ∧ second.valid ∧ third.valid ∧
        value = ((first.bit ^^ second.bit) ^^ third.bit)

theorem Expansion.weight_of_root_one (edge : Expansion depth) (valid : edge.valid)
    (rootOne : edge.bit = true) : depth + 1 ≤ edge.weight := by
  induction edge with
  | terminal value =>
    change value = true at rootOne
    subst value
    decide
  | @extend depth value first second third firstIH secondIH thirdIH =>
    change value = true at rootOne
    subst value
    obtain ⟨firstValid, secondValid, thirdValid, parity⟩ := valid
    change depth + 1 + 1 ≤ 1 + first.weight + second.weight + third.weight
    cases firstBit : first.bit
    · cases secondBit : second.bit
      · cases thirdBit : third.bit
        · simp [firstBit, secondBit, thirdBit] at parity
        · have bound := thirdIH thirdValid thirdBit
          omega
      · have bound := secondIH secondValid secondBit
        omega
    · have bound := firstIH firstValid firstBit
      omega

/-- Put the chosen root bit along one descending chain. -/
def chain : (depth : Nat) → Bool → Expansion depth
  | 0, bit => .terminal bit
  | depth + 1, bit =>
      .extend bit (chain depth bit) (chain depth false) (chain depth false)

@[simp] theorem chain_bit (depth : Nat) (bit : Bool) : (chain depth bit).bit = bit := by
  cases depth <;> rfl

theorem chain_valid (depth : Nat) (bit : Bool) : (chain depth bit).valid := by
  induction depth generalizing bit with
  | zero => trivial
  | succ depth ih =>
    cases bit <;> simp [chain, Expansion.valid, ih]

theorem chain_weight (depth : Nat) (bit : Bool) :
    (chain depth bit).weight = if bit then depth + 1 else 0 := by
  induction depth generalizing bit with
  | zero => cases bit <;> rfl
  | succ depth ih => cases bit <;> simp [chain, Expansion.weight, bitWeight, ih] <;> omega

structure InitialCycle (depth : Nat) where
  first : Expansion depth
  second : Expansion depth
  third : Expansion depth
  fourth : Expansion depth

def InitialCycle.weight (cycle : InitialCycle depth) : Nat :=
  cycle.first.weight + cycle.second.weight + cycle.third.weight + cycle.fourth.weight

def InitialCycle.valid (cycle : InitialCycle depth) : Prop :=
  cycle.first.valid ∧ cycle.second.valid ∧ cycle.third.valid ∧ cycle.fourth.valid ∧
    ((cycle.first.bit ^^ cycle.second.bit) ^^ (cycle.third.bit ^^ cycle.fourth.bit)) = true

theorem InitialCycle.weight_lower_bound (cycle : InitialCycle depth) (valid : cycle.valid) :
    depth + 1 ≤ cycle.weight := by
  obtain ⟨firstValid, secondValid, thirdValid, fourthValid, parity⟩ := valid
  unfold weight
  cases firstBit : cycle.first.bit
  · cases secondBit : cycle.second.bit
    · cases thirdBit : cycle.third.bit
      · cases fourthBit : cycle.fourth.bit
        · simp [firstBit, secondBit, thirdBit, fourthBit] at parity
        · have bound := cycle.fourth.weight_of_root_one fourthValid fourthBit
          omega
      · have bound := cycle.third.weight_of_root_one thirdValid thirdBit
        omega
    · have bound := cycle.second.weight_of_root_one secondValid secondBit
      omega
  · have bound := cycle.first.weight_of_root_one firstValid firstBit
    omega

/-- Exact weight in the abstract example's full system of construction-cycle
equations. Coordinates outside those cycles may be assigned zero. -/
theorem exists_minimum_weight (depth : Nat) :
    ∃ cycle : InitialCycle depth, cycle.valid ∧ cycle.weight = depth + 1 ∧
      ∀ other : InitialCycle depth, other.valid → cycle.weight ≤ other.weight := by
  let cycle : InitialCycle depth :=
    ⟨chain depth true, chain depth false, chain depth false, chain depth false⟩
  have valid : cycle.valid := by simp [cycle, InitialCycle.valid, chain_valid]
  have weight : cycle.weight = depth + 1 := by
    simp [cycle, InitialCycle.weight, chain_weight]
  refine ⟨cycle, valid, weight, fun other h => ?_⟩
  rw [weight]
  exact other.weight_lower_bound h

def activeEdges : Nat → Nat
  | 0 => 4
  | depth + 1 => 3 * activeEdges depth

def labelCount : Nat → Nat
  | 0 => 4
  | depth + 1 => labelCount depth + 2 * activeEdges depth

theorem counts (depth : Nat) :
    activeEdges depth = 4 * 3 ^ depth ∧ labelCount depth = 4 * 3 ^ depth := by
  induction depth with
  | zero => decide
  | succ depth ih =>
    simp only [activeEdges, labelCount, ih.1, ih.2, Nat.pow_succ]
    omega

section Restriction

variable {Vertex Edge : Type}

def EdgeOn (left right : Edge → Vertex) (keep : Vertex → Prop) (e : Edge) : Prop :=
  keep (left e) ∧ keep (right e)

/-- Restriction of a signed-potential system is exactly the corresponding
system on the induced edge set. The reverse implication extends vertex bits. -/
theorem signed_potential_restriction (left right : Edge → Vertex) (bias : Edge → Bool)
    (keep : Vertex → Prop) [DecidablePred keep]
    (mask : {e // EdgeOn left right keep e} → Bool) :
    (∃ x : Vertex → Bool, ∀ e : {e // EdgeOn left right keep e},
      mask e = (((bias e.val) ^^ x (left e.val)) ^^ x (right e.val))) ↔
    (∃ x : {v // keep v} → Bool, ∀ e : {e // EdgeOn left right keep e},
      mask e = (((bias e.val) ^^ x ⟨left e.val, e.property.1⟩) ^^
        x ⟨right e.val, e.property.2⟩)) := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨fun v => x v.val, h⟩
  · rintro ⟨x, h⟩
    refine ⟨fun v => if hv : keep v then x ⟨v, hv⟩ else false, fun e => ?_⟩
    simpa [e.property.1, e.property.2] using h e

end Restriction

/-- A restriction of the path a--c--d--b introduces a compatibility
condition between the old endpoints exactly when the whole path survives.
The bits on the edges are already shifted by their reference bits. -/
theorem attach_path_eliminate :
    ∀ keepA keepC keepD keepB a b ac cd db : Bool,
      (keepA → keepC → keepD → keepB → ((ac ^^ cd) ^^ db) = (a ^^ b)) ↔
      (∃ c d : Bool,
        (keepA → keepC → (a ^^ c) = ac) ∧
        (keepC → keepD → (c ^^ d) = cd) ∧
        (keepD → keepB → (d ^^ b) = db)) := by
  simp [Bool.xor]

/-- On the four vertices of the root face, the sole compatibility condition
is even shifted parity, and it applies exactly when all four vertices survive. -/
theorem initial_cycle_eliminate :
    ∀ keepA keepC keepD keepB ab ac cd db : Bool,
      (keepA → keepC → keepD → keepB → ((ac ^^ cd) ^^ db) = ab) ↔
      (∃ a b c d : Bool,
        (keepA → keepB → (a ^^ b) = ab) ∧
        (keepA → keepC → (a ^^ c) = ac) ∧
        (keepC → keepD → (c ^^ d) = cd) ∧
        (keepD → keepB → (d ^^ b) = db)) := by
  simp [Bool.xor]

/-- Choose one face from the last expansion stage below a given edge. -/
inductive FinalFace : Nat → Type where
  | here : FinalFace 1
  | first : FinalFace depth → FinalFace (depth + 1)
  | second : FinalFace depth → FinalFace (depth + 1)
  | third : FinalFace depth → FinalFace (depth + 1)

def Expansion.validExcept : FinalFace depth → Expansion depth → Prop
  | .here, .extend _ first second third => first.valid ∧ second.valid ∧ third.valid
  | .first face, .extend value first second third =>
      first.validExcept face ∧ second.valid ∧ third.valid ∧
        value = ((first.bit ^^ second.bit) ^^ third.bit)
  | .second face, .extend value first second third =>
      first.valid ∧ second.validExcept face ∧ third.valid ∧
        value = ((first.bit ^^ second.bit) ^^ third.bit)
  | .third face, .extend value first second third =>
      first.valid ∧ second.valid ∧ third.validExcept face ∧
        value = ((first.bit ^^ second.bit) ^^ third.bit)

/-- The unit chain stops at the old edge of the omitted face. -/
def stoppedChain : FinalFace depth → Expansion depth
  | .here => .extend true (.terminal false) (.terminal false) (.terminal false)
  | @FinalFace.first depth face =>
      .extend true (stoppedChain face) (chain depth false) (chain depth false)
  | @FinalFace.second depth face =>
      .extend true (chain depth false) (stoppedChain face) (chain depth false)
  | @FinalFace.third depth face =>
      .extend true (chain depth false) (chain depth false) (stoppedChain face)

@[simp] theorem stoppedChain_bit (face : FinalFace depth) : (stoppedChain face).bit = true := by
  cases face <;> rfl

theorem stoppedChain_validExcept (face : FinalFace depth) :
    (stoppedChain face).validExcept face := by
  induction face <;> simp [stoppedChain, Expansion.validExcept, Expansion.valid, chain_valid, *]

theorem stoppedChain_weight (face : FinalFace depth) : (stoppedChain face).weight = depth := by
  induction face <;> simp [stoppedChain, Expansion.weight, bitWeight, chain_weight, *] <;> omega

inductive RootEdge where
  | first | second | third | fourth

def InitialCycle.validExcept (cycle : InitialCycle depth) (root : RootEdge)
    (face : FinalFace depth) : Prop :=
  ((cycle.first.bit ^^ cycle.second.bit) ^^ (cycle.third.bit ^^ cycle.fourth.bit)) = true ∧
    match root with
    | .first => cycle.first.validExcept face ∧ cycle.second.valid ∧
        cycle.third.valid ∧ cycle.fourth.valid
    | .second => cycle.first.valid ∧ cycle.second.validExcept face ∧
        cycle.third.valid ∧ cycle.fourth.valid
    | .third => cycle.first.valid ∧ cycle.second.valid ∧
        cycle.third.validExcept face ∧ cycle.fourth.valid
    | .fourth => cycle.first.valid ∧ cycle.second.valid ∧
        cycle.third.valid ∧ cycle.fourth.validExcept face

/-- Omitting any final-stage face admits a mask one unit below the full optimum. -/
theorem exists_mask_with_face_omitted (root : RootEdge) (face : FinalFace depth) :
    ∃ cycle : InitialCycle depth, cycle.validExcept root face ∧ cycle.weight = depth := by
  let clear := chain depth false
  let active := stoppedChain face
  cases root
  · refine ⟨⟨active, clear, clear, clear⟩, ?_⟩
    simp [active, clear, InitialCycle.validExcept, InitialCycle.weight, chain_valid,
      chain_weight, stoppedChain_validExcept, stoppedChain_weight]
  · refine ⟨⟨clear, active, clear, clear⟩, ?_⟩
    simp [active, clear, InitialCycle.validExcept, InitialCycle.weight, chain_valid,
      chain_weight, stoppedChain_validExcept, stoppedChain_weight]
  · refine ⟨⟨clear, clear, active, clear⟩, ?_⟩
    simp [active, clear, InitialCycle.validExcept, InitialCycle.weight, chain_valid,
      chain_weight, stoppedChain_validExcept, stoppedChain_weight]
  · refine ⟨⟨clear, clear, clear, active⟩, ?_⟩
    simp [active, clear, InitialCycle.validExcept, InitialCycle.weight, chain_valid,
      chain_weight, stoppedChain_validExcept, stoppedChain_weight]

end Critical.AbstractSharpness
