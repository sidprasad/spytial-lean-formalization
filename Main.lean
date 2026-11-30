/-
# Spytial: Spatial Semantics
* A program is a finite set of qualified spytial constraints.
* Each constraint carries the YAML `hold:` qualifier, `always` or `never`.
* The denotation of a program is the set of well-formed realizations
  that satisfy those qualified constraints.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Std.Data.HashMap
namespace Spytial

--------------------------------------------------------------------------------
-- Atoms, Boxes, Realizations
--------------------------------------------------------------------------------

structure Atom where id : Nat
deriving BEq, DecidableEq, Hashable

/-- A Box has positive width and height by construction.
    This guarantees the smallest size available to any Box is > 0. -/
structure Box where
  x_tl : ℚ
  y_tl : ℚ
  width : ℚ
  height : ℚ
  width_pos : 0 < width
  height_pos : 0 < height
deriving Repr

structure GroupBoundary where
  x_tl : ℚ
  y_tl : ℚ
  x_br : ℚ
  y_br : ℚ
deriving Repr, DecidableEq

abbrev Realization := Atom → Option Box

/- primitive box relations -/

def aligned_h (b₁ b₂ : Box) : Prop := b₁.y_tl = b₂.y_tl
def aligned_v (b₁ b₂ : Box) : Prop := b₁.x_tl = b₂.x_tl
def leftOf    (b₁ b₂ : Box) : Prop := b₁.x_tl + b₁.width  < b₂.x_tl
def above     (b₁ b₂ : Box) : Prop := b₁.y_tl + b₁.height < b₂.y_tl
def contains (g : GroupBoundary) (b : Box) : Prop :=
  g.x_tl ≤ b.x_tl ∧ g.y_tl ≤ b.y_tl ∧
  b.x_tl + b.width ≤ g.x_br ∧ b.y_tl + b.height ≤ g.y_br


/- well-formed realizations  -/
def overlap (a b : Box) : Prop :=
  let h := a.x_tl < b.x_tl + b.width ∧ b.x_tl < a.x_tl + a.width
  let v := a.y_tl < b.y_tl + b.height ∧ b.y_tl < a.y_tl + a.height
  h ∧ v


/--
A realization is well-formed if:
* each box has positive dimensions,
* distinct atoms do not overlap,
* and distinct atoms map to distinct boxes.
-/
def well_formed (R : Realization) : Prop :=
  (∀ a b, R a = some b → 0 < b.width ∧ 0 < b.height) ∧
  (∀ a₁ a₂ b₁ b₂, a₁ ≠ a₂ → R a₁ = some b₁ → R a₂ = some b₂ → ¬ overlap b₁ b₂) ∧
  (∀ a₁ a₂ b, a₁ ≠ a₂ → R a₁ = some b → R a₂ ≠ some b)


/--
The universe of realizations we care about: those that are well-formed.
-/
def WF : Set Realization := { R | well_formed R }


/-- Angle step between `n` atoms on a circle. -/
noncomputable def angleStep (n : Nat) : ℝ := (2 * Real.pi) / n

--------------------------------------------------------------------------------
-- Selectors
--------------------------------------------------------------------------------
abbrev Selector₁ := Finset Atom
abbrev Selector₂ := Finset (Atom × Atom)

def first(p : Atom × Atom) : Atom := p.1
def firstOf(s : Selector₂) : Selector₁ := s.image first

def lift₁ (R : Realization) (S : Selector₁) (P : Box → Prop) : Prop :=
  ∀ {a}, a ∈ S → ∃ b, R a = some b ∧ P b

/- It turns a binary relation on boxes into a binary relation on atoms. -/
def lift₂ (R : Realization) (X : Selector₂) (P : Box → Box → Prop) : Prop :=
  ∀ {a b}, (a,b) ∈ X → ∃ ba bb, R a = some ba ∧ R b = some bb ∧ P ba bb

--------------------------------------------------------------------------------
-- Constraints
--------------------------------------------------------------------------------

inductive Direction
| above | below | left | right
| directlyAbove | directlyBelow | directlyLeft | directlyRight
deriving Repr, DecidableEq

inductive AlignDir | horizontal | vertical
deriving Repr, DecidableEq

inductive Rotation | clockwise | counterclockwise
deriving Repr, DecidableEq



/-- A strictly positive rational, used for size constraints to forbid
    sizes ≤ 0 by construction. -/
abbrev PosRat := {q : ℚ // 0 < q}

inductive Constraint where
| orientation : Selector₂ → Direction → Constraint
| align       : Selector₂ → AlignDir  → Constraint
| cyclic      : Selector₂ → Rotation  → Constraint
| group₁      : Selector₁ → Constraint
| group₂      : Selector₂ → (addEdge : Bool) → Constraint
| size        : (w h : PosRat) → Selector₁ → Constraint
| hideatom    : Selector₁ → Constraint
deriving DecidableEq

/-- The YAML `hold:` qualifier on a source constraint. -/
inductive HoldsMode where
  | always
  | never
deriving DecidableEq, Repr

/-- A source constraint with its `hold:` qualifier. -/
structure QualifiedConstraint where
  constraint : Constraint
  holds : HoldsMode := .always
deriving DecidableEq

--------------------------------------------------------------------------------
-- Constraint Satisfaction Rules
--------------------------------------------------------------------------------


def sat_size (R : Realization) (w h : PosRat) (S : Selector₁) : Prop :=
  lift₁ R S (fun b => b.width = w.val ∧ b.height = h.val)

def sat_hide (R : Realization) (S : Selector₁) : Prop :=
  ∀ a ∈ S, R a = none

def sat_orientation (R : Realization) : Selector₂ → Direction → Prop
| X, .left            => lift₂ R X (fun b₁ b₂ => leftOf b₂ b₁)
| X, .right           => lift₂ R X leftOf
| X, .above           => lift₂ R X (fun b₁ b₂ => above b₂ b₁)
| X, .below           => lift₂ R X above
| X, .directlyLeft    => lift₂ R X (fun b₁ b₂ => leftOf b₂ b₁ ∧ aligned_h b₁ b₂)
| X, .directlyRight   => lift₂ R X (fun b₁ b₂ => leftOf b₁ b₂ ∧ aligned_h b₁ b₂)
| X, .directlyAbove   => lift₂ R X (fun b₁ b₂ => above b₂ b₁ ∧ aligned_v b₁ b₂)
| X, .directlyBelow   => lift₂ R X (fun b₁ b₂ => above b₁ b₂ ∧ aligned_v b₁ b₂)

def sat_align (R : Realization) : Selector₂ → AlignDir → Prop
| X, .horizontal => lift₂ R X aligned_h
| X, .vertical   => lift₂ R X aligned_v

--------------------------
-- Groups
--------------------------

/-- Unary grouping core (GRP1): the tightest boundary containing exactly
    the selected atoms' boxes.

   Minimality bit commented out:
    Each edge of `g` is flush with some box,
    ensuring `g` is the smallest such rectangle. -/
def sat_group₁_core (R : Realization) (S : Selector₁) : Prop :=
  ∃ g : GroupBoundary,
    (∀ a, ((∃ b, R a = some b ∧ contains g b) ↔ a ∈ S))
    -- ∧
    -- (S.Nonempty →
    --   (∃ a ∈ S, ∃ b, R a = some b ∧ g.x_tl = b.x_tl) ∧
    --   (∃ a ∈ S, ∃ b, R a = some b ∧ g.y_tl = b.y_tl) ∧
    --   (∃ a ∈ S, ∃ b, R a = some b ∧ g.x_br = b.x_tl + b.width) ∧
    --   (∃ a ∈ S, ∃ b, R a = some b ∧ g.y_br = b.y_tl + b.height))



/-- Binary grouping core (GRP2): one boundary per key `a` contains exactly the boxes of pairs `(a,b) ∈ X`. -/
def sat_group₂_core (R : Realization) (X : Selector₂) : Prop :=
  ∃ fam : Atom → GroupBoundary,
    ∀ a ∈ firstOf X,
      ∀ b, ((∃ bb, R b = some bb ∧ contains (fam a) bb) ↔ (a,b) ∈ X)

---- Cyclic -------


/-- Successor list from a binary selector (adjacency). -/
noncomputable def nextMap (X : Selector₂) : Atom → List Atom :=
  let m : Std.HashMap Atom (List Atom) :=
    X.toList.foldl (fun acc (a,b) => acc.insert a (b :: acc.getD a [])) {}
  fun a => m.getD a []

/-- Follow simple directed paths from `start`. A path ends at a sink or before revisiting an
    atom. Its length is bounded by the number of distinct atoms in `univ`. -/
def simplePathsFrom (start : Atom) (succ : Atom → List Atom) (univ : Finset Atom) :
  List (List Atom) :=
  let rec dfs (cur : Atom) (vis : List Atom) : Nat → List (List Atom)
    | 0 => [vis.reverse]
    | fuel + 1 =>
      if vis.contains cur then [vis.reverse]
      else match succ cur with
        | [] => [(cur :: vis).reverse]
        | neighbors => neighbors.flatMap (fun n => dfs n (cur :: vis) fuel)
  dfs start [] univ.card

-- The chain 0 → 1 → 2 includes the last atom even though it has no successor.
example :
    let path : List Atom := [⟨0⟩, ⟨1⟩, ⟨2⟩]
    let succ := fun a : Atom => if a.id < 2 then [⟨a.id + 1⟩] else []
    simplePathsFrom ⟨0⟩ succ path.toFinset = [path] := by decide +kernel

/-- Boolean version for filtering. -/
def contigSubpathB (X Y : List Atom) : Bool :=
  X.length < Y.length &&
  (List.range (Y.length - X.length + 1)).any (fun j => X == (Y.drop j).take X.length)

/-- Enumerate simple paths and retain only the maximal ones w.r.t contiguous-subpath subsumption. -/
noncomputable def maximalSimplePaths (X : Selector₂) : List (List Atom) :=
  let succ  := nextMap X
  let nodes := ((X.toList.map Prod.fst) ++ (X.toList.map Prod.snd)).toFinset
  let all   := nodes.toList.flatMap (fun s => simplePathsFrom s succ nodes)
  let maxes := all.filter (fun p => !all.any (fun q => contigSubpathB p q))
  maxes

/-- Index i of list L, with proof that `i < L.length`. -/
def nth! (L : List α) (i : Nat) (h : i < L.length) : α := by
  exact L.get ⟨i, h⟩

/-- hrel and vrel as existence of visible boxes satisfying the induced relations at offset k. -/
def hrel (R : Realization) (L : List Atom) (i j k : Nat) (hi : i < L.length) (hj : j < L.length) : Prop :=
  ∃ bi bj,
    R (nth! L i hi) = some bi ∧ R (nth! L j hj) = some bj ∧
    let n   := L.length
    let st  := angleStep n
    let θi  := (i + k) * st
    let θj  := (j + k) * st
    if Real.cos θi = Real.cos θj then
      aligned_v bi bj
    else if Real.cos θi < Real.cos θj then
      leftOf bi bj
    else
      leftOf bj bi

def vrel (R : Realization) (L : List Atom) (i j k : Nat) (hi : i < L.length) (hj : j < L.length) : Prop :=
  ∃ bi bj,
    R (nth! L i hi) = some bi ∧ R (nth! L j hj) = some bj ∧
    let n   := L.length
    let st  := angleStep n
    let θi  := (i + k) * st
    let θj  := (j + k) * st
    if Real.sin θi = Real.sin θj then
      aligned_h bi bj
    else if Real.sin θi < Real.sin θj then
      above bi bj
    else
      above bj bi

-- In a four-node clockwise cycle at rotation zero, a is on the right and b is at the bottom.
example (R : Realization) (a b c d : Atom) :
    vrel R [a, b, c, d] 0 1 0 (by norm_num) (by norm_num) ↔
      ∃ ba bb, R a = some ba ∧ R b = some bb ∧ above ba bb := by
  have step : angleStep 4 = Real.pi / 2 := by unfold angleStep; push_cast; ring
  norm_num [vrel, nth!, step, Real.sin_pi_div_two]

/-- For a given list L and offset k, all pairwise induced h/v relations hold. -/
def allPairs_ok (R : Realization) (L : List Atom) (k : Nat) : Prop :=
  let n := L.length
  2 ≤ n ∧
  ∀ i j (hij : i < j) (hjn : j < n),
    hrel R L i j k (Nat.lt_trans hij hjn) hjn ∧
    vrel R L i j k (Nat.lt_trans hij hjn) hjn

/-- Clockwise cyclic satisfaction over maximal lists. -/
noncomputable def sat_cyclic_cw (R : Realization) (X : Selector₂) : Prop :=
  ∀ L ∈ maximalSimplePaths X,
    2 < L.length → ∃ k, k < L.length ∧ allPairs_ok R L k

/-- Counterclockwise: reuse clockwise on reversed lists. -/
noncomputable def sat_cyclic_ccw (R : Realization) (X : Selector₂) : Prop :=
  ∀ L ∈ maximalSimplePaths X,
    let L' := L.reverse
    2 < L'.length → ∃ k, k < L'.length ∧ allPairs_ok R L' k


/-- Unified API as in your constraint syntax. -/
noncomputable def sat_cyclic (R : Realization) (X : Selector₂) (rot : Rotation) : Prop :=
  match rot with
  | .clockwise        => sat_cyclic_cw  R X
  | .counterclockwise => sat_cyclic_ccw R X

--------------------------------------------------------------------------------
-- Satisfaction Predicates
--------------------------------------------------------------------------------

/-- Per-constraint satisfaction predicate (positive / `hold: always`). -/
def modelsC (R : Realization) : Constraint → Prop
| .orientation X d => sat_orientation      R X d
| .align       X a => sat_align       R X a
| .size  w h   S   => sat_size        R w h S
| .hideatom    S   => sat_hide        R S
| .group₁      S   => sat_group₁_core R S
| .group₂      X _ => sat_group₂_core R X
| .cyclic      X r => sat_cyclic      R X r

/-- With `hold: never`, each eligible path must fail the cyclic constraint at every rotation. -/
noncomputable def sat_never_cyclic (R : Realization) (X : Selector₂)
    (rot : Rotation) : Prop :=
  match rot with
  | .clockwise =>
      ∀ L ∈ maximalSimplePaths X, 2 < L.length →
        ∀ k, k < L.length → ¬ allPairs_ok R L k
  | .counterclockwise =>
      ∀ L ∈ maximalSimplePaths X, 2 < L.reverse.length →
        ∀ k, k < L.reverse.length → ¬ allPairs_ok R L.reverse k

/-- Negated constraint satisfaction (`hold: never`).

    For `orientation` and `align`, no selected pair may satisfy the positive constraint.
    For `cyclic`, no eligible maximal path may satisfy it at any rotation.
    For instance, unequal top edges suffice for a pair of visible boxes to satisfy
    `never` horizontal alignment. The diagram-element constraints in Counterfactuals
    require one box to be above the other; this implies unequal top edges.

    For the other constraints, `never` is the logical negation. -/
def modelsNegC (R : Realization) : Constraint → Prop
| .orientation X d => ∀ p ∈ X, ¬ sat_orientation R {p} d
| .align X a       => ∀ p ∈ X, ¬ sat_align R {p} a
| .cyclic X r      => sat_never_cyclic R X r
| c                => ¬ modelsC R c

/--
Satisfaction for qualified constraints.  Dispatches to `modelsC` or
`modelsNegC` based on the `HoldsMode`.
-/
def modelsQC (R : Realization) : QualifiedConstraint → Prop
| ⟨c, .always⟩ => modelsC R c
| ⟨c, .never⟩  => modelsNegC R c

@[simp] lemma modelsQC_always (R : Realization) (c : Constraint) :
  modelsQC R ⟨c, .always⟩ ↔ modelsC R c := by
  rfl

@[simp] lemma modelsQC_never (R : Realization) (c : Constraint) :
  modelsQC R ⟨c, .never⟩ ↔ modelsNegC R c := by
  rfl


--------- Semantics ---------

/--
 From a spatial perspective, the semantics of a program (set of qualified
 constraints) is the set of well-formed realizations that satisfy all of them.

 Program composition is set union,
 and a realization satisfies a program if it satisfies each qualified constraint.
-/

abbrev Program := Finset QualifiedConstraint

def compose (P Q : Program) : Program := P ∪ Q


/-- Program satisfaction: a realization models a program iff it satisfies
    every qualified constraint in the program. -/
def modelsP (R : Realization) (P : Program) : Prop :=
  ∀ c ∈ P, modelsQC R c

--------------------------------------------------------------------------------
-- Denotational Semantics
--------------------------------------------------------------------------------


/--
The denotation of a *program* is the set of realizations
that satisfy all qualified constraints in the program,
and are well-formed.
-/
def denotes (P : Program) : Set Realization :=
  { R | R ∈ WF ∧ modelsP R P }

notation "⟦" P "⟧" => denotes P

theorem denotes_empty : ⟦∅⟧ = WF := by
  ext R; simp [denotes, modelsP]



--------------------------------------------------------------------------------
-- Key Meta Theorems
--------------------------------------------------------------------------------


/-- Adding a qualified constraint refines the denotation (shrinks the set).
    Singleton case of `antimonotonicity`. -/
lemma refinement (P : Program) (C : QualifiedConstraint) :
  denotes (P ∪ {C}) ⊆ ⟦P⟧ := by
  intro R ⟨hWF, hSat⟩
  exact ⟨hWF, fun c hc => hSat c (Finset.mem_union_left {C} hc)⟩


/--
**Antimonotonicity.** More constraints ⟹ smaller denotation.
The denotation map is contravariant: `P ⊆ Q → ⟦Q⟧ ⊆ ⟦P⟧`.
-/
theorem antimonotonicity {P Q : Program} (hPQ : P ⊆ Q) : (denotes Q) ⊆ (denotes P) := by
  intro R ⟨hWF, hSat⟩
  exact ⟨hWF, fun c hc => hSat c (hPQ hc)⟩


/--
The denotation of an unsatisfiable program is empty.
-/
lemma unsat_empty {P : Program} (hUnsat : ∀ R ∈ WF, ¬ modelsP R P) :
  denotes P = ∅ := by
  ext R
  simp only [denotes, modelsP, Set.mem_setOf, Set.mem_empty_iff_false, iff_false]
  intro ⟨hWF, hSat⟩
  exact hUnsat R hWF hSat

lemma empty_unsat {P : Program} (hEmpty : denotes P = ∅) :
  ∀ R ∈ WF, ¬ modelsP R P := by
  intro R hWF hSat
  have : R ∈ denotes P := by
    simp only [denotes, modelsP, Set.mem_setOf]
    exact ⟨hWF, hSat⟩
  rw [hEmpty] at this
  exact (Set.mem_empty_iff_false R).mp this

/-- A program is unsatisfiable iff its denotation is empty. -/
theorem unsat_iff_empty (P : Program) :
  denotes P = ∅ ↔ (∀ R ∈ WF, ¬ modelsP R P) := by
  constructor
  · exact empty_unsat
  · exact unsat_empty


--------------------------------------------------------------------------------
-- Denotation Set Difference
--------------------------------------------------------------------------------

/-- Set difference of denotations: realizations satisfying P but not Q. -/
def denoteDiff (P Q : Program) : Set Realization := denotes P \ denotes Q

lemma denoteDiff_sub (P Q : Program) : denoteDiff P Q ⊆ denotes P :=
  Set.diff_subset

lemma denoteDiff_union (P Q : Program) :
    denoteDiff P Q ∪ (denotes P ∩ denotes Q) = denotes P :=
  Set.diff_union_inter (denotes P) (denotes Q)

/-- The difference is empty iff ⟦P⟧ ⊆ ⟦Q⟧. -/
lemma denoteDiff_empty_iff (P Q : Program) :
    denoteDiff P Q = ∅ ↔ denotes P ⊆ denotes Q := by
  simp [denoteDiff, Set.diff_eq_empty]

/-- Adding constraints to P shrinks the difference. -/
lemma denoteDiff_antitone_left {P₁ P₂ : Program} (h : P₁ ⊆ P₂) (Q : Program) :
    denoteDiff P₂ Q ⊆ denoteDiff P₁ Q :=
  Set.diff_subset_diff_left (antimonotonicity h)

/-- Adding constraints to Q enlarges the difference (⟦Q⟧ shrinks,
    so less is subtracted). -/
lemma denoteDiff_antitone_right {Q₁ Q₂ : Program} (h : Q₁ ⊆ Q₂) (P : Program) :
    denoteDiff P Q₁ ⊆ denoteDiff P Q₂ :=
  Set.diff_subset_diff_right (antimonotonicity h)

/-- Composition (program union) equals the intersection of individual
    denotations. -/
theorem compose_eq_inter (P Q : Program) :
    denotes (compose P Q) = denotes P ∩ denotes Q := by
  ext R
  simp only [denotes, compose, modelsP, Set.mem_inter_iff, Set.mem_setOf]
  constructor
  · intro ⟨hWF, hSat⟩
    exact ⟨⟨hWF, fun c hc => hSat c (Finset.mem_union_left Q hc)⟩,
           ⟨hWF, fun c hc => hSat c (Finset.mem_union_right P hc)⟩⟩
  · intro ⟨⟨hWF, hSatP⟩, ⟨_, hSatQ⟩⟩
    exact ⟨hWF, fun c hc => by
      rcases Finset.mem_union.mp hc with h | h
      · exact hSatP c h
      · exact hSatQ c h⟩

--------------------------------------------------------------------------------
-- Selectors: a lifted relation holds on each element separately
--------------------------------------------------------------------------------

lemma lift₁_iff_singletons (R : Realization) (S : Selector₁)
    (Pr : Box → Prop) : lift₁ R S Pr ↔ ∀ a ∈ S, lift₁ R {a} Pr := by
  constructor
  · intro h a ha
    unfold lift₁
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact h ha
  · intro h
    unfold lift₁
    intro a ha
    exact h a ha (Finset.mem_singleton_self _)

lemma lift₂_iff_singletons (R : Realization) (X : Selector₂)
    (Pr : Box → Box → Prop) : lift₂ R X Pr ↔ ∀ p ∈ X, lift₂ R {p} Pr := by
  constructor
  · intro h p hp
    unfold lift₂
    intro a b hab
    rw [Finset.mem_singleton] at hab
    subst hab
    exact h hp
  · intro h
    unfold lift₂
    intro a b hab
    exact h (a, b) hab (Finset.mem_singleton_self _)

lemma sat_orientation_iff_singletons (R : Realization) (X : Selector₂)
    (d : Direction) :
    sat_orientation R X d ↔ ∀ p ∈ X, sat_orientation R {p} d := by
  cases d <;> exact lift₂_iff_singletons R X _

lemma sat_align_iff_singletons (R : Realization) (X : Selector₂)
    (a : AlignDir) : sat_align R X a ↔ ∀ p ∈ X, sat_align R {p} a := by
  cases a <;> exact lift₂_iff_singletons R X _

lemma sat_size_iff_singletons (R : Realization) (w h : PosRat)
    (S : Selector₁) : sat_size R w h S ↔ ∀ a ∈ S, sat_size R w h {a} :=
  lift₁_iff_singletons R S _

lemma sat_hide_iff_singletons (R : Realization) (S : Selector₁) :
    sat_hide R S ↔ ∀ a ∈ S, sat_hide R {a} := by
  simp [sat_hide]

--------------------------------------------------------------------------------
-- Negation: `never` against `always`
--------------------------------------------------------------------------------

/-- `never` is the logical negation of `always` for the constraint `c`.

    This is true for a constraint on one pair, and for `size`,
    `hideatom` and the group constraints. It is not true for
    `orientation` or `align` on a selector with more than one pair: when
    some pairs are in the relation and some are not, the constraint holds
    in no mode. -/
def PureNeg (c : Constraint) : Prop := ∀ R, modelsNegC R c ↔ ¬ modelsC R c

lemma pureNeg_orientation_singleton (p : Atom × Atom) (d : Direction) :
    PureNeg (.orientation {p} d) := fun R => by simp [modelsNegC, modelsC]

lemma pureNeg_align_singleton (p : Atom × Atom) (a : AlignDir) :
    PureNeg (.align {p} a) := fun R => by simp [modelsNegC, modelsC]

lemma pureNeg_size (w h : PosRat) (S : Selector₁) : PureNeg (.size w h S) :=
  fun _ => Iff.rfl

lemma pureNeg_hideatom (S : Selector₁) : PureNeg (.hideatom S) :=
  fun _ => Iff.rfl

lemma pureNeg_group₁ (S : Selector₁) : PureNeg (.group₁ S) := fun _ => Iff.rfl

lemma pureNeg_group₂ (X : Selector₂) (e : Bool) : PureNeg (.group₂ X e) :=
  fun _ => Iff.rfl

/-- Exhaustiveness: if `never` is the logical negation for `c`, each
    realization satisfies one mode. -/
theorem pure_neg_exhaustive (c : Constraint) (hc : PureNeg c)
    (R : Realization) : modelsC R c ∨ modelsNegC R c := by
  by_cases h : modelsC R c
  · exact Or.inl h
  · exact Or.inr ((hc R).mpr h)

/-- Exclusivity: if `never` is the logical negation for `c`, no
    realization satisfies the two modes. -/
theorem pure_neg_exclusive (c : Constraint) (hc : PureNeg c)
    (R : Realization) : ¬ (modelsC R c ∧ modelsNegC R c) :=
  fun ⟨hPos, hNeg⟩ => (hc R).mp hNeg hPos

/-- For a non-empty selector, no realization satisfies an orientation
    constraint in the two modes. -/
theorem orientation_exclusive {X : Selector₂} (d : Direction)
    (hNE : X.Nonempty) (R : Realization) :
    ¬ (modelsC R (.orientation X d) ∧ modelsNegC R (.orientation X d)) := by
  obtain ⟨p, hp⟩ := hNE
  exact fun ⟨hPos, hNeg⟩ =>
    hNeg p hp ((sat_orientation_iff_singletons R X d).mp hPos p hp)

/-- For a non-empty selector, no realization satisfies an alignment
    constraint in the two modes. -/
theorem align_exclusive {X : Selector₂} (a : AlignDir)
    (hNE : X.Nonempty) (R : Realization) :
    ¬ (modelsC R (.align X a) ∧ modelsNegC R (.align X a)) := by
  obtain ⟨p, hp⟩ := hNE
  exact fun ⟨hPos, hNeg⟩ =>
    hNeg p hp ((sat_align_iff_singletons R X a).mp hPos p hp)

/-- A program with `holds: always` and `holds: never` for the same
    constraint is unsatisfiable, if the two modes exclude each other. -/
theorem always_never_unsat (P : Program) (c : Constraint)
    (hEx : ∀ R, ¬ (modelsC R c ∧ modelsNegC R c))
    (hA : ⟨c, .always⟩ ∈ P) (hN : ⟨c, .never⟩ ∈ P) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R _ hSat
  exact hEx R ⟨hSat _ hA, hSat _ hN⟩

/-- An orientation constraint on a non-empty selector, in the two modes,
    is unsatisfiable. -/
lemma orientation_always_never_unsat (P : Program) (X : Selector₂)
    (d : Direction) (hNE : X.Nonempty)
    (hA : ⟨.orientation X d, .always⟩ ∈ P)
    (hN : ⟨.orientation X d, .never⟩ ∈ P) :
    denotes P = ∅ :=
  always_never_unsat P (.orientation X d) (orientation_exclusive d hNE) hA hN

--------------------------------------------------------------------------------
-- Set Difference Decomposition
--------------------------------------------------------------------------------

/-- Finset-level program difference: ⟦P \ Q⟧ ⊇ ⟦P⟧.
    Removing constraints from P weakens the program. -/
lemma denotes_sdiff_supset (P Q : Program) : denotes P ⊆ denotes (P \ Q) :=
  antimonotonicity Finset.sdiff_subset

/-- The denotation set-difference is contained in the program-difference
    denotation: ⟦P⟧ \ ⟦Q⟧ ⊆ ⟦P \ Q⟧. -/
lemma denoteDiff_sub_sdiff (P Q : Program) : denoteDiff P Q ⊆ denotes (P \ Q) :=
  Set.diff_subset.trans (denotes_sdiff_supset P Q)

/-- Flip the holds mode of a qualified constraint.
    `always ↔ never` — used to express "violates q" as "satisfies flipMode q". -/
def flipMode : QualifiedConstraint → QualifiedConstraint
| ⟨c, .always⟩ => ⟨c, .never⟩
| ⟨c, .never⟩  => ⟨c, .always⟩

/-- Flipping the mode negates satisfaction, if `never` is the logical
    negation for the constraint. -/
lemma flipMode_neg (q : QualifiedConstraint) (hq : PureNeg q.constraint)
    (R : Realization) :
    modelsQC R (flipMode q) ↔ ¬ modelsQC R q := by
  rcases q with ⟨c, (_ | _)⟩
  · exact hq R
  · exact ⟨fun h hN => (hq R).mp hN h,
           fun h => by by_contra hC; exact h ((hq R).mpr hC)⟩

/-- **Set difference decomposition.**

    ⟦P⟧ \ ⟦Q⟧ = ⋃ q ∈ Q, ⟦P ∪ {flipMode q}⟧

    Each summand adds the negation of one specific constraint from Q.
    This shows that the denotation algebra is closed under set difference
    up to finite union (which programs cannot express internally, since
    programs are conjunctive).

    The constraints of `Q` must have `never` as their logical negation
    (`PureNeg`). This is true when each orientation and alignment
    constraint of `Q` is on one pair. -/
theorem denoteDiff_decompose (P Q : Program)
    (hQ : ∀ q ∈ Q, PureNeg q.constraint) :
    denoteDiff P Q = ⋃ q ∈ Q, denotes (P ∪ {flipMode q}) := by
  ext R
  simp only [denoteDiff, Set.mem_diff, Set.mem_iUnion₂]
  constructor
  · -- Forward: R ∈ ⟦P⟧ ∧ R ∉ ⟦Q⟧ → ∃ q ∈ Q, R ∈ ⟦P ∪ {flipMode q}⟧
    intro ⟨hRP, hRQ⟩
    have hWF : R ∈ WF := hRP.1
    have hNMQ : ¬ modelsP R Q := fun h => hRQ ⟨hWF, h⟩
    simp only [modelsP] at hNMQ; push_neg at hNMQ
    obtain ⟨q, hqQ, hNeg⟩ := hNMQ
    refine ⟨q, hqQ, hWF, fun c hc => ?_⟩
    rcases Finset.mem_union.mp hc with hP | hF
    · exact hRP.2 c hP
    · rw [Finset.mem_singleton.mp hF]
      exact (flipMode_neg q (hQ q hqQ) R).mpr hNeg
  · -- Reverse: ∃ q ∈ Q, R ∈ ⟦P ∪ {flipMode q}⟧ → R ∈ ⟦P⟧ ∧ R ∉ ⟦Q⟧
    intro ⟨q, hqQ, hWF, hSat⟩
    refine ⟨⟨hWF, fun c hc => hSat c (Finset.mem_union_left _ hc)⟩, ?_⟩
    intro ⟨_, hMQ⟩
    have hFlip := hSat (flipMode q) (Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl))
    rw [flipMode_neg q (hQ q hqQ) R] at hFlip
    exact hFlip (hMQ q hqQ)

/-- **Under-approximation of set difference.** For any q ∈ Q,
    ⟦P ∪ {flipMode q}⟧ ⊆ ⟦P⟧ \ ⟦Q⟧.
    If R satisfies flip(q), it violates q, so `modelsP R Q` fails.
    -/
lemma denoteDiff_approx (P Q : Program) (q : QualifiedConstraint)
    (hq : q ∈ Q) (hPure : PureNeg q.constraint) :
    denotes (P ∪ {flipMode q}) ⊆ denoteDiff P Q := by
  intro R hR
  refine ⟨antimonotonicity Finset.subset_union_left hR, ?_⟩
  intro ⟨_, hSatQ⟩
  obtain ⟨_, hSatPF⟩ := hR
  have hFlip := hSatPF (flipMode q) (Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl))
  exact ((flipMode_neg q hPure R).mp hFlip) (hSatQ q hq)

/-- **Existence of a program under-approximating set difference.**
    For any programs P and Q with q ∈ Q, there exists a program M whose
    denotation is contained in ⟦P⟧ \ ⟦Q⟧. Direct corollary of
    `denoteDiff_approx`. -/
lemma denoteDiff_witness (P Q : Program)
    (q : QualifiedConstraint) (hq : q ∈ Q) (hPure : PureNeg q.constraint) :
    ∃ M : Program, denotes M ⊆ denoteDiff P Q :=
  ⟨P ∪ {flipMode q}, denoteDiff_approx P Q q hq hPure⟩


--------------------------------------------------------------------------------
-- Program Equivalence & Algebraic Structure
--------------------------------------------------------------------------------

/-- Semantic program equivalence: two programs are equivalent iff they
    have the same denotation. -/
def prog_equiv (P Q : Program) : Prop := denotes P = denotes Q

infix:50 " ≃ₚ " => prog_equiv

/-- Denotation is always within the well-formed universe. -/
theorem denotes_sub_WF (P : Program) : denotes P ⊆ WF := by
  intro R hR; exact hR.1

/-- Program equivalence is reflexive. -/
lemma prog_equiv_refl (P : Program) : P ≃ₚ P := rfl

/-- Program equivalence is symmetric. -/
lemma prog_equiv_symm {P Q : Program} (h : P ≃ₚ Q) : Q ≃ₚ P := h.symm

/-- Program equivalence is transitive. -/
lemma prog_equiv_trans {P Q R : Program} (h₁ : P ≃ₚ Q) (h₂ : Q ≃ₚ R) : P ≃ₚ R :=
  h₁.trans h₂

/-- **Composition is commutative** (up to semantic equivalence). -/
theorem compose_comm (P Q : Program) : compose P Q ≃ₚ compose Q P := by
  simp [prog_equiv, compose_eq_inter, Set.inter_comm]

/-- **Composition is associative** (up to semantic equivalence). -/
theorem compose_assoc (P Q R : Program) :
    compose (compose P Q) R ≃ₚ compose P (compose Q R) := by
  simp [prog_equiv, compose_eq_inter, Set.inter_assoc]

/-- **Composition is idempotent**: composing a program with itself changes nothing. -/
theorem compose_idem (P : Program) : compose P P ≃ₚ P := by
  simp [prog_equiv, compose_eq_inter, Set.inter_self]

/-- **Empty program is a left identity** for composition. -/
theorem compose_empty_left (P : Program) : compose ∅ P ≃ₚ P := by
  unfold prog_equiv
  rw [compose_eq_inter, denotes_empty]
  exact Set.inter_eq_right.mpr (denotes_sub_WF P)

/-- **Empty program is a right identity** for composition. -/
theorem compose_empty_right (P : Program) : compose P ∅ ≃ₚ P := by
  simp only [prog_equiv, compose_eq_inter, denotes_empty]
  exact Set.inter_eq_left.mpr (denotes_sub_WF P)

/-- **Congruence**: program equivalence is preserved under composition. -/
theorem compose_congr {P₁ P₂ Q₁ Q₂ : Program}
    (hP : P₁ ≃ₚ P₂) (hQ : Q₁ ≃ₚ Q₂) :
    compose P₁ Q₁ ≃ₚ compose P₂ Q₂ := by
  unfold prog_equiv at *
  simp only [compose_eq_inter, hP, hQ]

--------------------------------------------------------------------------------
-- Observational Equivalence & Full Abstraction
--------------------------------------------------------------------------------

/-- Observational equivalence: two programs are observationally equivalent
    iff no composition context can distinguish them. -/
def obs_equiv (P Q : Program) : Prop :=
  ∀ C : Program, denotes (compose C P) = denotes (compose C Q)

infix:50 " ≈ₒ " => obs_equiv

/-- Denotational equivalence implies observational equivalence. -/
theorem prog_equiv_imp_obs_equiv {P Q : Program} (h : P ≃ₚ Q) : P ≈ₒ Q :=
  fun C => compose_congr (prog_equiv_refl C) h

/-- Observational equivalence implies denotational equivalence.
    Witnessed by the empty context. -/
theorem obs_equiv_imp_prog_equiv {P Q : Program} (h : P ≈ₒ Q) : P ≃ₚ Q := by
  have h₀ := h ∅
  simp only [compose_eq_inter, denotes_empty] at h₀
  rw [Set.inter_eq_right.mpr (denotes_sub_WF P),
      Set.inter_eq_right.mpr (denotes_sub_WF Q)] at h₀
  exact h₀

/-- **Full abstraction**: observational equivalence coincides with
    denotational equivalence. The spatial constraint algebra is
    fully abstract with respect to composition contexts. -/
theorem full_abstraction (P Q : Program) : P ≃ₚ Q ↔ P ≈ₒ Q :=
  ⟨prog_equiv_imp_obs_equiv, obs_equiv_imp_prog_equiv⟩

--------------------------------------------------------------------------------
-- Semantic Entailment
--------------------------------------------------------------------------------

/-- Semantic entailment: program P entails qualified constraint q
    iff every realization in ⟦P⟧ satisfies q. -/
def entails (P : Program) (q : QualifiedConstraint) : Prop :=
  ∀ R ∈ denotes P, modelsQC R q

/-- Entailment is equivalent to denotation inclusion. -/
theorem entails_iff_subset (P : Program) (q : QualifiedConstraint) :
    entails P q ↔ denotes P ⊆ denotes {q} := by
  constructor
  · intro hE R hR
    refine ⟨hR.1, fun c hc => ?_⟩
    rw [Finset.mem_singleton.mp hc]
    exact hE R hR
  · intro hS R hR
    have := hS hR
    exact this.2 q (Finset.mem_singleton.mpr rfl)

/-- **Redundancy**: adding an already-entailed constraint is a no-op. -/
theorem constraint_redundant (P : Program) (q : QualifiedConstraint)
    (hE : entails P q) : P ≃ₚ (P ∪ {q}) := by
  ext R
  simp only [denotes, modelsP, Set.mem_setOf]
  constructor
  · intro ⟨hWF, hSat⟩
    refine ⟨hWF, fun c hc => ?_⟩
    rcases Finset.mem_union.mp hc with h | h
    · exact hSat c h
    · rw [Finset.mem_singleton.mp h]
      exact hE R ⟨hWF, hSat⟩
  · intro ⟨hWF, hSat⟩
    exact ⟨hWF, fun c hc => hSat c (Finset.mem_union_left _ hc)⟩

--------------------------------------------------------------------------------
-- Atom Footprint
--------------------------------------------------------------------------------

/-- Extract the set of atoms mentioned by a constraint. -/
def atoms_of_constraint : Constraint → Finset Atom
| .orientation X _  => X.image Prod.fst ∪ X.image Prod.snd
| .align       X _  => X.image Prod.fst ∪ X.image Prod.snd
| .cyclic      X _  => X.image Prod.fst ∪ X.image Prod.snd
| .group₁      S    => S
| .group₂      X _  => X.image Prod.fst ∪ X.image Prod.snd
| .size    _ _  S   => S
| .hideatom    S    => S

/-- Atoms mentioned by a program. -/
def atoms_of_program (P : Program) : Finset Atom :=
  P.biUnion (fun qc => atoms_of_constraint qc.constraint)

--------------------------------------------------------------------------------
-- Cyclic Constraint Properties
--------------------------------------------------------------------------------

/-- CW/CCW duality: counterclockwise satisfaction is clockwise satisfaction
    on the reversed list. This is definitional but stated explicitly for
    reference. -/
lemma cyclic_ccw_eq_cw_reverse (R : Realization) (X : Selector₂) :
    sat_cyclic_ccw R X =
      (∀ L ∈ maximalSimplePaths X,
        2 < L.reverse.length → ∃ k, k < L.reverse.length ∧ allPairs_ok R L.reverse k) :=
  rfl

/-- `leftOf` is asymmetric for boxes with non-negative widths:
    if b₁ is left of b₂, then b₂ cannot be left of b₁. -/
lemma leftOf_asymm {b₁ b₂ : Box} (hw₁ : 0 ≤ b₁.width) (hw₂ : 0 ≤ b₂.width)
    (h : leftOf b₁ b₂) : ¬ leftOf b₂ b₁ := by
  intro h'
  unfold leftOf at h h'
  linarith

/-- `above` is asymmetric for boxes with non-negative heights. -/
lemma above_asymm {b₁ b₂ : Box} (hh₁ : 0 ≤ b₁.height) (hh₂ : 0 ≤ b₂.height)
    (h : above b₁ b₂) : ¬ above b₂ b₁ := by
  intro h'
  unfold above at h h'
  linarith

/-- For n ≥ 3, the angles `k · angleStep n` and `(n-1+k) · angleStep n` cannot
    have both equal cosine and equal sine. This is because their difference
    `(n-1) · (2π/n) = 2π(1 - 1/n)` is not a multiple of 2π for n ≥ 3,
    so the two points on the unit circle are distinct. -/
lemma angle_pair_not_both_eq (n : ℕ) (hn : 2 < n) (k : ℕ) :
    ¬ (Real.cos (k * angleStep n) = Real.cos ((↑(n - 1) + k) * angleStep n) ∧
       Real.sin (k * angleStep n) = Real.sin ((↑(n - 1) + k) * angleStep n)) := by
  intro ⟨hc, hs⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have step_def : angleStep n = 2 * Real.pi / n := rfl
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  rw [Real.cos_eq_cos_iff] at hc
  -- Helper: derive (n-1) = m*n (ℤ) from (n-1)*step = 2mπ, then show impossible
  have derive_impossible : ∀ (m : ℤ),
      (↑(n - 1) : ℝ) * angleStep n = 2 * ↑m * Real.pi → False := by
    intro m h1
    -- angleStep n = 2π/n, so (n-1) * (2π/n) = 2mπ
    -- ⟹ (n-1) * 2π = 2mπ * n ⟹ (n-1) = m * n
    have hst : angleStep n * ↑n = 2 * Real.pi := by
      unfold angleStep; field_simp
    -- Multiply h1 by n
    have h2 : (↑(n - 1) : ℝ) * (2 * Real.pi) = 2 * ↑m * Real.pi * ↑n := by
      calc (↑(n - 1) : ℝ) * (2 * Real.pi)
          = ↑(n - 1) * (angleStep n * ↑n) := by rw [hst]
        _ = (↑(n - 1) * angleStep n) * ↑n := by ring
        _ = (2 * ↑m * Real.pi) * ↑n := by rw [h1]
        _ = 2 * ↑m * Real.pi * ↑n := by ring
    have h3 : (↑(n - 1) : ℝ) = ↑m * ↑n := by nlinarith [Real.pi_pos]
    -- (n-1 : ℕ) = n - 1 since n ≥ 3
    have hcast : (↑(n - 1 : ℕ) : ℝ) = (↑n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast] at h3
    -- h3 : (↑n : ℝ) - 1 = ↑m * ↑n → n - 1 = m * n in ℤ
    have h4 : (n : ℤ) - 1 = m * ↑n := by
      have : ((n : ℤ) : ℝ) - 1 = (m : ℝ) * (n : ℝ) := h3
      exact_mod_cast this
    -- m * n = n - 1 with n ≥ 3: impossible since 0 < n-1 < n
    -- m = 0 → n - 1 = 0 → n = 1, but n ≥ 3
    -- m ≥ 1 → m * n ≥ n > n - 1
    -- m ≤ -1 → m * n ≤ -n < 0 ≤ n - 1
    have hn_int : (3 : ℤ) ≤ ↑n := by exact_mod_cast hn
    rcases le_or_lt m 0 with hm | hm
    · rcases eq_or_lt_of_le hm with rfl | hm'
      · simp at h4; omega
      · have : m * (n : ℤ) ≤ -↑n := by nlinarith
        omega
    · have : m * (n : ℤ) ≥ ↑n := by nlinarith
      omega
  obtain ⟨m, hm | hm⟩ := hc
  · -- Case: (n-1+k)*step = 2mπ + k*step → (n-1)*step = 2mπ
    exact derive_impossible m (by linarith)
  · -- Case: (n-1+k)*step = 2mπ - k*step
    rw [Real.sin_eq_sin_iff] at hs
    obtain ⟨m', hm' | hm'⟩ := hs
    · -- sin case 1: y = 2m'π + x → (n-1)*step = 2m'π
      exact derive_impossible m' (by linarith)
    · -- sin case 2: y = (2m'+1)π - x → x + y = (2m'+1)π
      -- cos case 2: x + y = 2mπ → 2mπ = (2m'+1)π → 2m = 2m'+1 (impossible)
      have hsum1 : (↑k * angleStep n + (↑(n - 1) + ↑k) * angleStep n) =
          2 * ↑m * Real.pi := by linarith
      have hsum2 : (↑k * angleStep n + (↑(n - 1) + ↑k) * angleStep n) =
          (2 * ↑m' + 1) * Real.pi := by linarith
      have : (2 * ↑m : ℝ) * Real.pi = (2 * ↑m' + 1) * Real.pi := by linarith
      have : (2 * ↑m : ℝ) = 2 * ↑m' + 1 := by
        exact mul_right_cancel₀ (ne_of_gt Real.pi_pos) this
      have : (2 * m : ℤ) = 2 * m' + 1 := by exact_mod_cast this
      omega

--------------------------------------------------------------------------------
-- Opposite Orientation Contradiction
--------------------------------------------------------------------------------

/-- `leftOf` is irreflexive for boxes with positive width. -/
lemma leftOf_irrefl {b : Box} (hw : 0 < b.width) : ¬ leftOf b b := by
  intro h; unfold leftOf at h; linarith

/-- Two opposite orientation constraints on the same nonempty selector
    are contradictory. E.g., requiring atoms to be both left and right
    of each other simultaneously is unsatisfiable. -/
theorem opposite_orientation_unsat (P : Program) (X : Selector₂)
    (hA : ⟨.orientation X .left, .always⟩ ∈ P)
    (hB : ⟨.orientation X .right, .always⟩ ∈ P)
    (hNE : X.Nonempty) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R hWF hSat
  -- Extract the satisfaction predicates (modelsC level)
  have hL : modelsC R (.orientation X .left) := hSat _ hA
  have hR : modelsC R (.orientation X .right) := hSat _ hB
  -- Unfold to lift₂
  simp only [modelsC, sat_orientation] at hL hR
  obtain ⟨⟨a, b⟩, hab⟩ := hNE
  obtain ⟨ba, bb, hba, hbb, hLeft⟩ := hL hab
  obtain ⟨ba', bb', hba', hbb', hRight⟩ := hR hab
  rw [hba] at hba'; cases hba'
  rw [hbb] at hbb'; cases hbb'
  have hWFR := hWF
  simp only [WF, Set.mem_setOf, well_formed] at hWFR
  obtain ⟨hPos, _, _⟩ := hWFR
  obtain ⟨hw_a, _⟩ := hPos a ba hba
  obtain ⟨hw_b, _⟩ := hPos b bb hbb
  exact leftOf_asymm (le_of_lt hw_b) (le_of_lt hw_a) hLeft hRight

/-- Above/below contradiction: requiring atoms to be both above and below
    each other simultaneously is unsatisfiable. -/
theorem opposite_vertical_unsat (P : Program) (X : Selector₂)
    (hA : ⟨.orientation X .above, .always⟩ ∈ P)
    (hB : ⟨.orientation X .below, .always⟩ ∈ P)
    (hNE : X.Nonempty) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R hWF hSat
  have hAbove : modelsC R (.orientation X .above) := hSat _ hA
  have hBelow : modelsC R (.orientation X .below) := hSat _ hB
  simp only [modelsC, sat_orientation] at hAbove hBelow
  obtain ⟨⟨a, b⟩, hab⟩ := hNE
  obtain ⟨ba, bb, hba, hbb, hAb⟩ := hAbove hab
  obtain ⟨ba', bb', hba', hbb', hBe⟩ := hBelow hab
  rw [hba] at hba'; cases hba'
  rw [hbb] at hbb'; cases hbb'
  have hWFR := hWF
  simp only [WF, Set.mem_setOf, well_formed] at hWFR
  obtain ⟨hPos, _, _⟩ := hWFR
  obtain ⟨_, hh_a⟩ := hPos a ba hba
  obtain ⟨_, hh_b⟩ := hPos b bb hbb
  exact above_asymm (le_of_lt hh_b) (le_of_lt hh_a) hAb hBe

--------------------------------------------------------------------------------
-- Hiding an atom that another constraint selects
--------------------------------------------------------------------------------

/-- A selector of `lift₁` only holds if every selected atom is drawn. -/
lemma lift₁_visible {R : Realization} {S : Selector₁} {P : Box → Prop}
    (h : lift₁ R S P) {a : Atom} (ha : a ∈ S) : ∃ b, R a = some b :=
  let ⟨b, hb, _⟩ := h ha
  ⟨b, hb⟩

/-- `lift₂` only holds if both atoms of every selected pair are drawn. -/
lemma lift₂_visible {R : Realization} {X : Selector₂} {P : Box → Box → Prop}
    (h : lift₂ R X P) {a b : Atom} (hab : (a, b) ∈ X) :
    (∃ ba, R a = some ba) ∧ ∃ bb, R b = some bb :=
  let ⟨ba, bb, hba, hbb, _⟩ := h hab
  ⟨⟨ba, hba⟩, ⟨bb, hbb⟩⟩

/-- An atom hidden by `hideatom` is not drawn. -/
lemma hidden_not_visible {R : Realization} {S : Selector₁} (hH : sat_hide R S)
    {a : Atom} (ha : a ∈ S) : ¬ ∃ b, R a = some b :=
  fun ⟨b, hb⟩ => by rw [hH a ha] at hb; cases hb

/-- Requiring a size on an atom and hiding the same atom is unsatisfiable:
    `size` requires the atom to have a box, `hideatom` requires that it has none.
    This records the current semantics. -/
theorem size_hide_unsat (P : Program) (w h : PosRat) (S : Selector₁)
    (hA : ⟨.size w h S, .always⟩ ∈ P)
    (hB : ⟨.hideatom S, .always⟩ ∈ P)
    (hNE : S.Nonempty) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R _ hSat
  have hSize : sat_size R w h S := hSat _ hA
  have hHide : sat_hide R S := hSat _ hB
  obtain ⟨a, ha⟩ := hNE
  exact hidden_not_visible hHide ha (lift₁_visible hSize ha)

/-- An orientation constraint on a pair, and `hideatom` on either atom of the
    pair, are unsatisfiable together. This records the current semantics. -/
theorem orientation_hide_unsat (P : Program) (X : Selector₂) (d : Direction)
    (S : Selector₁) {a b : Atom} (hab : (a, b) ∈ X) (hS : a ∈ S ∨ b ∈ S)
    (hA : ⟨.orientation X d, .always⟩ ∈ P)
    (hB : ⟨.hideatom S, .always⟩ ∈ P) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R _ hSat
  have hOri : sat_orientation R X d := hSat _ hA
  have hHide : sat_hide R S := hSat _ hB
  have hVis : (∃ ba, R a = some ba) ∧ ∃ bb, R b = some bb := by
    cases d <;> simp only [sat_orientation] at hOri <;> exact lift₂_visible hOri hab
  rcases hS with ha | hb
  · exact hidden_not_visible hHide ha hVis.1
  · exact hidden_not_visible hHide hb hVis.2

/-- An alignment constraint on a pair, and `hideatom` on either atom of the
    pair, are unsatisfiable together. This records the current semantics. -/
theorem align_hide_unsat (P : Program) (X : Selector₂) (e : AlignDir)
    (S : Selector₁) {a b : Atom} (hab : (a, b) ∈ X) (hS : a ∈ S ∨ b ∈ S)
    (hA : ⟨.align X e, .always⟩ ∈ P)
    (hB : ⟨.hideatom S, .always⟩ ∈ P) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R _ hSat
  have hAl : sat_align R X e := hSat _ hA
  have hHide : sat_hide R S := hSat _ hB
  have hVis : (∃ ba, R a = some ba) ∧ ∃ bb, R b = some bb := by
    cases e <;> simp only [sat_align] at hAl <;> exact lift₂_visible hAl hab
  rcases hS with ha | hb
  · exact hidden_not_visible hHide ha hVis.1
  · exact hidden_not_visible hHide hb hVis.2

--------------------------------------------------------------------------------
-- Summary of Main Theorems
--------------------------------------------------------------------------------

-- Algebraic Structure
#check denotes_empty       -- ⟦∅⟧ = WF
#check compose_eq_inter    -- ⟦P ∪ Q⟧ = ⟦P⟧ ∩ ⟦Q⟧
#check antimonotonicity    -- P ⊆ Q → ⟦Q⟧ ⊆ ⟦P⟧
#check denotes_sub_WF      -- ⟦P⟧ ⊆ WF

-- Program Algebra (commutative idempotent monoid)
#check compose_comm        -- P ∪ Q ≃ₚ Q ∪ P
#check compose_assoc       -- (P ∪ Q) ∪ R ≃ₚ P ∪ (Q ∪ R)
#check compose_idem        -- P ∪ P ≃ₚ P
#check compose_empty_left  -- ∅ ∪ P ≃ₚ P
#check compose_congr       -- congruence

-- Unsatisfiability
#check unsat_iff_empty     -- ⟦P⟧ = ∅ ↔ unsatisfiable
#check always_never_unsat  -- always + never = ∅

-- Negation
#check PureNeg             -- never is the logical negation for c
#check pure_neg_exhaustive -- PureNeg c → modelsC ∨ modelsNegC
#check pure_neg_exclusive  -- PureNeg c → ¬(modelsC ∧ modelsNegC)
#check orientation_exclusive -- X non-empty → ¬(always ∧ never)

-- Entailment
#check entails_iff_subset  -- entails P q ↔ ⟦P⟧ ⊆ ⟦{q}⟧
#check constraint_redundant -- entailed ⟹ no-op

-- Closure / Approximation
#check denoteDiff_decompose -- ⟦P⟧ \ ⟦Q⟧ = ⋃ q ∈ Q, ⟦P ∪ {flip q}⟧

-- Constraint-Specific Contradictions
#check opposite_orientation_unsat -- left + right = ∅
#check opposite_vertical_unsat   -- above + below = ∅
#check size_hide_unsat           -- size + hideatom on the same atom = ∅
#check orientation_hide_unsat    -- orientation + hideatom on an atom of the pair = ∅
#check align_hide_unsat          -- align + hideatom on an atom of the pair = ∅

end Spytial
