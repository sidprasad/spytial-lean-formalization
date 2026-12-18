/-
# Satisfaction of spatial constraints

`denotes P` collects all well-formed realizations satisfying `P`. For the spatial
denotation on a fixed datum, `Coverage.lean` takes the maximal such realizations.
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

/-- Box coordinates and dimensions are rational. Both dimensions must be positive. -/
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

/-- Strict separation along one axis. Even touching the group boundary fails. -/
def outside (g : GroupBoundary) (b : Box) : Prop :=
  b.x_tl + b.width < g.x_tl ∨ g.x_br < b.x_tl ∨
  b.y_tl + b.height < g.y_tl ∨ g.y_br < b.y_tl


/- well-formed realizations  -/
def overlap (a b : Box) : Prop :=
  let h := a.x_tl < b.x_tl + b.width ∧ b.x_tl < a.x_tl + a.width
  let v := a.y_tl < b.y_tl + b.height ∧ b.y_tl < a.y_tl + a.height
  h ∧ v


/-- Distinct visible atoms occupy distinct, nonoverlapping boxes. -/
def well_formed (R : Realization) : Prop :=
  (∀ a b, R a = some b → 0 < b.width ∧ 0 < b.height) ∧
  (∀ a₁ a₂ b₁ b₂, a₁ ≠ a₂ → R a₁ = some b₁ → R a₂ = some b₂ → ¬ overlap b₁ b₂) ∧
  (∀ a₁ a₂ b, a₁ ≠ a₂ → R a₁ = some b → R a₂ ≠ some b)

def WF : Set Realization := { R | well_formed R }


/-- Angle step between `n` atoms on a circle. -/
noncomputable def angleStep (n : Nat) : ℝ := (2 * Real.pi) / n

--------------------------------------------------------------------------------
-- Selectors are evaluated on the whole datum, including hidden atoms.
--------------------------------------------------------------------------------
abbrev Selector₁ := Finset Atom
abbrev Selector₂ := Finset (Atom × Atom)

def first(p : Atom × Atom) : Atom := p.1
def firstOf(s : Selector₂) : Selector₁ := s.image first

/-- Each selected atom must have a box satisfying `P`. -/
def lift₁ (R : Realization) (S : Selector₁) (P : Box → Prop) : Prop :=
  ∀ {a}, a ∈ S → ∃ b, R a = some b ∧ P b

/-- Both endpoints of each selected pair must have boxes related by `P`. -/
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



/-- Widths and heights in a `size` constraint. -/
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

--------------------------------------------------------------------------------
-- Constraint Satisfaction Rules
--------------------------------------------------------------------------------


def sat_size (R : Realization) (w h : PosRat) (S : Selector₁) : Prop :=
  lift₁ R S (fun b => b.width = w.val ∧ b.height = h.val)

def sat_hide (R : Realization) (S : Selector₁) : Prop :=
  ∀ a ∈ S, R a = none

/-- For a selected pair `(a, b)`, the direction places `b` relative to `a`. -/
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

/-- All members have boxes. A group of two or more has a boundary that every
displayed nonmember must lie strictly outside. Empty selections impose no
condition. Singletons use their own box and ordinary box non-overlap. -/
def groupFits (R : Realization) (M : Set Atom) (g : GroupBoundary) : Prop :=
  (∀ a ∈ M, ∃ b, R a = some b ∧ contains g b) ∧
  (M.Nontrivial → ∀ a ∉ M, ∀ b, R a = some b → outside g b)

/-- A unary selector supplies the members of one group. -/
def sat_group₁_core (R : Realization) (S : Selector₁) : Prop :=
  ∃ g, groupFits R S g

/-- Apply the same condition independently at each key. A key need not have a box. -/
def sat_group₂_core (R : Realization) (X : Selector₂) : Prop :=
  ∃ fam : Atom → GroupBoundary,
    ∀ k ∈ firstOf X, groupFits R {a | (k, a) ∈ X} (fam k)

-- Cyclic order

/-- Successors of each atom in the selected relation. -/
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

/-- Does `X` occur as a proper contiguous subpath of `Y`? -/
def contigSubpathB (X Y : List Atom) : Bool :=
  X.length < Y.length &&
  (List.range (Y.length - X.length + 1)).any (fun j => X == (Y.drop j).take X.length)

/-- Discard proper contiguous subpaths of longer simple paths. -/
noncomputable def maximalSimplePaths (X : Selector₂) : List (List Atom) :=
  let succ  := nextMap X
  let nodes := ((X.toList.map Prod.fst) ++ (X.toList.map Prod.snd)).toFinset
  let all   := nodes.toList.flatMap (fun s => simplePathsFrom s succ nodes)
  let maxes := all.filter (fun p => !all.any (fun q => contigSubpathB p q))
  maxes

def nth! (L : List α) (i : Nat) (h : i < L.length) : α := by
  exact L.get ⟨i, h⟩

/-- Compare the x-coordinates of vertices `i` and `j` on the polygon at offset `k`.
Equal coordinates require vertical alignment. Otherwise the boxes must be strictly ordered. -/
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

/-- The y-axis points down, so the vertex with smaller sine is above the other. -/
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

/-- Every pair on the path must use the same starting vertex `k` on both axes. -/
def allPairs_ok (R : Realization) (L : List Atom) (k : Nat) : Prop :=
  let n := L.length
  2 ≤ n ∧
  ∀ i j (hij : i < j) (hjn : j < n),
    hrel R L i j k (Nat.lt_trans hij hjn) hjn ∧
    vrel R L i j k (Nat.lt_trans hij hjn) hjn

/-- Choose a starting vertex for each maximal path of at least three atoms. -/
noncomputable def sat_cyclic_cw (R : Realization) (X : Selector₂) : Prop :=
  ∀ L ∈ maximalSimplePaths X,
    2 < L.length → ∃ k, k < L.length ∧ allPairs_ok R L k

/-- For counterclockwise order, reverse each path. -/
noncomputable def sat_cyclic_ccw (R : Realization) (X : Selector₂) : Prop :=
  ∀ L ∈ maximalSimplePaths X,
    let L' := L.reverse
    2 < L'.length → ∃ k, k < L'.length ∧ allPairs_ok R L' k


noncomputable def sat_cyclic (R : Realization) (X : Selector₂) (rot : Rotation) : Prop :=
  match rot with
  | .clockwise        => sat_cyclic_cw  R X
  | .counterclockwise => sat_cyclic_ccw R X

--------------------------------------------------------------------------------
-- Satisfaction Predicates
--------------------------------------------------------------------------------

def modelsC (R : Realization) : Constraint → Prop
| .orientation X d => sat_orientation R X d
| .align       X a => sat_align       R X a
| .size  w h   S   => sat_size        R w h S
| .hideatom    S   => sat_hide        R S
| .group₁      S   => sat_group₁_core R S
| .group₂      X _ => sat_group₂_core R X
| .cyclic      X r => sat_cyclic      R X r

--------------------------------------------------------------------------------
-- Programs and denotations
--------------------------------------------------------------------------------

abbrev Program := Finset Constraint

def compose (P Q : Program) : Program := P ∪ Q

/-- A realization satisfies a program if it satisfies every constraint in it. -/
def modelsP (R : Realization) (P : Program) : Prop :=
  ∀ c ∈ P, modelsC R c

/-- The well-formed realizations that satisfy the program. -/
def denotes (P : Program) : Set Realization :=
  { R | R ∈ WF ∧ modelsP R P }

notation "⟦" P "⟧" => denotes P

theorem denotes_empty : ⟦∅⟧ = WF := by
  ext R; simp [denotes, modelsP]

--------------------------------------------------------------------------------
-- Refinement and composition
--------------------------------------------------------------------------------

/-- Before taking maximal elements, adding constraints can only shrink the set of solutions. -/
theorem antimonotonicity {P Q : Program} (hPQ : P ⊆ Q) : denotes Q ⊆ denotes P := by
  intro R ⟨hWF, hSat⟩
  exact ⟨hWF, fun c hc => hSat c (hPQ hc)⟩

/-- Adding one constraint refines the program. -/
lemma refinement (P : Program) (C : Constraint) : denotes (P ∪ {C}) ⊆ denotes P :=
  antimonotonicity Finset.subset_union_left

/-- Removing constraints preserves all realizations of the original program. -/
lemma denotes_sdiff_supset (P Q : Program) : denotes P ⊆ denotes (P \ Q) :=
  antimonotonicity Finset.sdiff_subset

/-- A realization satisfies the union precisely when it satisfies both programs. -/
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
-- Unsatisfiability
--------------------------------------------------------------------------------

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
-- Program Equivalence & Algebraic Structure
--------------------------------------------------------------------------------

/-- Equivalent programs have the same satisfying realizations. -/
def prog_equiv (P Q : Program) : Prop := denotes P = denotes Q

infix:50 " ≃ₚ " => prog_equiv

/-- Every realization in a program’s denotation is well-formed. -/
theorem denotes_sub_WF (P : Program) : denotes P ⊆ WF := by
  intro R hR; exact hR.1

lemma prog_equiv_refl (P : Program) : P ≃ₚ P := rfl

lemma prog_equiv_symm {P Q : Program} (h : P ≃ₚ Q) : Q ≃ₚ P := h.symm

lemma prog_equiv_trans {P Q R : Program} (h₁ : P ≃ₚ Q) (h₂ : Q ≃ₚ R) : P ≃ₚ R :=
  h₁.trans h₂

-- Up to equivalence, composition is commutative, associative and idempotent, with identity `∅`.
theorem compose_comm (P Q : Program) : compose P Q ≃ₚ compose Q P := by
  simp [prog_equiv, compose_eq_inter, Set.inter_comm]

theorem compose_assoc (P Q R : Program) :
    compose (compose P Q) R ≃ₚ compose P (compose Q R) := by
  simp [prog_equiv, compose_eq_inter, Set.inter_assoc]

theorem compose_idem (P : Program) : compose P P ≃ₚ P := by
  simp [prog_equiv, compose_eq_inter, Set.inter_self]

theorem compose_empty_left (P : Program) : compose ∅ P ≃ₚ P := by
  unfold prog_equiv
  rw [compose_eq_inter, denotes_empty]
  exact Set.inter_eq_right.mpr (denotes_sub_WF P)

theorem compose_empty_right (P : Program) : compose P ∅ ≃ₚ P := by
  simp only [prog_equiv, compose_eq_inter, denotes_empty]
  exact Set.inter_eq_left.mpr (denotes_sub_WF P)

/-- Either program in a composition can be replaced by an equivalent one. -/
theorem compose_congr {P₁ P₂ Q₁ Q₂ : Program}
    (hP : P₁ ≃ₚ P₂) (hQ : Q₁ ≃ₚ Q₂) :
    compose P₁ Q₁ ≃ₚ compose P₂ Q₂ := by
  unfold prog_equiv at *
  simp only [compose_eq_inter, hP, hQ]

--------------------------------------------------------------------------------
-- Observational Equivalence & Full Abstraction
--------------------------------------------------------------------------------

/-- No choice of a third program distinguishes `P` from `Q` under composition. -/
def obs_equiv (P Q : Program) : Prop :=
  ∀ C : Program, denotes (compose C P) = denotes (compose C Q)

infix:50 " ≈ₒ " => obs_equiv

theorem prog_equiv_imp_obs_equiv {P Q : Program} (h : P ≃ₚ Q) : P ≈ₒ Q :=
  fun C => compose_congr (prog_equiv_refl C) h

-- It suffices to consider the empty context.
theorem obs_equiv_imp_prog_equiv {P Q : Program} (h : P ≈ₒ Q) : P ≃ₚ Q := by
  have h₀ := h ∅
  simp only [compose_eq_inter, denotes_empty] at h₀
  rw [Set.inter_eq_right.mpr (denotes_sub_WF P),
      Set.inter_eq_right.mpr (denotes_sub_WF Q)] at h₀
  exact h₀

/-- Observational and denotational equivalence coincide for composition contexts. -/
theorem full_abstraction (P Q : Program) : P ≃ₚ Q ↔ P ≈ₒ Q :=
  ⟨prog_equiv_imp_obs_equiv, obs_equiv_imp_prog_equiv⟩

--------------------------------------------------------------------------------
-- Semantic Entailment
--------------------------------------------------------------------------------

/-- Every realization satisfying `P` also satisfies `q`. -/
def entails (P : Program) (q : Constraint) : Prop :=
  ∀ R ∈ denotes P, modelsC R q

/-- Entailment is equivalent to denotation inclusion. -/
theorem entails_iff_subset (P : Program) (q : Constraint) :
    entails P q ↔ denotes P ⊆ denotes {q} := by
  constructor
  · intro hE R hR
    refine ⟨hR.1, fun c hc => ?_⟩
    rw [Finset.mem_singleton.mp hc]
    exact hE R hR
  · intro hS R hR
    have := hS hR
    exact this.2 q (Finset.mem_singleton.mpr rfl)

/-- Adding an entailed constraint leaves the set of satisfying realizations unchanged. -/
theorem constraint_redundant (P : Program) (q : Constraint)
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
  P.biUnion atoms_of_constraint

--------------------------------------------------------------------------------
-- Cyclic Constraint Properties
--------------------------------------------------------------------------------

lemma cyclic_ccw_eq_cw_reverse (R : Realization) (X : Selector₂) :
    sat_cyclic_ccw R X =
      (∀ L ∈ maximalSimplePaths X,
        2 < L.reverse.length → ∃ k, k < L.reverse.length ∧ allPairs_ok R L.reverse k) :=
  rfl

lemma leftOf_asymm {b₁ b₂ : Box} (hw₁ : 0 ≤ b₁.width) (hw₂ : 0 ≤ b₂.width)
    (h : leftOf b₁ b₂) : ¬ leftOf b₂ b₁ := by
  intro h'
  unfold leftOf at h h'
  linarith

lemma above_asymm {b₁ b₂ : Box} (hh₁ : 0 ≤ b₁.height) (hh₂ : 0 ≤ b₂.height)
    (h : above b₁ b₂) : ¬ above b₂ b₁ := by
  intro h'
  unfold above at h h'
  linarith

/-- The first and last vertices of a regular polygon are distinct at any offset. -/
lemma angle_pair_not_both_eq (n : ℕ) (hn : 2 < n) (k : ℕ) :
    ¬ (Real.cos (k * angleStep n) = Real.cos ((↑(n - 1) + k) * angleStep n) ∧
       Real.sin (k * angleStep n) = Real.sin ((↑(n - 1) + k) * angleStep n)) := by
  intro ⟨hc, hs⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have step_def : angleStep n = 2 * Real.pi / n := rfl
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  rw [Real.cos_eq_cos_iff] at hc
  -- A whole number of turns would make `n - 1` a multiple of `n`.
  have derive_impossible : ∀ (m : ℤ),
      (↑(n - 1) : ℝ) * angleStep n = 2 * ↑m * Real.pi → False := by
    intro m h1
    have hst : angleStep n * ↑n = 2 * Real.pi := by
      unfold angleStep; field_simp
    have h2 : (↑(n - 1) : ℝ) * (2 * Real.pi) = 2 * ↑m * Real.pi * ↑n := by
      calc (↑(n - 1) : ℝ) * (2 * Real.pi)
          = ↑(n - 1) * (angleStep n * ↑n) := by rw [hst]
        _ = (↑(n - 1) * angleStep n) * ↑n := by ring
        _ = (2 * ↑m * Real.pi) * ↑n := by rw [h1]
        _ = 2 * ↑m * Real.pi * ↑n := by ring
    have h3 : (↑(n - 1) : ℝ) = ↑m * ↑n := by nlinarith [Real.pi_pos]
    have hcast : (↑(n - 1 : ℕ) : ℝ) = (↑n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast] at h3
    have h4 : (n : ℤ) - 1 = m * ↑n := by
      have : ((n : ℤ) : ℝ) - 1 = (m : ℝ) * (n : ℝ) := h3
      exact_mod_cast this
    have hn_int : (3 : ℤ) ≤ ↑n := by exact_mod_cast hn
    rcases le_or_lt m 0 with hm | hm
    · rcases eq_or_lt_of_le hm with rfl | hm'
      · simp at h4; omega
      · have : m * (n : ℤ) ≤ -↑n := by nlinarith
        omega
    · have : m * (n : ℤ) ≥ ↑n := by nlinarith
      omega
  obtain ⟨m, hm | hm⟩ := hc
  ·
    exact derive_impossible m (by linarith)
  ·
    rw [Real.sin_eq_sin_iff] at hs
    obtain ⟨m', hm' | hm'⟩ := hs
    ·
      exact derive_impossible m' (by linarith)
    · -- The sum of the angles would be both an even and an odd multiple of π.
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

/-- On a nonempty selector, `left` and `right` conflict. -/
theorem opposite_orientation_unsat (P : Program) (X : Selector₂)
    (hA : .orientation X .left ∈ P)
    (hB : .orientation X .right ∈ P)
    (hNE : X.Nonempty) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R hWF hSat
  have hL : modelsC R (.orientation X .left) := hSat _ hA
  have hR : modelsC R (.orientation X .right) := hSat _ hB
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

/-- On a nonempty selector, `above` and `below` conflict. -/
theorem opposite_vertical_unsat (P : Program) (X : Selector₂)
    (hA : .orientation X .above ∈ P)
    (hB : .orientation X .below ∈ P)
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

-- Entailment
#check entails_iff_subset  -- entails P q ↔ ⟦P⟧ ⊆ ⟦{q}⟧
#check constraint_redundant -- entailed ⟹ no-op

-- Constraint-Specific Contradictions
#check opposite_orientation_unsat -- left + right = ∅
#check opposite_vertical_unsat   -- above + below = ∅
#check size_hide_unsat           -- size + hideatom on the same atom = ∅
#check orientation_hide_unsat    -- orientation + hideatom on an atom of the pair = ∅
#check align_hide_unsat          -- align + hideatom on an atom of the pair = ∅

end Spytial
