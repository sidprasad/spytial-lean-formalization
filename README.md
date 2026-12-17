# Spytial Semantics Mechanization (Lean 4)

This artifact contains a mechanized formalization of the Spytial spatial layout semantics.

## Quick Start

**Prerequisites:**
- [Lean 4](https://leanprover.github.io/lean4/doc/setup.html) (tested with version 4.x)
- [elan](https://github.com/leanprover/elan) (Lean version manager, recommended)

**Installation:**
```bash
# Clone or extract the artifact
cd lean-mech

# Install dependencies (Mathlib)
lake exe cache get
lake build
```

**Verify the mechanization:**
```bash
# Check all proofs
lake build

# Interactive exploration (VS Code with Lean 4 extension recommended)
code Main.lean
```

## What's Mechanized

This Lean file (`Main.lean`) formalizes:

1. **Core definitions**:
   - Atoms, Boxes, Realizations
   - Well-formedness conditions
   - Selectors (unary and binary)

2. **Constraint semantics**:
   - Orientation constraints (8 directions)
   - Alignment constraints (horizontal/vertical)
   - Cyclic constraints (clockwise/counterclockwise on maximal paths)
   - Grouping constraints (unary `group₁`, binary `group₂`)
   - Size and hiding constraints

3. **Denotational semantics** :
   - Program composition (set union)
   - Satisfaction relation `modelsP`
   - Denotation `⟦P⟧` as the set of well-formed realizations satisfying a program

4. **Meta-theorems** :
   - **Refinement**: Adding constraints shrinks denotation (`⟦P ∪ {C}⟧ ⊆ ⟦P⟧`)
   - **Antimonotonicity**: Larger programs have smaller denotations (`P ⊆ Q ⟹ ⟦Q⟧ ⊆ ⟦P⟧`)
   - **Unsatisfiability**: A program is unsat iff its denotation is empty

## Atom coverage on a fixed datum

Suppose five philosophers share five forks, but the datum contains a sixth
fork that no philosopher uses. A layout rule that follows the philosophers'
references will never mention that fork. Must the drawing include it?

The original `denotes` in [Main.lean](Main.lean) allows the blank drawing for
the empty program. [Coverage.lean](Coverage.lean) fixes
a finite atom set `A` supplied by the datum, independently of the atoms mentioned
in the program. Selectors have already been evaluated on this datum.

### Coverage theorem

Consider a well-formed partial drawing that satisfies the original spatial
rules and uses only atoms in `A`. Call it **maximal** if no satisfying drawing
on the same datum can add boxes while keeping every existing box unchanged
(`MaximalOn`). This definition makes no mention of hiding.

For a program consisting of `always` rules, `atom_coverage` proves that in every
maximal drawing, **each atom of the datum has a positive-sized box if and only
if no hide rule selects it**. The sixth fork therefore gets its own box even
when no rule mentions it. Well-formedness makes the boxes of distinct atoms
distinct and nonoverlapping.

The separate denotation `D A P` requires a well-formed drawing satisfying `P`
whose domain is exactly `A \ H P`. Here `H P` is the union of the selectors of
`always hideatom` rules. Two results connect this definition to the original
semantics for programs consisting of `always` rules.

- `complete_coverage` extends **any** satisfying partial drawing on the datum
  to one in `D A P`, preserving all existing boxes. If a solution on the datum
  exists, requiring coverage cannot make the program unsatisfiable.
- `coverage_iff_maximal` proves that `D A P` consists of exactly the maximal
  solutions. If a maximal solution omitted an unhidden atom, completing it
  would give a strict extension. Conversely, adding a box to a covered solution
  would either go outside the datum or violate a hide rule.

### What if a hide selector is too broad?

For any program, including ones with `never` rules, `omitted_iff_hidden` gives
an exact explanation for each missing datum atom in a covered drawing. Some
`always hideatom` rule selected it. Conversely, every such match is absent.
For any covered drawings before and after adding `hideatom S`, `hide_effect` gives

```text
dom(after) = dom(before) ∖ S
```

This holds even when `S` overlaps earlier hide selectors. It describes which
atoms the evaluated selector removes. It cannot tell which atoms the author
intended to remove. The comparison requires both drawings to exist. For example,
requiring a size for an atom and hiding it leaves no solution (`size_hide_conflict`).

Every finite datum has a default drawing (`D_empty_nonempty`), and every default
drawing includes all and only its atoms (`D_empty`). With a single hide rule,
`D_hide` gives exactly the default drawings of the remaining datum. Hiding the
only atom leaves just the blank drawing (`hide_singleton`), so ordinary inclusion
in the default denotation fails (`hide_breaks_inclusion`).

### Refinement with hiding

For a fixed datum, `covered_refinement` proves

```lean
Positive P → P ⊆ Q → ∀ R' ∈ D A Q, ∃ R ∈ D A P, Restricts R' R
```

The theorem assumes that every rule in the smaller program uses `always`. Added rules
may use either qualifier. The proof needs no assumption that all selector atoms
belong to `A`. The witness preserves the exact box at every surviving atom, including
its coordinates and dimensions. This existence result makes no prediction about
two independent runs of a renderer.

Every drawing of `Q` satisfies all the rules of `P`. Apply `complete_coverage`
to that partial solution of `P` to restore the atoms hidden by the added rules.
Choose an upper bound on the existing right edges. Cap each group boundary at this
bound and place the restored atoms farther right in disjoint unit boxes.
The cap keeps all members inside. An old outsider stays strictly separated,
and every restored box lies strictly to the right of the cap. This works
independently for each binary key, even when the key itself has no box.
Both cyclic directions keep the same rotation on every eligible maximal path.

When `P ⊆ Q` and the visible sets agree, `D_subset_of_same_visibility` gives
`D A Q ⊆ D A P` for arbitrary qualifiers. Equality of `H P` and `H Q` suffices
(`D_subset_of_same_hidden`).

The positivity hypothesis cannot be dropped in general. In
`never_group_counterexample`, the datum is `{a}` and the only rule of `P` is
`never group₁ {a}`. The visible box always fits its own boundary, so `D {a} P`
is empty. Adding `always hideatom {a}` admits the blank drawing, which has no
extension satisfying the smaller program.

### Scope

These theorems concern atom boxes in successful spatial realizations. They
assume the atom is already present in the supplied datum. They do not cover
host extraction, projection, fields, arrows, or perceptual salience. Positive
rational dimensions exclude zero area but give no minimum size in pixels.
The spatial language modeled here has one operation for hiding atoms,
`hideatom`. Renderer-specific filtering is outside this language.

### Group boundaries

Unary and keyed groups share `groupFits` in [Main.lean](Main.lean). A group
of two or more members must contain every member box and leave each displayed
nonmember strictly to its left, right, above, or below (`outside`). Crossing
or touching the boundary fails. Empty selections impose no requirement.
A singleton needs its member's box and uses ordinary box non-overlap.

For example, place two members at `[0,1] × [0,2]` and `[4,5] × [0,2]`.
The nonmember `[2,3] × [1,3]` misses both members but crosses the bottom of
every tight enclosing rectangle. Enlarging the rectangle cannot separate it.
`middle_violates_group_separation` proves the obstruction for both group forms.

In [AbstractSolver.lean](AbstractSolver.lean), the member inequalities are
conjunctive. Each displayed outsider adds a choice of four strict inequalities.
`group_outside_iff` proves that this choice is equivalent to `outside`.
Run `lake build AbstractSolver` to check the solver proofs.

### Relation to the original semantics

The original `denotes_empty`, `refinement`, `antimonotonicity`, `compose_eq_inter`,
and `unsat_iff_empty` concern `⟦P⟧` in Main. Every covered drawing belongs to
`⟦P⟧` (`D_subset_denotes`). Thus an empty original denotation implies an empty
covered one. The covered emptiness test `D_unsat_iff` quantifies over well-formed
drawings with the required domain. The one-atom hiding example also rules out a
general intersection law for covered denotations. For example, let `P` be
empty and let `Q` hide the only atom in `A`. The intersection of their covered
denotations is empty, while `D A (P ∪ Q)` contains the blank drawing.

Run `lake build Coverage` to check this module or `lake build` for all default targets.

## Counterfactuals

`IsCounterfactual` defines which drawings qualify as counterfactuals. On the branch
used for the reported IIS, the drawing must realize a **maximum-cardinality feasible
subset of the diagram-element requirements**. Several subsets can tie for the maximum.
Every counterfactual drawing violates at least one requirement from every IIS on the
branch (`counterfactual_violates_each_iis`).

The counting unit is a diagram-element requirement. For example, `directlyRight`
requires both an order and horizontal alignment. If the order conflicts, a
maximum feasible subset can still retain the alignment. A selected cyclic
rotation contributes its individual pairwise relations. A group side and a
never-group inclusion witness each count once, even when they require several
relations to hold together.

`BranchFeasible` means that a single well-formed
realization satisfies every relation in the retained requirements.
`first_repair_isMaximum` proves optimality for search by increasing deletion
budget, assuming downward-closed feasibility and a valid conflict extractor.
`exists_first_repair` proves that a successful budget exists when the empty
set is feasible. [Counterfactuals.lean](Counterfactuals.lean)

In the three-box example, the rectangle must contain exactly 0 and 2. If the
counterfactual keeps the equal-height row 0, 1, 2, every rectangle containing
both endpoints also contains 1. `row_middle_violates_exact_group` proves that
this violates the source-level group requirement.

## Theorems You Can Check

After `lake build`, save this example as `Check.lean` in the project root and
run `lake env lean Check.lean`. Importing `Coverage` also imports `Main`.

```lean
import Coverage
open Spytial

#check refinement
#check antimonotonicity
#check unsat_iff_empty
#check atom_coverage
#check complete_coverage
#check coverage_iff_maximal
#check omitted_iff_hidden
#check hide_effect
#check covered_refinement
#check D_subset_of_same_visibility
#check never_group_counterexample
#print axioms atom_coverage
#print axioms covered_refinement
```

## Dependencies

- **Mathlib**: for real numbers (`ℝ`), rationals (`ℚ`), finsets, basic tactics
- **Std**: for HashMap (used in cyclic path enumeration)

All dependencies are managed via `lakefile.lean` and fetched by `lake exe cache get`.

## Troubleshooting

**Build fails with "unknown package 'Mathlib'":**
```bash
lake exe cache get
lake build
```

**VS Code doesn't show Lean goals:**
- Install the official Lean 4 extension
- Ensure `elan` is in your PATH
- Restart VS Code

