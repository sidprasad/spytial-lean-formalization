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
# Check the semantics, atom coverage, and counterfactuals
lake build

# Interactive exploration (VS Code with Lean 4 extension recommended)
code Main.lean
```

## What's Mechanized

The three default modules cover spatial semantics, atom coverage, and
counterfactual diagrams. [Main.lean](Main.lean) defines the spatial semantics.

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
   - A program is a finite set of constraints (`Finset Constraint`)
   - Program composition (set union)
   - A realization satisfies the program (`modelsP`) if it satisfies each constraint (`modelsC`)
   - Denotation `⟦P⟧` as the set of well-formed realizations satisfying a program

4. **Meta-theorems** :
   - **Refinement**: Adding constraints shrinks denotation (`⟦P ∪ {C}⟧ ⊆ ⟦P⟧`)
   - **Antimonotonicity**: Larger programs have smaller denotations (`P ⊆ Q ⟹ ⟦Q⟧ ⊆ ⟦P⟧`)
   - **Unsatisfiability**: A program is unsat iff its denotation is empty

## Satisfying realizations and printable diagrams

[Main.lean](Main.lean) defines `denotes P` (also written `⟦P⟧`) without fixing a
datum. It contains all well-formed partial maps `R : Atom → Option Box` satisfying
every rule in `P`. Every box has positive dimensions. A size rule requires a
box of the specified dimensions at each selected atom. A `hideatom` rule
requires `none` at each selected atom. Both test the same map, so selecting
one atom for both rules makes the program unsatisfiable (`size_hide_conflict`).

[Coverage.lean](Coverage.lean) fixes a finite datum `A`. Selectors have already
been evaluated on the original datum and stay fixed as rules are added.

- **Satisfying realizations** (`denotesOn A P`) are the elements of `denotes P`
  with no boxes outside `A`. They may omit atoms. Adding any rule filters
  this set exactly (`denotesOn_insert`). Program inclusion reverses set
  inclusion (`denotesOn_antimono`), and composition is intersection
  (`denotesOn_compose`).
- **Printable diagrams** (`D A P`) are the maximal elements of `denotesOn A P`.
  A diagram is maximal if no satisfying extension on `A` can add a box while
  preserving every existing box exactly (`MaximalOn`).

The table lists the possible domains for `A = {a, b}` with distinct atoms.

| Rules so far | Satisfying domains | Printable domains |
| --- | --- | --- |
| Empty program | `∅`, `{a}`, `{b}`, `{a, b}` | `{a, b}` |
| Add size 2 × 1 for `a` | `{a}`, `{a, b}` | `{a, b}` |
| Also hide `b` | `{a}` | `{a}` |

`size_then_hide` exhibits a one-box solution to the size rule that becomes
printable once `b` is hidden. It keeps exactly the same box for `a`.

### Why maximality gives coverage

`complete_coverage` extends any satisfying realization on the datum to a
printable diagram without moving or resizing any existing box. The proof
places missing unhidden atoms in disjoint unit boxes to the right of all old
boxes. It caps group boundaries at an upper bound on the old right edges, keeping members
inside and new boxes outside. Consequently `D A P` is empty exactly when
`denotesOn A P` is empty (`D_eq_empty_iff`).

`coverage_iff_maximal` proves that the printable diagrams are exactly the
models with domain `A \ H P`, where `H P` is the union of all hide selectors.
Each datum atom has a positive-sized box precisely when no hide rule selects
it (`atom_coverage`). Even atoms mentioned by no rule appear.

### Refinement

If `P ⊆ Q`, every printable diagram of `Q` is a restriction of some printable
diagram of `P` (`covered_refinement`). Surviving boxes keep their coordinates
and dimensions. This relates sets of diagrams and makes no prediction about
two independent renderer runs.

- If the visible atoms agree, `D A Q ⊆ D A P` (`D_subset_of_same_visibility`).
  Adding one rule with unchanged visibility filters the printable diagrams
  exactly (`D_insert_of_same_visibility`). Size always has this property
  (`D_insert_size`).
- When adding `hideatom S` leaves a satisfying realization on `A`,
  `D_insert_hide` proves the following equality. The right side takes the
  image of the old printable diagrams under restriction away from `S`.

  ```lean
  D A (insert (.hideatom S) P) = restrictAway S '' D A P
  ```

For the image law, a solution of the extended program witnesses that the
selected atoms can be absent. By `modelsP_restrict`, any old solution can
drop those atoms. Every required group member still has its box, a binary
group key need not have a box, and deleting outsiders preserves separation.
For either cyclic direction, the paths and pairs depend only on the selector
and direction, so each old solution can keep its own witnessing rotation.
Ordinary inclusion can fail when visibility changes. Hiding the only datum
atom leaves just the blank diagram (`hide_singleton`, `hide_breaks_inclusion`).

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

These results concern boxes for atoms already in the supplied datum.
They do not cover host extraction, projection, arrows, or perceptual salience.
Positive rational dimensions give no minimum size in pixels.

## Counterfactuals

`translate?` translates orientation, alignment, and cyclic constraints into
disjunctions of diagram-element relations. `denotes_eq_translated` proves that
whenever this translation succeeds for a program, it preserves the program's denotation.

`IsCounterfactual` defines which drawings qualify as counterfactuals. On the branch
used for the reported IIS, the drawing must realize a **maximum-cardinality feasible
subset of the diagram-element requirements**. Several subsets can tie for the maximum.
Every counterfactual drawing violates at least one requirement from every IIS on the
branch (`counterfactual_violates_each_iis`).

The counting unit is a diagram-element requirement. For example, `directlyRight`
requires both an order and horizontal alignment. If the order conflicts, a
maximum feasible subset can still retain the alignment. A selected cyclic
rotation contributes its individual pairwise relations. A group side counts
once, even when it requires several relations to hold together.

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
run `lake lean Check.lean`. Importing `Coverage` also imports `Main`.

```lean
import Coverage
open Spytial

#check denotesOn_insert
#check denotesOn_antimono
#check denotesOn_compose
#check coverage_iff_maximal
#check atom_coverage
#check complete_coverage
#check D_eq_empty_iff
#check covered_refinement
#check D_insert_of_same_visibility
#check D_insert_size
#check D_insert_hide
#check size_then_hide
#print axioms modelsP_restrict
#print axioms D_insert_hide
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

