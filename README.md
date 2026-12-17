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

[Coverage.lean](Coverage.lean) adds a separate denotation `D A P`. The datum
supplies a finite set of atoms `A`, including isolated atoms. Selectors are
already evaluated. The program footprint `atoms_of_program P` does not determine
the datum.

A drawing belongs to `D A P` exactly when it is well formed, satisfies `P`, and
has domain `A \ H P`. Here `H P` is the union of selectors of `always hideatom`
rules. Boxes keep their strictly positive rational dimensions. Theorems
`covered_visible_iff` and `covered_none_iff` characterize presence and absence,
including absence outside `A`.

- `D_empty` and `D_empty_nonempty` show that every finite datum admits a drawing
  of the empty program and every such drawing covers exactly the datum.
- `unmentioned_visible` gives a box to every unmentioned atom in the datum.
  In `hide_one_of_two`, hiding one atom leaves the other visible.
- `hide_singleton` and `hide_breaks_inclusion` show that hiding the only atom
  leaves just the blank drawing. The empty program requires that atom to be visible.
- `size_hide_conflict` shows that a positive size rule and a positive hide rule
  selecting the same atom leave no covered drawing.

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

Start with a drawing of the larger program `Q`. To obtain a witness for `P`,
keep every box and restore only the atoms hidden by the added rules. Choose
an upper bound on the existing right edges. Cap each group boundary at this
bound and place the restored atoms farther right in disjoint unit boxes.
This preserves group membership for unary groups and for each binary key,
even when the key itself has no box. Both cyclic directions keep the same
rotation on every eligible maximal path.

Here group membership uses `contains` from [Main.lean](Main.lean). It tests
whether the boundary contains the entire box. The proof makes no claim about
partial intersections with nonmembers, edge rendering, or visibility flags.

When `P ⊆ Q` and the visible sets agree, `D_subset_of_same_visibility` gives
`D A Q ⊆ D A P` for arbitrary qualifiers. Equality of `H P` and `H Q` suffices
(`D_subset_of_same_hidden`).

The positivity hypothesis cannot be dropped in general. In
`never_group_counterexample`, the datum is `{a}` and the only rule of `P` is
`never group₁ {a}`. The visible box always fits its own boundary, so `D {a} P`
is empty. Adding `always hideatom {a}` admits the blank drawing, which has no
extension satisfying the smaller program.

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
#check covered_refinement
#check D_subset_of_same_visibility
#check never_group_counterexample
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

