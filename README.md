# Spytial’s spatial semantics in Lean 4

Spytial lets programmers specify how to lay out a runtime value. This
repository formalizes Spytial’s spatial constraints and proves which atoms
must appear, what adding a constraint preserves, and what can be retained
when constraints conflict.

[Spatial semantics](#spatial-semantics) · [Atom preservation](#atom-preservation) · [Refinement](#refinement) · [Counterfactuals](#counterfactuals) · [Check the proofs](#check-the-proofs)

## Spatial semantics

[Spatial.lean](Spatial.lean) collects the six results in Chapter 4 under
`Spytial.Spatial`. For the finite datum `A`, the chapter's `⟦P⟧` is `D A P`
in Lean. This set contains precisely the maximal well-formed realizations
of `P` on `A`.

| Chapter 4 | Lean declaration |
| --- | --- |
| Default Diagram | [`Spatial.default_diagram`](Spatial.lean#L24) |
| Atom Preservation | [`Spatial.atom_preservation`](Spatial.lean#L29) |
| Refinement | [`Spatial.refinement`](Spatial.lean#L34) |
| Antimonotonicity | [`Spatial.antimonotonicity`](Spatial.lean#L41) |
| Composition | [`Spatial.composition`](Spatial.lean#L52) |
| Unsatisfiability | [`Spatial.unsatisfiability`](Spatial.lean#L63) |

Import `Spatial` and open `Spytial` to use these names.
The earlier `Spytial.refinement` and `Spytial.antimonotonicity` in
[Main.lean](Main.lean) concern satisfaction before taking maximal elements.

## A two-atom example

Suppose a value contains two atoms, `a` and `b`. We ask for a box of width 2
and height 1 for `a`. A single 2 × 1 box for `a` satisfies that request.
We can still add a box for `b` without moving or resizing the box for `a`.

Now we add `hideAtom(b)`. The same one-box realization satisfies both
constraints. It is now **maximal**. Adding a box for `b` would violate the
new constraint.

| Program so far | Possible domains of satisfying realizations | Domain of every maximal realization |
| --- | --- | --- |
| Empty | `∅`, `{a}`, `{b}`, `{a, b}` | `{a, b}` |
| Add `size(a, 2, 1)` | `{a}`, `{a, b}` | `{a, b}` |
| Add `hideAtom(b)` | `{a}` | `{a}` |

[`size_then_hide`](Coverage.lean#L537) checks this example in Lean.

## Satisfaction and maximality

[Main.lean](Main.lean) defines a **realization** as a partial function from
atoms to boxes. In Lean, `R : Atom → Option Box`. Each box has rational
coordinates and positive width and height. In a well-formed realization,
distinct atoms with boxes have distinct, nonoverlapping boxes.

A program `P` is a finite set of constraints. In `Main.lean`, `denotes P`
(written `⟦P⟧` in that file) contains the well-formed
realizations that satisfy every constraint in `P`. Size, hiding, alignment,
orientation, grouping, and cyclic order all constrain the same `R`.

[Coverage.lean](Coverage.lean) fixes the finite set `A` of atoms in the
value, including atoms that no selector mentions. Selectors are evaluated
on that value. Hiding an atom leaves the results of all selectors unchanged.

- [`denotesOn A P`](Coverage.lean#L21) contains the realizations in `denotes P`
  whose domains are subsets of `A`.
- [`D A P`](Coverage.lean#L47) contains the **maximal** elements of
  `denotesOn A P`. A realization is maximal if it satisfies `P` on `A` and
  there is no way to add boxes for more atoms in `A` while satisfying `P`
  and keeping every existing box fixed in both position and size.

### Atom preservation

**In every maximal realization, an atom of the value has a box if and only
if no `hideAtom` constraint selects it** ([`atom_coverage`](Coverage.lean#L371)).
In particular, asking to align two atoms cannot cause a third to disappear.

The key step is [`complete_coverage`](Coverage.lean#L325). Every satisfying
realization on `A` extends to a maximal one without moving or resizing any
existing box. This holds even for [groups](Main.lean#L169), where every
displayed nonmember must lie strictly outside the boundary of a group of
two or more atoms. The proof bounds the right edge of each group without
excluding any member, then places the missing boxes for unhidden atoms
to the right of all existing boxes and groups.

It follows that [requiring maximality preserves satisfiability](Coverage.lean#L331).
The guarantee concerns the atoms supplied by the host language.

### Refinement

Write `X ⊑ Y` when each realization in `X` extends to one in `Y`.
Adding one constraint refines a program. Antimonotonicity lifts this
property to whole programs. If `P ⊆ Q`, then `D A Q ⊑ D A P`.
The two-atom example shows why ordinary inclusion can fail when hiding
an atom changes which realizations are maximal.

- **Keeping the same atoms visible.** The [maximal realizations after adding
  a constraint](Coverage.lean#L403) are exactly the earlier maximal realizations
  that satisfy it. This applies to every [size constraint](Coverage.lean#L409).
- **Adding `hideAtom(S)`.** If the extended program is satisfiable on `A`,
  removing the boxes for `S` from *any* earlier maximal realization gives
  a maximal realization of the extended program. [Every such realization
  arises this way](Coverage.lean#L424).

### Composition

A programmer can combine a library's constraints with their own and rely
on both sets of constraints. The [composition refines both inputs](Spatial.lean#L46).
We first [intersect the satisfying realizations](Coverage.lean#L33), then
take maximal elements. Intersecting the two sets of maximal realizations
directly can lose valid results when the programs hide different atoms.

## Counterfactuals

Suppose we ask that `b` lie both to the left of `a` and directly to its right.
The two orders conflict. The horizontal alignment required by `directlyRight`
can still hold. [`directlyRight_partial_keep`](Counterfactuals.lean#L642) shows
how to keep that alignment together with the first ordering.

[Counterfactuals.lean](Counterfactuals.lean) fixes the solver branch used to
report a conflict. A counterfactual satisfies a **maximum-cardinality feasible
subset** of the requirements on that branch. A single source constraint can
contribute several requirements, as `directlyRight` does above.

An **irreducible infeasible subsystem** (IIS) is an infeasible set of
requirements that becomes feasible upon removing any one member. Every
counterfactual [violates at least one requirement from each IIS](Counterfactuals.lean#L313)
and [retains every requirement that belongs to no IIS](Counterfactuals.lean#L139).

For orientation, alignment, and cyclic order, [translation into spatial
relations preserves the program’s denotation](Counterfactuals.lean#L533).
Searching in order of increasing deletion budget yields a [maximum-cardinality
feasible subset at the first successful budget](Counterfactuals.lean#L205).
This assumes that subsets of feasible sets are feasible and that the conflict
extractor returns an infeasible subset whenever its input is infeasible.

## Check the proofs

Install [elan](https://github.com/leanprover/elan), then run these commands
from the repository root. [lean-toolchain](lean-toolchain) pins Lean 4.24.0.

```sh
lake exe cache get
lake build
```

The default build checks `Main`, `Coverage`, `Spatial`, and `Counterfactuals`.
[CyclicConjecture.lean](CyclicConjecture.lean) contains an open conjecture
about requiring both cyclic orders on the same selector. It is separate
from the default build.

To inspect the statements and the axioms used by a proof, save this as
`Check.lean` in the repository root and run `lake lean Check.lean`.

```lean
import Spatial
import Counterfactuals
open Spytial

#check Spatial.default_diagram
#check Spatial.atom_preservation
#check Spatial.refinement
#check Spatial.antimonotonicity
#check Spatial.compose_refines_both
#check Spatial.composition
#check Spatial.unsatisfiability
#check D_insert_hide
#print axioms D_insert_hide
#check Counterfactual.directlyRight_partial_keep
```
