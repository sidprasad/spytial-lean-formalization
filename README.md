# Spytial’s spatial semantics in Lean 4

Spytial maps runtime values to diagrams. For a fixed datum, let
$\mathsf{Atom}$ be the finite set of atoms it contains. A
[realization](Main.lean#L43) assigns boxes to some of these atoms.

```math
R : \mathsf{Atom} \rightharpoonup \mathsf{Box}
```

A [box](Main.lean#L27) has rational coordinates, width and height. In a
[well-formed realization](Main.lean#L69), every box has positive width and
height, and distinct atoms in the domain of $R$ have distinct, nonoverlapping
boxes. Write $\mathcal{R}_{\mathsf{wf}}$ for the set of such realizations.

[Selectors](Main.lean#L83) identify *which* atoms or pairs of atoms a rule
applies to. [Constraints](Main.lean#L285) determine which atoms appear and
*where* their boxes may appear. Selectors are evaluated on the full datum.
For instance, if both `size` and `hideAtom` select $a$, the first requires
a box for $a$ and the second forbids one. The two constraints
[conflict](Coverage.lean#L531).

Every endpoint selected by [`cyclic`](Main.lean#L267) must have a box.
With [at most two distinct atoms](Main.lean#L578), either direction allows
any placement of those boxes. For example, if the selector returns only
`(a, b)`, [hiding either atom](Coverage.lean#L541) makes the program
unsatisfiable. Only paths with at least three atoms impose a cyclic order.

A program $P$ is a finite set of constraints. A realization
[satisfies](Main.lean#L303) $P$ if it satisfies every constraint in $P$.

```math
R \models P \iff \forall c \in P.\; R \models c
```

A realization $R'$ [extends](Coverage.lean#L39) $R$, written
$R \sqsubseteq R'$, if they assign the same box to every atom in the
domain of $R$. A well-formed realization satisfying $P$ is
[maximal](Coverage.lean#L43) if no proper well-formed extension also
satisfies $P$. The spatial denotation of $P$ consists of its maximal
realizations.

```math
[\![P]\!] := \mathrm{Max}_{\sqsubseteq}
  \{\,R \in \mathcal{R}_{\mathsf{wf}} \mid R \models P\,\}
```

For example, suppose the datum contains two atoms, $a$ and $b$. A single
$2 \times 1$ box for $a$ satisfies `size(a, 2, 1)`. We can still add a box
for $b$. Once we add `hideAtom(b)`, the same one-box realization
[becomes maximal](Coverage.lean#L550).

In Lean, the spatial denotation on the finite atom set `A` is
[`D A P`](Coverage.lean#L47). It takes the maximal elements of
[`denotesOn A P`](Coverage.lean#L21). The notation `⟦P⟧` in `Main.lean`
refers to [`denotes P`](Main.lean#L307), before fixing the datum or taking
maximal elements.

## Theorems

The six results below are in [`Spytial.Spatial`](Spatial.lean).

### [Default Diagram](Spatial.lean#L24)

For every finite datum, the empty program denotes a nonempty set of
realizations, each assigning a box to every atom.

```math
[\![\emptyset]\!] =
  \{\,R \in \mathcal{R}_{\mathsf{wf}} \mid \mathrm{dom}\,R = \mathsf{Atom}\,\}
  \ne \emptyset
```

### [Atom Preservation](Spatial.lean#L29)

Let $H(P)$ be the set of atoms selected by `hideAtom` constraints in $P$.
Every realization in the denotation assigns boxes to exactly those atoms
the programmer has left visible. This includes atoms that no rule mentions.

```math
\forall R \in [\![P]\!].\quad
\mathrm{dom}\,R = \mathsf{Atom} \setminus H(P)
```

The [proof](Coverage.lean#L329) extends any satisfying realization by
placing the missing, unhidden atoms to the right of all existing boxes.
A [group boundary](Main.lean#L163) might extend that far, so the proof
first trims its right edge without excluding any member.

### [Refinement](Spatial.lean#L34)

Even when a programmer hides part of a value, the arrangement of the
remaining boxes must have been possible before they did so. We write
$X \sqsubseteq Y$ if every realization in $X$ [extends](Spatial.lean#L14) to one in $Y$.
Adding a constraint $c$ refines the program in this sense.

```math
[\![P \cup \{c\}]\!] \sqsubseteq [\![P]\!]
```

If $c$ leaves $H(P)$ unchanged, adding it eliminates precisely the
realizations that fail to satisfy it.

```math
[\![P \cup \{c\}]\!] = \{\,R \in [\![P]\!] \mid R \models c\,\}
```

If adding `hideAtom(S)` leaves the program satisfiable,
[removing the selected boxes](Coverage.lean#L428) from each earlier
realization gives exactly the new denotation.

### [Antimonotonicity](Spatial.lean#L41)

Refinement extends from individual constraints to entire programs.

```math
P \subseteq Q \quad\Longrightarrow\quad [\![Q]\!] \sqsubseteq [\![P]\!]
```

If $P \subseteq Q$ and $H(P) = H(Q)$, every realization in the
denotation of $Q$ also belongs to the denotation of $P$.

### [Composition](Spatial.lean#L52)

A programmer might combine a library author's specification $P$ with
a specification $Q$ of their own. Their [composition](Main.lean#L300)
$P \circ Q = P \cup Q$ [refines both](Spatial.lean#L46).

```math
[\![P \circ Q]\!] = \mathrm{Max}_{\sqsubseteq}
  \{\,R \in \mathcal{R}_{\mathsf{wf}} \mid R \models P \land R \models Q\,\}
```

We [intersect the satisfying realizations](Coverage.lean#L33) before
taking maximal elements. In the two-atom example, the maximal realizations
of `size(a, 2, 1)` and `hideAtom(b)` have different domains. Their
intersection is empty even though the composition has a realization.

The [full abstraction theorem](Main.lean#L492) uses all satisfying
realizations, including partial ones. Equality of maximal diagrams alone
does not guarantee that two programs can replace each other in a composition.
On a datum containing only $a$, the empty program and `group({a})` have
the same maximal diagrams. Adding `hideAtom(a)` to the empty program gives
the empty diagram. Adding it to the group makes the program unsatisfiable
because the group requires a box for $a$.

### [Unsatisfiability](Spatial.lean#L63)

A program has an empty denotation precisely when no well-formed realization
satisfies it. Adding constraints cannot resolve such a conflict.

```math
[\![P]\!] = \emptyset
\quad\iff\quad
\neg\exists R \in \mathcal{R}_{\mathsf{wf}}.\; R \models P
```

## Counterfactuals

Suppose `left` and `directlyRight` select the same pair of atoms.
The two orders conflict, but the horizontal alignment required by
`directlyRight` can [still hold](Counterfactuals.lean#L635). This is why
Spytial computes repairs over individual positional requirements.

Fix a satisfiable background program $B$ that includes size and visibility
constraints. The [translation](GlobalCounterfactuals.lean#L284) preserves
the spatial denotation for orientation, alignment, cyclic order and groups
with visible members. For groups of two or more atoms, every displayed
nonmember must lie strictly outside the group's
[tight bounding box](GroupBounds.lean#L77). All comparisons on a cyclic
path share one rotation. Changing the starting atom
[preserves satisfaction](CyclicRotation.lean#L81) and
[contributes no new requirements](GlobalCounterfactuals.lean#L135).

Each [feasibility check](GlobalCounterfactuals.lean#L43) can choose a new
realization of $B$ and new rotations. Given a conclusive feasibility test,
[QuickXplain](https://cdn.aaai.org/AAAI/2004/AAAI04-027.pdf) finds an
[irreducible infeasible subsystem](QuickXplain.lean#L103) (IIS). Removing
any one requirement from the IIS makes that subsystem feasible.
See also [Rodler’s correctness proof](https://doi.org/10.1007/s10462-022-10149-w).

Dropping only members of the reported IIS may leave another IIS intact.
A repair must [hit every IIS](QuickXplain.lean#L119). The search increases
the number of deletions allowed until it finds a feasible subset. At the
[first successful bound](GlobalCounterfactuals.lean#L85), every solution
retains a maximum number of requirements.

- [Coverage](GlobalCounterfactuals.lean#L70). The counterfactual diagram
  violates at least one requirement in every IIS.
- [Preservation](GlobalCounterfactuals.lean#L78). It satisfies every
  requirement that belongs to no IIS.

## Check the proofs

Install [elan](https://github.com/leanprover/elan), then run the check script
from the repository root. [lean-toolchain](lean-toolchain) pins Lean 4.24.0.

```sh
./check.sh
```

The script fetches the Mathlib cache, builds the project and reports the
axioms used by the main theorems. It fails if a checked theorem depends
on an unfinished proof (`sorryAx`).
[CyclicConjecture.lean](CyclicConjecture.lean) contains an open conjecture
about requiring both cyclic orders on the same selector. It is separate
from the default build.

To inspect the statements and the axioms used by a proof, save this as
`Check.lean` in the repository root and run `lake lean Check.lean`.

```lean
import GlobalCounterfactuals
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
#check cyclic_iff_of_at_most_two
#check cyclic_hide_conflict
#check Counterfactual.directlyRight_partial_keep
#check group_iff_tight
#check Counterfactual.Global.cycleRequirements_rotate
#check Counterfactual.Global.recovery
#print axioms Counterfactual.Global.recovery
```
