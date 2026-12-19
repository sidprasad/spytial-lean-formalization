import Main

/-!
# Atom coverage and refinement on a fixed datum

`denotesOn A P` contains the well-formed realizations of `P` on the finite datum `A`.
`D A P` takes the maximal ones. The proof of `coverage_iff_maximal` shows why
maximality suffices to give every unhidden atom a box, including atoms that
no selector mentions.
-/

namespace Spytial

variable {A : Finset Atom} {P Q : Program} {R R' T : Realization} {a : Atom}

/-- No boxes for atoms outside the datum. Missing atoms are allowed. -/
def OnDatum (A : Finset Atom) (R : Realization) : Prop :=
  ∀ a b, R a = some b → a ∈ A

/-- The well-formed realizations on `A` that satisfy every constraint in `P`. -/
def denotesOn (A : Finset Atom) (P : Program) : Set Realization :=
  denotes P ∩ {R | OnDatum A R}

theorem denotesOn_insert (A : Finset Atom) (P : Program) (C : Constraint) :
    denotesOn A (insert C P) = denotesOn A P ∩ {R | modelsC R C} := by
  ext R
  simp [denotesOn, denotes, modelsP, and_comm, and_left_comm]

theorem denotesOn_antimono (A : Finset Atom) (h : P ⊆ Q) :
    denotesOn A Q ⊆ denotesOn A P :=
  Set.inter_subset_inter_left _ (antimonotonicity h)

theorem denotesOn_compose (A : Finset Atom) (P Q : Program) :
    denotesOn A (compose P Q) = denotesOn A P ∩ denotesOn A Q := by
  unfold denotesOn
  rw [compose_eq_inter, Set.inter_inter_distrib_right]

/-- `R'` is a restriction of `R` if they agree on every atom in the domain of `R'`. -/
def Restricts (R' R : Realization) : Prop :=
  ∀ a b, R' a = some b → R a = some b

/-- A satisfying realization on `A` with no proper satisfying extension on `A`. -/
def MaximalOn (A : Finset Atom) (P : Program) (R : Realization) : Prop :=
  R ∈ denotesOn A P ∧ ∀ T ∈ denotesOn A P, Restricts R T → T = R

/-- The maximal realizations of `P` on `A`. -/
def D (A : Finset Atom) (P : Program) : Set Realization :=
  {R | MaximalOn A P R}

theorem D_subset_denotes (A : Finset Atom) (P : Program) : D A P ⊆ denotes P :=
  fun _ h => h.1.1

lemma onDatum_of_mem_D (h : R ∈ D A P) : OnDatum A R := h.1.2

/-! ## Visibility -/

/-- The atoms hidden by a single constraint. -/
def hiddenBy : Constraint → Finset Atom
  | .hideatom S => S
  | _ => ∅

def H (P : Program) : Finset Atom := P.biUnion hiddenBy

/-- A partial map with exactly the visible atoms as its domain. -/
def Covers (A : Finset Atom) (P : Program) (R : Realization) : Prop :=
  ∀ a, (∃ b, R a = some b) ↔ a ∈ A \ H P

private lemma Covers.onDatum (hc : Covers A P R) : OnDatum A R :=
  fun a b hb => (Finset.mem_sdiff.mp ((hc a).mp ⟨b, hb⟩)).1

lemma H_mono (h : P ⊆ Q) : H P ⊆ H Q :=
  Finset.biUnion_subset_biUnion_of_subset_left hiddenBy h

lemma mem_H_iff : a ∈ H P ↔ ∃ S, .hideatom S ∈ P ∧ a ∈ S := by
  constructor
  · intro ha
    obtain ⟨c, hq, hs⟩ := Finset.mem_biUnion.mp ha
    cases c <;> simp [hiddenBy] at hs
    exact ⟨_, hq, hs⟩
  · rintro ⟨S, hq, hs⟩
    exact Finset.mem_biUnion.mpr ⟨_, hq, hs⟩

lemma H_subset_atoms (P : Program) : H P ⊆ atoms_of_program P := by
  intro a ha
  obtain ⟨_, hq, hs⟩ := mem_H_iff.mp ha
  exact Finset.mem_biUnion.mpr ⟨_, hq, hs⟩

/-! ## Extending a realization on a finite datum

Choose a bound on the right edges of all existing boxes. A group boundary may
extend past that bound, so first trim its right edge. We can then put the missing
boxes to the right of the bound without placing any of them inside a group.
Atom identifiers determine the spacing between the new boxes.
-/

section Extension

variable {S : Finset Atom} {x : ℚ}

private def BoundedRight (R : Realization) (x : ℚ) : Prop :=
  ∀ a b, R a = some b → b.x_tl + b.width ≤ x

private lemma exists_bound (hdom : ∀ a b, R a = some b → a ∈ S) :
    ∃ x, BoundedRight R x := by
  let edge (a : Atom) := match R a with
    | some b => b.x_tl + b.width
    | none => 0
  obtain ⟨x, hx⟩ := (S.finite_toSet.image edge).bddAbove
  refine ⟨x, fun a b hb => hx ?_⟩
  exact ⟨a, hdom a b hb, by simp [edge, hb]⟩

private def fresh (x : ℚ) (a : Atom) : Box :=
  ⟨x + 1 + 2 * a.id, 0, 1, 1, by norm_num, by norm_num⟩

private lemma fresh_right (x : ℚ) (a : Atom) : x < (fresh x a).x_tl := by
  change x < x + 1 + 2 * (a.id : ℚ)
  linarith [Nat.cast_nonneg (α := ℚ) a.id]

private lemma fresh_leftOf {a b : Atom} (x : ℚ) (h : a.id < b.id) :
    leftOf (fresh x a) (fresh x b) := by
  have hd : (a.id : ℚ) + 1 ≤ b.id := by exact_mod_cast h
  simp only [leftOf, fresh]
  linarith

private def fill (R : Realization) (S : Finset Atom) (x : ℚ) : Realization :=
  fun a => match R a with
    | some b => some b
    | none => if a ∈ S then some (fresh x a) else none

private lemma fill_restricts (R : Realization) (S : Finset Atom) (x : ℚ) :
    Restricts R (fill R S x) := by
  intro a b hb
  simp [fill, hb]

private lemma fill_origin {b : Box} (hb : fill R S x a = some b) :
    R a = some b ∨ b = fresh x a := by
  cases h : R a with
  | some c => left; simpa [fill, h] using hb
  | none =>
    right
    by_cases ha : a ∈ S
    · simpa [fill, h, ha] using hb.symm
    · simp [fill, h, ha] at hb

private lemma fill_domain (hdom : ∀ a b, R a = some b → a ∈ S) (x : ℚ) (a : Atom) :
    (∃ b, fill R S x a = some b) ↔ a ∈ S := by
  cases h : R a with
  | some b => simp [fill, h, hdom a b h]
  | none => by_cases ha : a ∈ S <;> simp [fill, h, ha]

private lemma fill_WF (hw : R ∈ WF) (hx : BoundedRight R x) (S : Finset Atom) :
    fill R S x ∈ WF := by
  have sep : ∀ a c b d, a ≠ c → fill R S x a = some b → fill R S x c = some d →
      ¬ overlap b d := by
    intro a c b d hac hb hd ho
    rcases fill_origin hb with hb | rfl <;> rcases fill_origin hd with hd | rfl
    · exact hw.2.1 a c b d hac hb hd ho
    · exact (not_lt_of_ge ((hx a b hb).trans (fresh_right x c).le)) ho.1.2
    · exact (not_lt_of_ge ((hx c d hd).trans (fresh_right x a).le)) ho.1.1
    · have hne : a.id ≠ c.id := fun he => hac (congrArg Atom.mk he)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (not_lt_of_ge (fresh_leftOf x h).le) ho.1.2
      · exact (not_lt_of_ge (fresh_leftOf x h).le) ho.1.1
  refine ⟨fun _ b _ => ⟨b.width_pos, b.height_pos⟩, sep, ?_⟩
  intro a c b hac hb hc
  apply sep a c b b hac hb hc
  simp [overlap, b.width_pos, b.height_pos]

private def cap (x : ℚ) (g : GroupBoundary) : GroupBoundary :=
  {g with x_br := min g.x_br x}

/-- Capping the right edge never cuts through a member or brings an old outsider
inside. Newly placed boxes are strictly to the right of the capped boundary. -/
private lemma fill_group (hx : BoundedRight R x) (S : Finset Atom)
    {M : Set Atom} {g : GroupBoundary} (h : groupFits R M g) :
    groupFits (fill R S x) M (cap x g) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, hl, ht, hr, hd⟩ := h.1 a ha
    exact ⟨b, fill_restricts R S x a b hb, hl, ht, le_min hr (hx a b hb), hd⟩
  · intro hM a ha b hb
    rcases fill_origin hb with old | rfl
    · rcases h.2 hM a ha b old with left | right | vertical
      · exact .inl left
      · exact .inr (.inl (lt_of_le_of_lt (min_le_left _ _) right))
      · exact .inr (.inr vertical)
    · exact .inr (.inl (lt_of_le_of_lt (min_le_right _ _) (fresh_right x a)))

end Extension

/-! ## Preservation of constraints

When extending `R`, take `T = R`. When restricting `R`, take any `T` satisfying the same program.
Each required atom has a box in both realizations. `U` keeps `R`'s box at every such atom.
We check group boundaries and the absence of hidden atoms separately.
-/

section Preservation

variable {U : Realization}
variable (keep : ∀ a b c, R a = some b → T a = some c → U a = some b)
include keep

private lemma keep_lift₁ {S : Selector₁} {p : Box → Prop}
    (h : lift₁ R S p) (ht : lift₁ T S p) : lift₁ U S p := by
  intro a ha
  obtain ⟨b, hb, hp⟩ := h ha
  obtain ⟨c, hc, _⟩ := ht ha
  exact ⟨b, keep a b c hb hc, hp⟩

private lemma keep_lift₂ {X : Selector₂} {p : Box → Box → Prop}
    (h : lift₂ R X p) (ht : lift₂ T X p) : lift₂ U X p := by
  intro a c hac
  obtain ⟨b, d, hb, hd, hp⟩ := h hac
  obtain ⟨u, v, hu, hv, _⟩ := ht hac
  exact ⟨b, d, keep a b u hb hu, keep c d v hd hv, hp⟩

private lemma keep_pairs {L : List Atom} {k j : ℕ}
    (h : allPairs_ok R L k) (ht : allPairs_ok T L j) : allPairs_ok U L k := by
  refine ⟨h.1, ?_⟩
  intro i m him hm
  obtain ⟨⟨b, d, hb, hd, hh⟩, ⟨u, v, hu, hv, hvrel⟩⟩ := h.2 i m him hm
  obtain ⟨⟨x, y, hx, hy, _⟩, _⟩ := ht.2 i m him hm
  exact ⟨⟨b, d, keep _ b x hb hx, keep _ d y hd hy, hh⟩,
         ⟨u, v, keep _ u x hu hx, keep _ v y hv hy, hvrel⟩⟩

/-- Keep every selected box, then reuse the rotation from `R` on each long path. -/
private lemma keep_cyclic {X : Selector₂} {rot : Rotation}
    (h : sat_cyclic R X rot) (ht : sat_cyclic T X rot) : sat_cyclic U X rot := by
  constructor
  · intro a ha
    obtain ⟨b, hb⟩ := h.1 a ha
    obtain ⟨c, hc⟩ := ht.1 a ha
    exact ⟨b, keep a b c hb hc⟩
  · intro L hL path hn
    obtain ⟨k, hk, hp⟩ := h.2 L hL hn
    obtain ⟨_, _, ht'⟩ := ht.2 L hL hn
    exact ⟨k, hk, keep_pairs keep hp ht'⟩

private lemma keep_models (h : modelsP R P) (ht : modelsP T P)
    (boundary : GroupBoundary → GroupBoundary)
    (group : ∀ {M g t}, groupFits R M g → groupFits T M t → groupFits U M (boundary g))
    (hide : ∀ S, .hideatom S ∈ P → sat_hide U S) : modelsP U P := by
  intro c hq
  have hc := h c hq
  have tc := ht c hq
  cases c with
  | orientation X d => cases d <;> exact fun _ _ hab => keep_lift₂ keep hc tc hab
  | align X d => cases d <;> exact fun _ _ hab => keep_lift₂ keep hc tc hab
  | size w t S => exact fun _ ha => keep_lift₁ keep hc tc ha
  | cyclic X rot => exact keep_cyclic keep hc tc
  | group₁ S =>
    obtain ⟨g, hg⟩ := hc
    obtain ⟨t, ht⟩ := tc
    exact ⟨boundary g, group hg ht⟩
  | group₂ X _ =>
    obtain ⟨fam, hf⟩ := hc
    obtain ⟨_, ht⟩ := tc
    exact ⟨fun k => boundary (fam k), fun k hk => group (hf k hk) (ht k hk)⟩
  | hideatom S => exact hide S hq

end Preservation

private lemma fill_models {x : ℚ} (hx : BoundedRight R x)
    (hdom : ∀ a b, R a = some b → a ∈ A \ H P) (h : modelsP R P) :
    modelsP (fill R (A \ H P) x) P := by
  refine keep_models (fun a b _ hb _ => fill_restricts R _ x a b hb) h h (cap x)
    (fun hg _ => fill_group hx _ hg) ?_
  intro S hq a ha
  have hh : a ∈ H P := Finset.mem_biUnion.mpr ⟨_, hq, ha⟩
  by_contra hn
  have hv := (fill_domain hdom x a).mp (Option.ne_none_iff_exists'.mp hn)
  exact (Finset.mem_sdiff.mp hv).2 hh

/-- If `R` and `T` satisfy `P`, deleting any subset of `R`'s boxes outside the domain
of `T` preserves satisfaction of `P`. -/
theorem modelsP_restrict (h : modelsP R P) (ht : modelsP T P) (hr : Restricts R' R)
    (keep : ∀ a b, T a = some b → R' a = R a) : modelsP R' P := by
  refine keep_models (fun a _ c hb hc => (keep a c hc).trans hb) h ht id ?_ ?_
  · intro M g t hg ht
    constructor
    · intro a ha
      obtain ⟨b, hb, hp⟩ := hg.1 a ha
      obtain ⟨c, hc, _⟩ := ht.1 a ha
      exact ⟨b, (keep a c hc).trans hb, hp⟩
    · exact fun hM a ha b hb => hg.2 hM a ha b (hr a b hb)
  · intro S hs a ha
    by_contra hn
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
    exact Option.noConfusion ((hr a b hb).symm.trans (h _ hs a ha))

/-! ## Atom coverage -/

private lemma visible_of_models (h : R ∈ denotes P) (hd : OnDatum A R)
    (a : Atom) (b : Box) (hb : R a = some b) : a ∈ A \ H P := by
  refine Finset.mem_sdiff.mpr ⟨hd a b hb, ?_⟩
  intro ha
  obtain ⟨_, hq, hs⟩ := mem_H_iff.mp ha
  exact Option.noConfusion (hb.symm.trans (h.2 _ hq a hs))

private lemma complete_covered (h : R ∈ denotesOn A P) :
    ∃ T ∈ denotes P, Covers A P T ∧ Restricts R T := by
  have hdom := visible_of_models h.1 h.2
  obtain ⟨x, hx⟩ := exists_bound hdom
  exact ⟨fill R (A \ H P) x, ⟨fill_WF h.1.1 hx _, fill_models hx hdom h.1.2⟩,
    fill_domain hdom x, fill_restricts R _ x⟩

/-- A satisfying realization on `A` is maximal exactly when its domain is `A ∖ H P`. -/
theorem coverage_iff_maximal : R ∈ denotes P ∧ Covers A P R ↔ R ∈ D A P := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨⟨h, hc.onDatum⟩, ?_⟩
    intro T ht hr
    funext a
    cases ha : R a with
    | some b => exact hr a b ha
    | none =>
      cases hb : T a with
      | none => rfl
      | some b =>
        obtain ⟨_, he⟩ := (hc a).mpr (visible_of_models ht.1 ht.2 a b hb)
        simp [ha] at he
  · rintro ⟨h, hmax⟩
    obtain ⟨T, ht, hc, hr⟩ := complete_covered h
    exact ⟨h.1, hmax T ⟨ht, hc.onDatum⟩ hr ▸ hc⟩

/-- Every satisfying realization on the datum extends to a maximal one
without moving or resizing any existing box. -/
theorem complete_coverage (h : R ∈ denotes P) (hd : OnDatum A R) :
    ∃ T ∈ D A P, Restricts R T := by
  obtain ⟨T, ht, hc, hr⟩ := complete_covered ⟨h, hd⟩
  exact ⟨T, coverage_iff_maximal.mp ⟨ht, hc⟩, hr⟩

/-- A program has a maximal realization on `A` iff it has a satisfying realization on `A`. -/
theorem D_eq_empty_iff (A : Finset Atom) (P : Program) :
    D A P = ∅ ↔ denotesOn A P = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hn R h
    obtain ⟨T, ht, _⟩ := complete_coverage h.1 h.2
    exact hn T ht
  · exact fun hn R h => hn R h.1

theorem covered_visible_iff (h : R ∈ D A P) (a : Atom) :
    (∃ b, R a = some b) ↔ a ∈ A ∧ a ∉ H P :=
  ((coverage_iff_maximal.mpr h).2 a).trans Finset.mem_sdiff

theorem covered_none_iff (h : R ∈ D A P) (a : Atom) :
    R a = none ↔ a ∉ A ∨ a ∈ H P := by
  rw [← not_iff_not]
  change R a ≠ none ↔ _
  rw [Option.ne_none_iff_exists', covered_visible_iff h]
  simp

/-- A maximal realization omits an atom of the datum iff some hide rule selects it. -/
theorem omitted_iff_hidden (h : R ∈ D A P) (ha : a ∈ A) :
    R a = none ↔ ∃ S, .hideatom S ∈ P ∧ a ∈ S := by
  simp only [covered_none_iff h, ha, not_true_eq_false, false_or, mem_H_iff]

/-- In maximal realizations, adding a hide rule removes exactly the selected atoms
that were still visible, even when hide selectors overlap. -/
theorem hide_effect (h : R ∈ D A P) {S : Selector₁}
    (h' : R' ∈ D A (insert (.hideatom S) P)) (a : Atom) :
    R' a = none ↔ R a = none ∨ a ∈ S := by
  rw [covered_none_iff h', covered_none_iff h]
  simp [H, hiddenBy, or_comm, or_left_comm]

/-- Even an atom that no selector mentions gets a box in a maximal realization. -/
theorem unmentioned_visible (h : R ∈ D A P) (ha : a ∈ A) (hu : a ∉ atoms_of_program P) :
    ∃ b, R a = some b :=
  (covered_visible_iff h a).mpr ⟨ha, fun hm => hu (H_subset_atoms P hm)⟩

/-- In a maximal realization, an atom of the datum has a box with positive width
and height if and only if no hide rule selects it. -/
theorem atom_coverage (hm : MaximalOn A P R) (ha : a ∈ A) :
    (∃ b, R a = some b ∧ 0 < b.width ∧ 0 < b.height) ↔
      ∀ S, .hideatom S ∈ P → a ∉ S := by
  simp only [Box.width_pos, Box.height_pos, and_true, covered_visible_iff hm, ha, true_and,
    mem_H_iff, not_exists, not_and]

theorem D_unsat_iff (A : Finset Atom) (P : Program) :
    D A P = ∅ ↔ ∀ R ∈ WF, Covers A P R → ¬ modelsP R P := by
  simp only [Set.eq_empty_iff_forall_notMem, ← coverage_iff_maximal, denotes, Set.mem_setOf]
  exact ⟨fun h R hw hc hs => h R ⟨⟨hw, hs⟩, hc⟩, fun h R hR => h R hR.1.1 hR.2 hR.1.2⟩

/-! ## Refinement of maximal realizations -/

/-- If `P ⊆ Q`, every maximal realization of `Q` is a restriction of some maximal
realization of `P`. All retained boxes keep their coordinates and dimensions. -/
theorem covered_refinement (A : Finset Atom) (h : P ⊆ Q) :
    ∀ R' ∈ D A Q, ∃ R ∈ D A P, Restricts R' R := by
  intro R' hR
  exact complete_coverage (antimonotonicity h (D_subset_denotes A Q hR)) (onDatum_of_mem_D hR)

/-- If visibility is unchanged, adding constraints preserves ordinary inclusion. -/
theorem D_subset_of_same_visibility (h : P ⊆ Q) (he : A \ H P = A \ H Q) :
    D A Q ⊆ D A P := by
  intro R hR
  obtain ⟨hr, hc⟩ := coverage_iff_maximal.mpr hR
  exact coverage_iff_maximal.mp ⟨antimonotonicity h hr, by simpa only [Covers, he] using hc⟩

theorem D_subset_of_same_hidden (A : Finset Atom) (h : P ⊆ Q) (he : H P = H Q) :
    D A Q ⊆ D A P :=
  D_subset_of_same_visibility h (by rw [he])

/-- If visibility is unchanged, the maximal realizations are exactly those of `P` satisfying `C`. -/
theorem D_insert_of_same_visibility {C : Constraint}
    (he : A \ H P = A \ H (insert C P)) :
    D A (insert C P) = D A P ∩ {R | modelsC R C} := by
  ext R
  simp [← coverage_iff_maximal, Covers, he, denotes, modelsP, and_comm, and_left_comm]

theorem D_insert_size (A : Finset Atom) (P : Program) (w t : PosRat) (S : Selector₁) :
    D A (insert (.size w t S) P) = D A P ∩ {R | sat_size R w t S} :=
  D_insert_of_same_visibility (by simp [H, hiddenBy])

/-- Remove the boxes for atoms in `S` and leave all other boxes in place. -/
def restrictAway (S : Selector₁) (R : Realization) : Realization :=
  fun a => if a ∈ S then none else R a

private lemma Restricts.wf (hr : Restricts R' R) (h : R ∈ WF) : R' ∈ WF :=
  ⟨fun a b hb => h.1 a b (hr a b hb),
   fun a c b d hac hb hd => h.2.1 a c b d hac (hr a b hb) (hr c d hd),
   fun a c b hac hb hd => h.2.2 a c b hac (hr a b hb) (hr c b hd)⟩

/-- If adding `hideatom S` leaves the program satisfiable on `A`, its maximal realizations
are exactly the restrictions of the maximal realizations of `P` to atoms outside `S`. -/
theorem D_insert_hide {S : Selector₁} (hs : (denotesOn A (insert (.hideatom S) P)).Nonempty) :
    D A (insert (.hideatom S) P) = restrictAway S '' D A P := by
  ext R'
  constructor
  · intro hR'
    obtain ⟨R, hR, hr⟩ := covered_refinement A (Finset.subset_insert _ _) R' hR'
    refine ⟨R, hR, ?_⟩
    funext a
    by_cases ha : a ∈ S
    · simp [restrictAway, ha, (hide_effect hR hR' a).mpr (.inr ha)]
    · simp only [restrictAway, if_neg ha]
      cases hb : R' a with
      | none => exact ((hide_effect hR hR' a).mp hb).resolve_right ha
      | some b => exact hr a b hb
  · rintro ⟨R, hR, rfl⟩
    rw [denotesOn_insert] at hs
    obtain ⟨T, ⟨⟨_, ht⟩, _⟩, hide⟩ := hs
    have hr : Restricts (restrictAway S R) R := by
      intro a b hb
      by_cases ha : a ∈ S <;> simp [restrictAway, ha] at hb
      exact hb
    have keep : ∀ a b, T a = some b → restrictAway S R a = R a := by
      intro a b hb
      have ha : a ∉ S := fun ha => Option.noConfusion (hb.symm.trans (hide a ha))
      simp [restrictAway, ha]
    obtain ⟨⟨hw, hm⟩, hc⟩ := coverage_iff_maximal.mpr hR
    apply coverage_iff_maximal.mp
    refine ⟨⟨hr.wf hw, ?_⟩, ?_⟩
    · have h := modelsP_restrict hm ht hr keep
      simp only [modelsP, Finset.forall_mem_insert]
      exact ⟨fun a ha => if_pos ha, h⟩
    · intro a
      by_cases ha : a ∈ S <;> simp [restrictAway, ha, hc a, H, hiddenBy]

/-! ## The empty program and visibility examples -/

theorem D_empty (A : Finset Atom) :
    D A ∅ = {R | R ∈ WF ∧ ∀ a, (∃ b, R a = some b) ↔ a ∈ A} := by
  ext R
  simp [← coverage_iff_maximal, denotes, modelsP, Covers, H]

def blank : Realization := fun _ => none

lemma blank_WF : blank ∈ WF := by simp [WF, well_formed, blank]

/-- The empty program has a maximal realization on every finite datum, including the empty one. -/
theorem D_empty_nonempty (A : Finset Atom) : (D A ∅).Nonempty := by
  have hblank : blank ∈ denotes ∅ := denotes_empty.symm ▸ blank_WF
  obtain ⟨R, hR, _⟩ := complete_coverage (A := A) hblank (by simp [OnDatum, blank])
  exact ⟨R, hR⟩

theorem blank_not_default (h : A.Nonempty) : blank ∉ D A ∅ := by
  obtain ⟨a, ha⟩ := h
  intro hb
  rw [D_empty] at hb
  simpa [blank] using (hb.2 a).mpr ha

/-- The maximal realizations of a single hide rule on `A` are those of the empty
program on the remaining atoms. -/
theorem D_hide (A : Finset Atom) (S : Selector₁) :
    D A {.hideatom S} = D (A \ S) ∅ := by
  rw [D_empty]
  ext R
  rw [← coverage_iff_maximal]
  constructor
  · intro h
    exact ⟨h.1.1, by simpa [Covers, H, hiddenBy] using h.2⟩
  · rintro ⟨hw, hd⟩
    refine ⟨⟨hw, ?_⟩, by simpa [Covers, H, hiddenBy] using hd⟩
    simp only [modelsP, Finset.mem_singleton, forall_eq, modelsC, sat_hide]
    intro a ha
    by_contra hn
    exact (Finset.mem_sdiff.mp ((hd a).mp (Option.ne_none_iff_exists'.mp hn))).2 ha

/-- Adding one hide rule can break ordinary inclusion even on a singleton datum. -/
theorem hide_singleton (a : Atom) :
    D {a} {.hideatom {a}} = {blank} := by
  ext R
  constructor
  · intro hR
    show R = blank
    funext c
    apply (covered_none_iff hR c).mpr
    by_cases hc : c = a <;> simp [H, hiddenBy, hc]
  · rintro (rfl : R = blank)
    refine coverage_iff_maximal.mp ⟨⟨blank_WF, ?_⟩, ?_⟩
    · simp [modelsP, modelsC, sat_hide, blank]
    · simp [Covers, H, hiddenBy, blank]

theorem hide_breaks_inclusion (a : Atom) :
    ¬ D {a} {.hideatom {a}} ⊆ D {a} ∅ := by
  rw [hide_singleton]
  exact fun h => blank_not_default (Finset.singleton_nonempty a) (h (Set.mem_singleton blank))

/-- Hiding one of two atoms leaves a box for the unmentioned one. -/
theorem hide_one_of_two {a c : Atom} (hne : c ≠ a) :
    ∃ R ∈ D {a, c} {.hideatom {a}}, R a = none ∧ ∃ b, R c = some b := by
  rw [D_hide]
  obtain ⟨R, hR⟩ := D_empty_nonempty ({a, c} \ {a})
  exact ⟨R, hR, (covered_none_iff hR a).mpr (by simp),
    (covered_visible_iff hR c).mpr (by simp [hne, H])⟩

/-- A rule cannot use the box of a hidden atom. -/
theorem required_hide_conflict {c : Constraint}
    (hc : c ∈ P) (ha : a ∈ requiredAtoms c) (hidden : a ∈ H P) : D A P = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro R hR
  have boxes := (hR.1.1.2 _ hc).definedOn
  exact ((covered_visible_iff hR a).mp (boxes a ha)).2 hidden

/-- Sizing and hiding the same atom makes the program unsatisfiable. -/
theorem size_hide_conflict {w t : PosRat} {S T : Selector₁}
    (hs : .size w t S ∈ P) (hh : .hideatom T ∈ P)
    (has : a ∈ S) (hat : a ∈ T) : D A P = ∅ :=
  required_hide_conflict hs has (mem_H_iff.mpr ⟨T, hh, hat⟩)

/-- Hiding either endpoint of any selected pair conflicts with a cyclic constraint,
even if the selector produces no path of length three. -/
theorem cyclic_hide_conflict {X : Selector₂} {rot : Rotation}
    (hc : .cyclic X rot ∈ P) (ha : a ∈ endpoints X) (hidden : a ∈ H P) : D A P = ∅ :=
  required_hide_conflict hc ha hidden

/-- A single 2 × 1 box for `a` satisfies the size rule. This realization becomes
maximal when `b` is hidden. It is the restriction of a maximal realization with both boxes. -/
theorem size_then_hide {a b : Atom} (hab : a ≠ b) :
    let A : Finset Atom := {a, b}
    let P : Program := {.size ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ {a}}
    let Q := insert (.hideatom {b}) P
    blank ∈ denotesOn A ∅ ∧ blank ∉ D A ∅ ∧
    ∃ T ∈ denotesOn A P, T b = none ∧ T ∉ D A P ∧ T ∈ D A Q ∧
      ∃ R ∈ D A P, R ∈ D A ∅ ∧ R b ≠ none ∧ restrictAway {b} R = T := by
  intro A P Q
  let box : Box := ⟨0, 0, 2, 1, by norm_num, by norm_num⟩
  let T : Realization := fun x => if x = a then some box else none
  have hw : T ∈ WF := by
    simp [WF, well_formed, T, box]
    grind
  have hp : T ∈ denotesOn A P := by
    simp [denotesOn, denotes, hw, modelsP, modelsC, sat_size, lift₁, OnDatum, P, A, T, box]
  have hq : T ∈ D A Q := by
    refine coverage_iff_maximal.mp ⟨⟨hw, ?_⟩, ?_⟩
    · simp only [Q, modelsP, Finset.forall_mem_insert]
      exact ⟨by simp [modelsC, sat_hide, T, hab.symm], hp.1.2⟩
    · intro x
      by_cases hx : x = a <;> simp [T, hx, A, Q, P, H, hiddenBy, hab]
  have vis (R) (hr : R ∈ D A P) : R b ≠ none := by
    simp [covered_none_iff hr, A, P, H, hiddenBy]
  have hb : T b = none := by simp [T, hab.symm]
  obtain ⟨R, hr, he⟩ := (D_insert_hide ⟨T, hq.1⟩) ▸ hq
  refine ⟨⟨denotes_empty.symm ▸ blank_WF, by simp [OnDatum, blank]⟩,
    blank_not_default (by simp [A]), T, hp, hb, fun h => vis T h hb, hq, R, hr, ?_, vis R hr, he⟩
  exact D_subset_of_same_visibility (Finset.empty_subset P) (by simp [P, H, hiddenBy]) hr

end Spytial
