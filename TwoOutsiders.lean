import GlobalCounterfactuals

/-!
# Two outsiders, one repair

The group contains a and c. Both b and d must lie horizontally between a and c.
The two alignments put a, b and d on the same row. Removing the alignment of a
with b frees both outsiders to move above the group, still on the same row.
-/

namespace Spytial.Counterfactual.Global.TwoOutsiders

open Requirement

def a : Atom := ⟨0⟩
def b : Atom := ⟨1⟩
def c : Atom := ⟨3⟩
def d : Atom := ⟨2⟩
def datum : Finset Atom := {a, b, c, d}

def program : Program :=
  {.orientation {(a, b), (b, c), (a, d), (d, c)} .right,
   .align {(a, b), (b, d)} .horizontal, .group₁ {a, c}}

def shared : Requirement := fact (.aligned_h a b)

def viaB : Finset Requirement :=
  {fact (.left a b), fact (.left b c), outsideGroup {a, c} b}

def viaD : Finset Requirement :=
  {fact (.left a d), fact (.left d c), outsideGroup {a, c} d, fact (.aligned_h b d)}

def problem := insert shared (viaB ∪ viaD)

theorem translation : translate datum ∅ program = problem := by decide +kernel

theorem eight_requirements : problem.card = 8 := by decide +kernel

/-- Four unit boxes. The endpoints of the group stay at (0,0) and (6,0). -/
private def boxes (bx by' dx dy : ℚ) (x : Atom) : Box :=
  ⟨if x = a then 0 else if x = b then bx else if x = c then 6 else dx,
   if x = b then by' else if x = d then dy else 0, 1, 1, by norm_num, by norm_num⟩

private def draw (f : Atom → Box) : Realization :=
  fun x => if x ∈ datum then some (f x) else none

def diagram := draw (boxes 2 (-2) 4 (-2))

private def witness : Witness :=
  ⟨fun _ => 0, fun S => if S = {a, c} then ⟨0, 0, 7, 1⟩ else ⟨-2, -2, 9, 1⟩⟩

private def Admissible (f : Atom → Box) : Prop :=
  (∀ x ∈ datum, ∀ y ∈ datum, x ≠ y → ¬ overlap (f x) (f y)) ∧
  (∀ x ∈ datum, contains ⟨-2, -2, 9, 1⟩ (f x)) ∧
  (∀ x ∈ ({a, c} : Finset Atom), contains ⟨0, 0, 7, 1⟩ (f x))

private instance (f : Atom → Box) : Decidable (Admissible f) := by
  unfold Admissible contains overlap
  infer_instance

private lemma realizes {f : Atom → Box} {M : Finset Requirement} (ok : Admissible f)
    (sat : ∀ u ∈ M, Holds (draw f) witness u) : Realizes datum ∅ M (draw f) witness := by
  have atBox {x : Atom} {p : Box} (h : draw f x = some p) : x ∈ datum ∧ f x = p := by
    simpa [draw] using h
  refine ⟨?_, ?_, sat⟩
  · rw [D_empty]
    refine ⟨⟨fun _ p _ => ⟨p.width_pos, p.height_pos⟩, ?_, ?_⟩, ?_⟩
    · intro x y p q ne hx hy
      obtain ⟨mx, rfl⟩ := atBox hx
      obtain ⟨my, rfl⟩ := atBox hy
      exact ok.1 x mx y my ne
    · intro x y p ne hx hy
      obtain ⟨mx, rfl⟩ := atBox hx
      obtain ⟨my, eq⟩ := atBox hy
      apply ok.1 x mx y my ne
      rw [eq]
      simp [overlap, (f x).width_pos, (f x).height_pos]
    · simp [draw]
  · intro S x hx p hp
    obtain ⟨mx, rfl⟩ := atBox hp
    simp only [witness]
    split
    · rename_i eq
      exact ok.2.2 x (eq ▸ hx)
    · exact ok.2.1 x mx

private lemma repaired : Realizes datum ∅ (problem \ {shared}) diagram witness := by
  apply realizes
  · decide +kernel
  · have h : problem \ {shared} = viaB ∪ viaD := by decide +kernel
    rw [h, Finset.forall_mem_union]
    norm_num [viaB, viaD, Finset.forall_mem_insert, Holds, holds, lift₂, draw,
      datum, boxes, witness, outside, leftOf, aligned_h, a, b, c, d]

private lemma between {R : Realization} {w : Witness} {x : Atom} (hw : w.Valid R)
    (ax : Holds R w (fact (.left a x))) (xc : Holds R w (fact (.left x c)))
    (same : Holds R w (fact (.aligned_h a x))) :
    ¬ Holds R w (outsideGroup {a, c} x) := by
  obtain ⟨l, m, hl, hm, lm⟩ := ax (Finset.mem_singleton_self _)
  obtain ⟨m', r, hm', hr, mr⟩ := xc (Finset.mem_singleton_self _)
  obtain ⟨l', m'', hl', hm'', row⟩ := same (Finset.mem_singleton_self _)
  rw [hl] at hl'; cases hl'
  rw [hm] at hm' hm''; cases hm'; cases hm''
  obtain ⟨lx, ly, _, ly'⟩ := hw {a, c} a (by simp) l hl
  obtain ⟨_, _, rx, _⟩ := hw {a, c} c (by simp) r hr
  unfold leftOf at lm mr
  unfold aligned_h at row
  intro out
  rcases out m hm with h | h | h | h <;>
    linarith [l.width_pos, l.height_pos, m.width_pos, m.height_pos, r.width_pos]

private theorem conflict_b : ¬ Feasible datum ∅ (insert shared viaB) := by
  rintro ⟨R, w, _, hw, sat⟩
  simp only [viaB, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at sat
  exact between hw sat.2.1 sat.2.2.1 sat.1 sat.2.2.2

private theorem conflict_d : ¬ Feasible datum ∅ (insert shared viaD) := by
  rintro ⟨R, w, _, hw, sat⟩
  simp only [viaD, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at sat
  obtain ⟨ab, ad, dc, out, bd⟩ := sat
  apply between hw ad dc _ out
  obtain ⟨l, m, hl, hm, lm⟩ := ab (Finset.mem_singleton_self _)
  obtain ⟨m', n, hm', hn, mn⟩ := bd (Finset.mem_singleton_self _)
  rw [hm] at hm'; cases hm'
  intro x y h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
  exact ⟨l, n, hl, hn, Eq.trans lm mn⟩

private lemma all_erase {S : Finset Requirement} {x : Requirement} {p : Requirement → Prop} :
    (∀ u ∈ S.erase x, p u) ↔ ∀ u ∈ S, u ≠ x → p u :=
  ⟨fun h u hu ne => h u (Finset.mem_erase.mpr ⟨ne, hu⟩),
    fun h u hu => h u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1⟩

/-- Each deletion from the first conflict can be witnessed by changing b's position. -/
theorem iis_b : IsIIS (Feasible datum ∅) problem (insert shared viaB) := by
  refine ⟨by decide +kernel, conflict_b, ?_⟩
  intro u hu
  simp only [viaB, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact feasible_mono (by decide +kernel)
      (show Feasible datum ∅ (problem \ {shared}) from ⟨diagram, witness, repaired⟩)
  case' inr.inl => refine ⟨_, _, realizes (f := boxes (-2) 0 4 0) ?_ ?_⟩
  case' inr.inr.inl => refine ⟨_, _, realizes (f := boxes 8 0 4 0) ?_ ?_⟩
  case' inr.inr.inr => refine ⟨_, _, realizes (f := boxes 2 0 4 0) ?_ ?_⟩
  all_goals first
    | decide +kernel
    | rw [all_erase]
      norm_num [Finset.forall_mem_insert, viaB, shared, Holds, holds, lift₂,
        draw, datum, boxes, witness, outside, leftOf, aligned_h, a, b, c, d]

/-- The second conflict also needs the alignment of b with d. -/
theorem iis_d : IsIIS (Feasible datum ∅) problem (insert shared viaD) := by
  refine ⟨by decide +kernel, conflict_d, ?_⟩
  intro u hu
  simp only [viaD, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact feasible_mono (by decide +kernel)
      (show Feasible datum ∅ (problem \ {shared}) from ⟨diagram, witness, repaired⟩)
  case' inr.inl => refine ⟨_, _, realizes (f := boxes 2 0 (-2) 0) ?_ ?_⟩
  case' inr.inr.inl => refine ⟨_, _, realizes (f := boxes 2 0 8 0) ?_ ?_⟩
  case' inr.inr.inr.inl => refine ⟨_, _, realizes (f := boxes 2 0 4 0) ?_ ?_⟩
  case' inr.inr.inr.inr => refine ⟨_, _, realizes (f := boxes 2 0 4 (-2)) ?_ ?_⟩
  all_goals first
    | decide +kernel
    | rw [all_erase]
      norm_num [Finset.forall_mem_insert, viaD, shared, Holds, holds, lift₂,
        draw, datum, boxes, witness, outside, leftOf, aligned_h, a, b, c, d]

theorem minimum : IsMinimumRepair (Feasible datum ∅) problem {shared} := by
  refine ⟨⟨by simp [problem], diagram, witness, repaired⟩, fun E repair => ?_⟩
  obtain ⟨u, _, hu⟩ :=
    (repair_iff_hits_every_iis feasible_mono repair.1).mp repair _ iis_b
  rw [Finset.card_singleton]
  exact Finset.card_pos.mpr ⟨u, hu⟩

/-- Both conflicts must be hit. The alignment of a and b is their only common member. -/
theorem unique_repair {E : Finset Requirement} :
    IsMinimumRepair (Feasible datum ∅) problem E ↔ E = {shared} := by
  refine ⟨fun best => ?_, fun eq => eq.symm ▸ minimum⟩
  have one : E.card = 1 :=
    (best.2 _ minimum.1).antisymm (minimum.2 _ best.1) |>.trans (Finset.card_singleton _)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp one
  have hits := (repair_iff_hits_every_iis feasible_mono best.1.1).mp best.1
  obtain ⟨u, hu, hx⟩ := hits _ iis_b
  obtain ⟨v, hv, hy⟩ := hits _ iis_d
  have common : insert shared viaB ∩ insert shared viaD = {shared} := by decide +kernel
  rw [Finset.mem_singleton] at hx hy
  subst u v
  have h := Finset.mem_inter.mpr ⟨hu, hv⟩
  rw [common, Finset.mem_singleton] at h
  rw [h]

theorem counterfactual : IsCounterfactual datum ∅ (translate datum ∅ program) diagram := by
  rw [translation]
  have sub : {shared} ⊆ problem := by simp [problem]
  refine ⟨fun h => conflict_b (feasible_mono (by decide +kernel) h),
    problem \ {shared}, witness, ?_, repaired⟩
  apply (maximum_iff_minimum_repair Finset.sdiff_subset).mpr
  rw [Finset.sdiff_sdiff_eq_self sub, unique_repair]

end Spytial.Counterfactual.Global.TwoOutsiders
