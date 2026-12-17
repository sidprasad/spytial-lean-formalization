import Main
import Mathlib.Data.List.Rotate

/-!
# A directed fragment has no distinguished starting atom

Changing the start by s steps just adds s to the shared rotation, modulo the fragment
length. This lets explanation and repair count cyclically shifted copies only once.
-/

namespace Spytial.Counterfactual.Global

variable {L T : List Atom} {R : Realization}

/-- Choose a common indexing of every cyclic shift of a fragment. -/
noncomputable def representative (L : List Atom) : List Atom :=
  (Quotient.mk (List.IsRotated.setoid Atom) L).out

theorem representative_rotated (L : List Atom) : List.IsRotated (representative L) L :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (List.IsRotated.setoid Atom) L))

theorem representative_eq (h : List.IsRotated L T) : representative L = representative T :=
  congrArg Quotient.out (Quotient.sound (s := List.IsRotated.setoid Atom) h)

private lemma periodic_mod {f : ℝ → ℝ} (period : Function.Periodic f (2 * Real.pi))
    {n : ℕ} (hn : 0 < n) (p : ℕ) :
    f ((↑(p % n) : ℝ) * angleStep n) = f (↑p * angleStep n) := by
  have turn : (n : ℝ) * angleStep n = 2 * Real.pi := by
    have : (n : ℝ) ≠ 0 := by positivity
    unfold angleStep
    field_simp
  have eq : (↑(p % n) : ℝ) * angleStep n + ↑(p / n) * (2 * Real.pi) =
      ↑p * angleStep n := by
    rw [← turn, ← mul_assoc, mul_comm (↑(p / n) : ℝ), ← add_mul,
      ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  rw [← eq, period.nat_mul (p / n)]

private lemma coord_shift {f : ℝ → ℝ} (period : Function.Periodic f (2 * Real.pi))
    {n : ℕ} (hn : 0 < n) (i s k : ℕ) :
    f (((i : ℝ) + ↑((s + k) % n)) * angleStep n) =
      f (((↑((i + s) % n) : ℝ) + ↑k) * angleStep n) := by
  rw [← Nat.cast_add, ← Nat.cast_add, ← periodic_mod period hn (i + (s + k) % n),
    ← periodic_mod period hn ((i + s) % n + k), Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

-- Crossing the cut in the list reverses the order of the two indices. Both statements
-- of the comparison describe the same order (or tie) of the two physical boxes.
private lemma swap_pair {i j k : ℕ} {hi : i < L.length} {hj : j < L.length}
    (pair : hrel R L i j k hi hj ∧ vrel R L i j k hi hj) :
    hrel R L j i k hj hi ∧ vrel R L j i k hj hi := by
  constructor
  · obtain ⟨p, q, hp, hq, h⟩ := pair.1
    refine ⟨q, p, hq, hp, ?_⟩
    dsimp only at h ⊢
    split_ifs at h ⊢ <;> first | assumption | exact Eq.symm h | order
  · obtain ⟨p, q, hp, hq, h⟩ := pair.2
    refine ⟨q, p, hq, hp, ?_⟩
    dsimp only at h ⊢
    split_ifs at h ⊢ <;> first | assumption | exact Eq.symm h | order

private lemma shift_pairs {k : ℕ} (ok : allPairs_ok R L k) (s : ℕ) :
    allPairs_ok R (L.rotate s) ((s + k) % L.length) := by
  have pos : 0 < L.length := lt_of_lt_of_le (by decide : 0 < 2) ok.1
  refine ⟨by simpa using ok.1, fun i j ij hj => ?_⟩
  have jlt : j < L.length := by simpa using hj
  have ne : (i + s) % L.length ≠ (j + s) % L.length := fun eq =>
    ij.ne ((Nat.ModEq.add_right_cancel' s eq).eq_of_lt_of_lt (ij.trans jlt) jlt)
  have pair :
      hrel R L ((i + s) % L.length) ((j + s) % L.length) k
        (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) ∧
      vrel R L ((i + s) % L.length) ((j + s) % L.length) k
        (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ok.2 _ _ h (Nat.mod_lt _ pos)
    · exact swap_pair (ok.2 _ _ h (Nat.mod_lt _ pos))
  simp only [hrel, vrel, nth!, List.get_eq_getElem, List.getElem_rotate, List.length_rotate]
  rw [coord_shift Real.cos_periodic pos i, coord_shift Real.cos_periodic pos j,
    coord_shift Real.sin_periodic pos i, coord_shift Real.sin_periodic pos j]
  exact pair

/-- Rotating a fragment preserves exactly the set of drawings it admits. -/
theorem rotation_iff (h : List.IsRotated L T) :
    (∃ k, k < L.length ∧ allPairs_ok R L k) ↔ ∃ k, k < T.length ∧ allPairs_ok R T k := by
  suffices ∀ {U V : List Atom}, List.IsRotated U V →
      (∃ k, k < U.length ∧ allPairs_ok R U k) → ∃ k, k < V.length ∧ allPairs_ok R V k from
    ⟨this h, this h.symm⟩
  rintro U V ⟨s, rfl⟩ ⟨k, hk, ok⟩
  exact ⟨_, by rw [List.length_rotate]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hk),
    shift_pairs ok s⟩

end Spytial.Counterfactual.Global
