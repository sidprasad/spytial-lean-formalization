import Main

/-!
# Tight group boundaries

The semantics asks for a rectangle enclosing the members and excluding outsiders.
Take the extrema of the displayed member boxes. For a nonempty family, each edge
touches a member and the resulting rectangle lies inside every enclosing rectangle.
-/

namespace Spytial

variable {S : Selector₁} {R : Realization} {g h : GroupBoundary} {b : Box}

noncomputable def memberBoxes (R : Realization) (S : Selector₁) : Finset Box := by
  classical
  exact S.biUnion fun a => (R a).toFinset

@[simp] theorem mem_memberBoxes : b ∈ memberBoxes R S ↔ ∃ a ∈ S, R a = some b := by
  classical
  simp [memberBoxes]

def Encloses (R : Realization) (S : Selector₁) (g : GroupBoundary) : Prop :=
  ∀ a ∈ S, ∀ b, R a = some b → contains g b

def Within (g h : GroupBoundary) : Prop :=
  h.x_tl ≤ g.x_tl ∧ h.y_tl ≤ g.y_tl ∧ g.x_br ≤ h.x_br ∧ g.y_br ≤ h.y_br

/-- Empty groups have no edges to constrain. -/
noncomputable def tightBounds (R : Realization) (S : Selector₁) : GroupBoundary :=
  let boxes := memberBoxes R S
  if ne : boxes.Nonempty then
    ⟨boxes.inf' ne Box.x_tl, boxes.inf' ne Box.y_tl,
     boxes.sup' ne (fun b => b.x_tl + b.width), boxes.sup' ne (fun b => b.y_tl + b.height)⟩
  else ⟨0, 0, 0, 0⟩

theorem tightBounds_encloses (R : Realization) (S : Selector₁) :
    Encloses R S (tightBounds R S) := by
  intro a ha b hb
  have mem : b ∈ memberBoxes R S := mem_memberBoxes.mpr ⟨a, ha, hb⟩
  have ne : (memberBoxes R S).Nonempty := ⟨b, mem⟩
  simp only [tightBounds, dif_pos ne, contains]
  exact ⟨Finset.inf'_le Box.x_tl mem, Finset.inf'_le Box.y_tl mem,
    Finset.le_sup' (fun p => p.x_tl + p.width) mem,
    Finset.le_sup' (fun p => p.y_tl + p.height) mem⟩

/-- Every edge is attained, possibly by four different members. -/
theorem tightBounds_flush (ne : (memberBoxes R S).Nonempty) :
    (∃ b ∈ memberBoxes R S, (tightBounds R S).x_tl = b.x_tl) ∧
    (∃ b ∈ memberBoxes R S, (tightBounds R S).y_tl = b.y_tl) ∧
    (∃ b ∈ memberBoxes R S, (tightBounds R S).x_br = b.x_tl + b.width) ∧
    (∃ b ∈ memberBoxes R S, (tightBounds R S).y_br = b.y_tl + b.height) := by
  simp only [tightBounds, dif_pos ne]
  exact ⟨Finset.exists_mem_eq_inf' ne _, Finset.exists_mem_eq_inf' ne _,
    Finset.exists_mem_eq_sup' ne (fun p => p.x_tl + p.width),
    Finset.exists_mem_eq_sup' ne (fun p => p.y_tl + p.height)⟩

theorem tightBounds_within (ne : (memberBoxes R S).Nonempty) (enc : Encloses R S g) :
    Within (tightBounds R S) g := by
  have box (b) (hb : b ∈ memberBoxes R S) : contains g b := by
    obtain ⟨a, ha, hab⟩ := mem_memberBoxes.mp hb
    exact enc a ha b hab
  obtain ⟨⟨l, hl, el⟩, ⟨t, ht, et⟩, ⟨r, hr, er⟩, ⟨d, hd, ed⟩⟩ := tightBounds_flush ne
  unfold Within
  rw [el, et, er, ed]
  exact ⟨(box l hl).1, (box t ht).2.1, (box r hr).2.2.1, (box d hd).2.2.2⟩

theorem Within.outside (sub : Within g h) (out : Spytial.outside h b) :
    Spytial.outside g b := by
  rcases out with l | r | t | d
  · exact .inl (l.trans_le sub.1)
  · exact .inr (.inl (sub.2.2.1.trans_lt r))
  · exact .inr (.inr (.inl (t.trans_le sub.2.1)))
  · exact .inr (.inr (.inr (sub.2.2.2.trans_lt d)))

/-- Requiring the tightest bounding box gives exactly the same satisfaction predicate. -/
theorem group_iff_tight : sat_group₁_core R S ↔ groupFits R S (tightBounds R S) := by
  refine ⟨fun ⟨g, fits⟩ => ?_, fun fits => ⟨_, fits⟩⟩
  have enc : Encloses R S g := by
    intro a ha b hb
    obtain ⟨c, hc, inner⟩ := fits.1 a ha
    exact Option.some.inj (hc.symm.trans hb) ▸ inner
  constructor
  · intro a ha
    obtain ⟨b, hb, _⟩ := fits.1 a ha
    exact ⟨b, hb, tightBounds_encloses R S a ha b hb⟩
  · intro many a out b hb
    obtain ⟨x, hx⟩ := many.nonempty
    obtain ⟨c, hc, _⟩ := fits.1 x hx
    have ne : (memberBoxes R S).Nonempty := ⟨c, mem_memberBoxes.mpr ⟨x, hx, hc⟩⟩
    exact (tightBounds_within ne enc).outside (fits.2 many a out b hb)

end Spytial
