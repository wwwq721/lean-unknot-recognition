import MyMathProject.TopologyPilot.HKPolygonTriangle

/-!
# Identifying two consecutive boundary arcs with reversed orientation

The two arcs become the sides x = y and x = 0 of a triangle. Sending
(x,y) to radius y and angle x/y folds precisely those two sides together.
The quotient-map formulation handles y = 0 without choosing an angle there.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

/-- A point on the boundary, parametrized with period n. -/
def mark (n b : ℝ) : Disk := radial (b / n) 1

theorem mark_period {n : ℝ} (hn : n ≠ 0) (b : ℝ) : mark n (b + n) = mark n b := by
  rw [mark, add_div, div_self hn, radial_add_one, mark]

namespace Triangle

/-- Polar coordinates before identifying the two inclined sides. -/
def sector (p : unitInterval × unitInterval) : Triangle :=
  ⟨((p.1 : ℝ) * (p.2 : ℝ), (p.2 : ℝ)),
    mul_nonneg p.1.2.1 p.2.2.1, mul_le_of_le_one_left p.2.2.1 p.1.2.2, p.2.2.2⟩

private theorem sector_quotient : IsQuotientMap sector := by
  apply IsQuotientMap.of_surjective_continuous
  · rintro ⟨⟨x, y⟩, hx, hxy, hy⟩
    have hr : 0 ≤ y := hx.trans hxy
    rcases hr.eq_or_lt with h | h
    · have hx0 : x = 0 := le_antisymm (hxy.trans h.ge) hx
      exact ⟨(0, 0), Subtype.ext (by simp [sector, hx0, h.symm])⟩
    · let u : unitInterval := ⟨x / y, div_nonneg hx h.le, (div_le_one h).mpr hxy⟩
      exact ⟨(u, ⟨y, hr, hy⟩), Subtype.ext (Prod.ext (div_mul_cancel₀ _ h.ne') rfl)⟩
  · unfold sector
    apply Continuous.subtype_mk
    fun_prop

private theorem sector_factors (a : ℝ) (p q : unitInterval × unitInterval)
    (h : sector p = sector q) : cone a p = cone a q := by
  rw [cone_eq_iff]
  rcases p with ⟨u, r⟩
  rcases q with ⟨v, s⟩
  change r = s ∧ (r = 0 ∨ Seam u v)
  have hrs : r = s := Subtype.ext (congrArg (fun t : Triangle => t.val.2) h)
  subst s
  refine ⟨rfl, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  have hn : (r : ℝ) ≠ 0 := fun he => hr (Subtype.ext he)
  exact Or.inr (Or.inl (Subtype.ext (mul_right_cancel₀ hn
    (congrArg (fun t : Triangle => t.val.1) h))))

/-- Two boundary points matched by the fold must have the same height. -/
theorem sector_fold (a : ℝ) :
    ∃ F : Triangle → Disk, IsQuotientMap F ∧ (∀ p, F (sector p) = cone a p) ∧
      ∀ x y, F x = F y → x = y ∨
        ∃ r : unitInterval, (x = sector (1,r) ∧ y = sector (0,r)) ∨
          (x = sector (0,r) ∧ y = sector (1,r)) := by
  obtain ⟨F, hc, he⟩ := descend sector_quotient (continuous_cone a) (sector_factors a)
  have hs : Surjective F := by
    intro z
    obtain ⟨p, rfl⟩ := cone_surjective a z
    exact ⟨sector p, he p⟩
  have : CompactSpace Triangle :=
    sector_quotient.surjective.compactSpace sector_quotient.continuous
  refine ⟨F, IsQuotientMap.of_surjective_continuous hs hc, he, ?_⟩
  intro x y h
  obtain ⟨⟨u,r⟩, rfl⟩ := sector_quotient.surjective x
  obtain ⟨⟨v,s⟩, rfl⟩ := sector_quotient.surjective y
  rw [he, he, cone_eq_iff] at h
  change r = s ∧ (r = 0 ∨ Seam u v) at h
  obtain ⟨rfl, h⟩ := h
  rcases h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (Subtype.ext (by simp [sector]))
  · exact Or.inl rfl
  · exact Or.inr ⟨r, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨r, Or.inl ⟨rfl, rfl⟩⟩

variable {m : ℝ}

/-- The outer boundary before folding, with all marks retained. -/
theorem marked_chart (hm : 0 < m) (j : ℝ) :
    ∃ H : Disk ≃ₜ Triangle, ∀ b : ℝ, 0 ≤ b → b ≤ m + 2 →
      (H (mark (m + 2) (j + b))).val = (X m b, Y m b) := by
  obtain ⟨H, he⟩ := chart hm (j / (m + 2))
  refine ⟨H, ?_⟩
  intro b hb hb'
  have hp : 0 < m + 2 := by linarith
  let u : unitInterval := ⟨b / (m + 2), div_nonneg hb hp.le, (div_le_one hp).mpr hb'⟩
  have hu : code m u = b := mul_div_cancel₀ _ hp.ne'
  have hh : mark (m + 2) (j + b) = cone (j / (m + 2)) (u, 1) := by
    rw [mark, add_div]
    rfl
  rw [hh, he]
  change (U (X m (code m u)) 1, W (Y m (code m u)) 1) = (X m b, Y m b)
  simp [U, W, hu]

theorem chart_sides (hm : 0 < m) (i : ℝ) :
    ∃ H : Disk ≃ₜ Triangle,
      (∀ b, 0 ≤ b → b ≤ m →
        (H (mark (m + 2) (i + 2 + b))).val = (b / m, 1)) ∧
      (∀ r : unitInterval, H (mark (m + 2) (i + (1 - r))) = sector (1,r)) ∧
      (∀ r : unitInterval, H (mark (m + 2) (i + 1 + r)) = sector (0,r)) := by
  obtain ⟨H, he⟩ := marked_chart hm (i + 2)
  have hp : m + 2 ≠ 0 := by linarith
  refine ⟨H, ?_, ?_, ?_⟩
  · intro b hb hbm
    rw [he b hb (by linarith), (base hm hb hbm).1, (base hm hb hbm).2]
  · intro r
    have hr := r.2.1
    have hr' := r.2.2
    have h := diagonal hm (show m ≤ m + 1 - r by linarith) (by linarith)
    apply Subtype.ext
    rw [← mark_period hp, show i + (1 - r) + (m + 2) = i + 2 + (m + 1 - r) by ring,
      he _ (by linarith) (by linarith), h.1, h.2]
    simp [sector]
  · intro r
    have hr := r.2.1
    have hr' := r.2.2
    have h := vertical (show m + 1 ≤ m + 1 + r by linarith) (by linarith)
    apply Subtype.ext
    rw [← mark_period hp, show i + 1 + r + (m + 2) = i + 2 + (m + 1 + r) by ring,
      he _ (by linarith) (by linarith), h.1, h.2]
    simp [sector]

end Triangle

/-- The boundary points that must be identified when cancelling two sides
starting at position i. -/
def PairedPoints (n i : ℝ) (x y : Disk) : Prop :=
  ∃ r : unitInterval,
    (x = mark n (i + (1 - r)) ∧ y = mark n (i + 1 + r)) ∨
    (x = mark n (i + 1 + r) ∧ y = mark n (i + (1 - r)))

/-- A quotient of the disk which identifies exactly one specified pair of
consecutive sides and takes all other sides to the shortened boundary. -/
structure Fold (m i : ℝ) (G : Disk → Disk) : Prop where
  quotient : IsQuotientMap G
  marked : ∀ b, 0 ≤ b → b ≤ m → G (mark (m + 2) (i + 2 + b)) = mark m (i + b)
  pair : ∀ r : unitInterval,
    G (mark (m + 2) (i + (1 - r))) = G (mark (m + 2) (i + 1 + r))
  only : ∀ x y, G x = G y → x = y ∨ PairedPoints (m + 2) i x y

theorem exists_fold {m : ℝ} (hm : 0 < m) (i : ℝ) : ∃ G, Fold m i G := by
  obtain ⟨H, hb, hd, hv⟩ := Triangle.chart_sides hm i
  obtain ⟨F, hf, he, hk⟩ := Triangle.sector_fold (i / m)
  refine ⟨F ∘ H, hf.comp H.isQuotientMap, ?_, ?_, ?_⟩
  · intro b hb0 hbm
    let u : unitInterval := ⟨b / m, div_nonneg hb0 hm.le, (div_le_one hm).mpr hbm⟩
    have hx : H (mark (m + 2) (i + 2 + b)) = Triangle.sector (u,1) := by
      apply Subtype.ext
      rw [hb b hb0 hbm]
      simp [Triangle.sector, u]
    rw [comp_apply, hx, he, mark, add_div]
    rfl
  · intro r
    rw [comp_apply, comp_apply, hd, hv, he, he, cone_eq_iff]
    exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  · intro x y h
    rcases hk (H x) (H y) h with hxy | ⟨r, ⟨hx,hy⟩ | ⟨hx,hy⟩⟩
    · exact Or.inl (H.injective hxy)
    · exact Or.inr ⟨r, Or.inl ⟨H.injective (hx.trans (hd r).symm),
        H.injective (hy.trans (hv r).symm)⟩⟩
    · exact Or.inr ⟨r, Or.inr ⟨H.injective (hx.trans (hv r).symm),
        H.injective (hy.trans (hd r).symm)⟩⟩

/-- Changing the first side amounts to a rotation of the disk. -/
theorem exists_turn {n : ℝ} (hn : 0 < n) (i : ℝ) :
    ∃ H : Disk ≃ₜ Disk, ∀ b, 0 ≤ b → b ≤ n → H (mark n b) = mark n (i + b) := by
  obtain ⟨H,h⟩ := same_fibres (cone_quotient 0) (cone_quotient (i / n))
    (fun p q => (cone_eq_iff 0 p q).trans (cone_eq_iff (i / n) p q).symm)
  refine ⟨H, ?_⟩
  intro b hb hbn
  let u : unitInterval := ⟨b / n, div_nonneg hb hn.le, (div_le_one hn).mpr hbn⟩
  have he : mark n b = cone 0 (u,1) := by simp [cone, mark, u]
  rw [he, h, mark, add_div]
  rfl

end HKPolygon
