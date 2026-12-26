import MyMathProject.TopologyPilot.HKPolygonFold

/-! A closed disk is the union of two closed circular sectors. Each sector
is parametrized by a triangle, and their exact overlap consists of two radii. -/

noncomputable section
namespace HKPolygon.Triangle
open Set Function Topology

theorem quotient_sector : IsQuotientMap sector := by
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

/-- A parametrized angular sector, starting at a and of width b in turns. -/
def Fan (a b : ℝ) (A : Triangle → Disk) : Prop :=
  ∀ u r : unitInterval, A (sector (u,r)) = radial (a + b * (u : ℝ)) r

theorem make_fan (a b : ℝ) : ∃ A, Continuous A ∧ Fan a b A := by
  let g := fun p : unitInterval × unitInterval => radial (a + b * (p.1 : ℝ)) p.2
  have cg : Continuous g := by
    unfold g radial
    apply Continuous.subtype_mk
    fun_prop
  have h : ∀ p q, sector p = sector q → g p = g q := by
    rintro ⟨u, r⟩ ⟨v, s⟩ he
    have hrs : r = s := Subtype.ext (congrArg (fun t : Triangle => t.val.2) he)
    subst s
    by_cases hr : r = 0
    · subst r
      exact radial_zero _ _
    have hn : (r : ℝ) ≠ 0 := fun e => hr (Subtype.ext e)
    have huv : u = v := Subtype.ext (mul_right_cancel₀ hn
      (congrArg (fun t : Triangle => t.val.1) he))
    rw [huv]
  obtain ⟨A, ca, ha⟩ := descend quotient_sector cg h
  exact ⟨A, ca, fun u r => ha (u,r)⟩

variable {a b c : ℝ} {A B : Triangle → Disk}

private theorem angle_bound (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b ≤ 1)
    (u : unitInterval) : a + b * (u : ℝ) ∈ unitInterval :=
  ⟨add_nonneg ha (mul_nonneg hb.le u.2.1),
    (add_le_add_right (mul_le_of_le_one_right hb.le u.2.2) a).trans hab⟩

private theorem apex (u v : unitInterval) : sector (u,0) = sector (v,0) :=
  Subtype.ext (by simp [sector])

theorem Fan.injective (h : Fan a b A) (ha : 0 ≤ a) (hb : 0 < b) (hb' : b < 1)
    (hab : a + b ≤ 1) : Injective A := by
  intro x y he
  obtain ⟨⟨u,r⟩,rfl⟩ := quotient_sector.surjective x
  obtain ⟨⟨v,s⟩,rfl⟩ := quotient_sector.surjective y
  let t (w : unitInterval) : unitInterval := ⟨_, angle_bound ha hb hab w⟩
  have hc : cone 0 (t u,r) = cone 0 (t v,s) := by
    rw [h, h] at he
    simpa only [cone, zero_add, t] using he
  have hh := (cone_eq_iff _ _ _).mp hc
  change r = s ∧ (r = 0 ∨ Seam (t u) (t v)) at hh
  obtain ⟨rfl, hh⟩ := hh
  have hv := mul_le_of_le_one_right hb.le v.2.2
  have hu := mul_le_of_le_one_right hb.le u.2.2
  have hv' := mul_nonneg hb.le v.2.1
  have hu' := mul_nonneg hb.le u.2.1
  rcases hh with rfl | heq | ⟨heq,heq'⟩ | ⟨heq,heq'⟩
  · exact apex u v
  · have huv : u = v := Subtype.ext (mul_left_cancel₀ hb.ne'
      (add_left_cancel (congrArg Subtype.val heq)))
    rw [huv]
  · have e₁ : a + b * (u : ℝ) = 0 := congrArg Subtype.val heq
    have e₂ : a + b * (v : ℝ) = 1 := congrArg Subtype.val heq'
    linarith
  · have e₁ : a + b * (u : ℝ) = 1 := congrArg Subtype.val heq
    have e₂ : a + b * (v : ℝ) = 0 := congrArg Subtype.val heq'
    linarith

theorem fans_cover (hc : 0 < c) (hc' : c < 1) (hA : Fan 0 c A) (hB : Fan c (1-c) B)
    (z : Disk) : (∃ x, A x = z) ∨ ∃ y, B y = z := by
  obtain ⟨⟨t,r⟩,rfl⟩ := cone_surjective 0 z
  rcases le_total (t : ℝ) c with h | h
  · let u : unitInterval := ⟨t / c, div_nonneg t.2.1 hc.le, (div_le_one hc).mpr h⟩
    have hu : c * (u : ℝ) = t := mul_div_cancel₀ _ hc.ne'
    exact Or.inl ⟨sector (u,r), by rw [hA, hu]; rfl⟩
  · have hp : 0 < 1 - c := sub_pos.mpr hc'
    let v : unitInterval := ⟨(t - c) / (1 - c), div_nonneg (sub_nonneg.mpr h) hp.le,
      (div_le_one hp).mpr (by linarith [t.2.2])⟩
    have hv : (1 - c) * (v : ℝ) = t - c := mul_div_cancel₀ _ hp.ne'
    refine Or.inr ⟨sector (v,r), ?_⟩
    rw [hB, hv, cone]
    simp [add_sub_cancel]

theorem fans_inner (hA : Fan 0 c A) (hB : Fan c (1-c) B) (r : unitInterval) :
    A (sector (1,r)) = B (sector (0,r)) := by
  rw [hA, hB]
  simp

theorem fans_outer (hA : Fan 0 c A) (hB : Fan c (1-c) B) (r : unitInterval) :
    A (sector (0,r)) = B (sector (1,r)) := by
  rw [hA, hB]
  simpa using (radial_add_one 0 r).symm

theorem fans_cross (hc : 0 < c) (hc' : c < 1) (hA : Fan 0 c A) (hB : Fan c (1-c) B)
    {x y : Triangle} (h : A x = B y) :
    ∃ r : unitInterval, (x = sector (1,r) ∧ y = sector (0,r)) ∨
                       (x = sector (0,r) ∧ y = sector (1,r)) := by
  obtain ⟨⟨u,r⟩,rfl⟩ := quotient_sector.surjective x
  obtain ⟨⟨v,s⟩,rfl⟩ := quotient_sector.surjective y
  let au : unitInterval := ⟨_, angle_bound le_rfl hc (by linarith) u⟩
  let av : unitInterval := ⟨_, angle_bound hc.le (by linarith : 0 < 1 - c) (by linarith) v⟩
  have he : cone 0 (au,r) = cone 0 (av,s) := by
    rw [hA, hB] at h
    simpa only [cone, zero_add, au, av] using h
  have hh := (cone_eq_iff _ _ _).mp he
  change r = s ∧ (r = 0 ∨ Seam au av) at hh
  obtain ⟨rfl, hh⟩ := hh
  have hp : 0 < 1 - c := sub_pos.mpr hc'
  have hu := mul_le_of_le_one_right hc.le u.2.2
  have hv := mul_nonneg hp.le v.2.1
  rcases hh with rfl | heq | ⟨heq,heq'⟩ | ⟨heq,heq'⟩
  · exact ⟨0, Or.inl ⟨apex _ _, apex _ _⟩⟩
  · have h' : 0 + c * (u : ℝ) = c + (1 - c) * (v : ℝ) := congrArg Subtype.val heq
    have eu : u = 1 := Subtype.ext (mul_left_cancel₀ hc.ne'
      (show c * (u : ℝ) = c * 1 by linarith))
    have ev : v = 0 := Subtype.ext (mul_left_cancel₀ hp.ne'
      (show (1 - c) * (v : ℝ) = (1 - c) * 0 by linarith))
    exact ⟨r, Or.inl ⟨by rw [eu], by rw [ev]⟩⟩
  · have e₁ : 0 + c * (u : ℝ) = 0 := congrArg Subtype.val heq
    have e₂ : c + (1 - c) * (v : ℝ) = 1 := congrArg Subtype.val heq'
    have eu : u = 0 := Subtype.ext (mul_left_cancel₀ hc.ne'
      (show c * (u : ℝ) = c * 0 by linarith))
    have ev : v = 1 := Subtype.ext (mul_left_cancel₀ hp.ne'
      (show (1 - c) * (v : ℝ) = (1 - c) * 1 by linarith))
    exact ⟨r, Or.inr ⟨by rw [eu], by rw [ev]⟩⟩
  · have e₁ : 0 + c * (u : ℝ) = 1 := congrArg Subtype.val heq
    linarith

end HKPolygon.Triangle
