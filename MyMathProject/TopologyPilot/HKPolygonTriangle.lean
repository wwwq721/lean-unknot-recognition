import MyMathProject.TopologyPilot.HKPolygonDisk

/-!
# A triangle with a subdivided base

In coordinates 0 ≤ x ≤ y ≤ 1 the base y = 1 is divided into m equal segments.
The other two sides will be the pair to cancel. The boundary is traversed once
starting at (0,1), using one unit of parameter for each marked segment.
-/

noncomputable section
namespace HKPolygon
open Set Topology Function

abbrev Triangle := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

namespace Triangle

/-- Continuous piecewise linear coordinates along the three boundary sides. -/
def X (m b : ℝ) : ℝ := max 0 (min (b / m) (m + 1 - b))
def Y (m b : ℝ) : ℝ := min 1 |m + 1 - b|

def Border (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧ (x = 0 ∨ x = y ∨ y = 1)

variable {m b c x y : ℝ}

theorem base (hm : 0 < m) (hb : 0 ≤ b) (hbm : b ≤ m) :
    X m b = b / m ∧ Y m b = 1 := by
  have h : b / m ≤ 1 := (div_le_one hm).mpr hbm
  constructor
  · rw [X, min_eq_left (by linarith : b / m ≤ m + 1 - b),
      max_eq_right (div_nonneg hb hm.le)]
  · rw [Y, abs_of_nonneg (by linarith : 0 ≤ m + 1 - b), min_eq_left (by linarith)]

theorem diagonal (hm : 0 < m) (hb : m ≤ b) (hbm : b ≤ m + 1) :
    X m b = m + 1 - b ∧ Y m b = m + 1 - b := by
  have h : 1 ≤ b / m := (one_le_div hm).mpr hb
  constructor
  · rw [X, min_eq_right (by linarith : m + 1 - b ≤ b / m),
      max_eq_right (by linarith)]
  · rw [Y, abs_of_nonneg (by linarith : 0 ≤ m + 1 - b), min_eq_right (by linarith)]

theorem vertical (hb : m + 1 ≤ b) (hbm : b ≤ m + 2) :
    X m b = 0 ∧ Y m b = b - (m + 1) := by
  constructor
  · rw [X, max_eq_left (min_le_of_right_le (by linarith : m + 1 - b ≤ 0))]
  · rw [Y, abs_of_nonpos (by linarith : m + 1 - b ≤ 0), min_eq_right (by linarith)]
    ring

theorem border (hm : 0 < m) (hb : 0 ≤ b) (hbm : b ≤ m + 2) :
    Border (X m b) (Y m b) := by
  unfold Border
  rcases le_total b m with h | h
  · rw [(base hm hb h).1, (base hm hb h).2]
    exact ⟨div_nonneg hb hm.le, (div_le_one hm).mpr h, le_rfl, Or.inr (Or.inr rfl)⟩
  rcases le_total b (m + 1) with h' | h'
  · rw [(diagonal hm h h').1, (diagonal hm h h').2]
    exact ⟨by linarith, le_rfl, by linarith, Or.inr (Or.inl rfl)⟩
  · rw [(vertical h' hbm).1, (vertical h' hbm).2]
    exact ⟨le_rfl, by linarith, by linarith, Or.inl rfl⟩

theorem hits_border (hm : 0 < m) (h : Border x y) :
    ∃ b, 0 ≤ b ∧ b ≤ m + 2 ∧ X m b = x ∧ Y m b = y := by
  obtain ⟨hx, hxy, hy, hcase⟩ := h
  rcases hcase with he | he | he
  · have hb : m + 1 ≤ m + 1 + y := by linarith
    have hb' : m + 1 + y ≤ m + 2 := by linarith
    obtain ⟨hu, hv⟩ := vertical hb hb'
    exact ⟨m + 1 + y, by linarith, hb', by linarith, by linarith⟩
  · have hb : m ≤ m + 1 - y := by linarith
    have hb' : m + 1 - y ≤ m + 1 := by linarith
    obtain ⟨hu, hv⟩ := diagonal hm hb hb'
    exact ⟨m + 1 - y, by linarith, by linarith, by linarith, by linarith⟩
  · have hb : 0 ≤ x * m := mul_nonneg hx hm.le
    have hb' : x * m ≤ m := by nlinarith
    obtain ⟨hu, hv⟩ := base hm hb hb'
    exact ⟨x * m, hb, by linarith, hu.trans (mul_div_cancel_right₀ _ hm.ne'), hv.trans he.symm⟩

private theorem border_cases (hm : 0 < m) (hb : 0 ≤ b) (hbm : b ≤ m + 2) :
    (Y m b = 1 ∧ b = X m b * m) ∨
    (X m b = Y m b ∧ b = m + 1 - Y m b) ∨
    (X m b = 0 ∧ b = m + 1 + Y m b) := by
  rcases le_total b m with h | h
  · obtain ⟨hu, hv⟩ := base hm hb h
    exact Or.inl ⟨hv, by rw [hu, div_mul_cancel₀ _ hm.ne']⟩
  rcases le_total b (m + 1) with h' | h'
  · obtain ⟨hu, hv⟩ := diagonal hm h h'
    exact Or.inr (Or.inl ⟨hu.trans hv.symm, by linarith⟩)
  · obtain ⟨hu, hv⟩ := vertical h' hbm
    exact Or.inr (Or.inr ⟨hu, by linarith⟩)

theorem border_injective (hm : 0 < m) (hb : 0 ≤ b) (hbm : b ≤ m + 2)
    (hc : 0 ≤ c) (hcm : c ≤ m + 2) (hx : X m b = X m c) (hy : Y m b = Y m c) :
    b = c ∨ b = 0 ∧ c = m + 2 ∨ b = m + 2 ∧ c = 0 := by
  have h₁ := border_cases hm hb hbm
  have h₂ := border_cases hm hc hcm
  rw [← hx, ← hy] at h₂
  rcases h₁ with ⟨h₁,h₂'⟩ | ⟨h₁,h₂'⟩ | ⟨h₁,h₂'⟩ <;>
    rcases h₂ with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact Or.inl (by linarith)
  · rw [h₃, h₁, one_mul] at h₂'
    exact Or.inl (by linarith)
  · rw [h₃, zero_mul] at h₂'
    exact Or.inr (Or.inl ⟨h₂', by linarith⟩)
  · rw [h₁, h₃, one_mul] at h₄
    exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · rw [h₁, zero_mul] at h₄
    exact Or.inr (Or.inr ⟨by linarith, h₄⟩)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)

/-- Affine rays from the barycentre (1/3,2/3) to a boundary point. -/
def U (x r : ℝ) : ℝ := (1 - r) / 3 + r * x
def W (y r : ℝ) : ℝ := 2 * (1 - r) / 3 + r * y

private def depth (x y : ℝ) : ℝ := min x (min (y - x) (1 - y))

private theorem depth_bounds (x y : ℝ) :
    depth x y ≤ x ∧ depth x y ≤ y - x ∧ depth x y ≤ 1 - y ∧
    (depth x y = x ∨ depth x y = y - x ∨ depth x y = 1 - y) := by
  unfold depth
  have he := min_choice x (min (y - x) (1 - y))
  refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  rcases he with h | h
  · exact Or.inl h
  · exact Or.inr ((min_choice (y - x) (1 - y)).imp h.trans h.trans)

private theorem depth_ray (hb : Border x y) (r : unitInterval) :
    depth (U x r) (W y r) = (1 - (r : ℝ)) / 3 := by
  obtain ⟨hx, hxy, hy, hc⟩ := hb
  have h₀ := mul_nonneg r.2.1 hx
  have h₁ := mul_le_mul_of_nonneg_left hxy r.2.1
  have h₂ := mul_le_mul_of_nonneg_left hy r.2.1
  unfold depth U W
  apply le_antisymm
  · rcases hc with h | h | h
    · exact min_le_of_left_le (by rw [h, mul_zero, add_zero])
    · exact min_le_of_right_le (min_le_of_left_le (by rw [h]; linarith))
    · exact min_le_of_right_le (min_le_of_right_le (by rw [h]; linarith))
  · exact le_min (by linarith) (le_min (by linarith) (by linarith))

private theorem exists_ray (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∃ a b : ℝ, Border a b ∧ ∃ r : unitInterval, U a r = x ∧ W b r = y := by
  obtain ⟨h₁, h₂, h₃, hc⟩ := depth_bounds x y
  have hd : 0 ≤ depth x y :=
    le_min hx (le_min (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy))
  let r : unitInterval := ⟨1 - 3 * depth x y, by constructor <;> linarith⟩
  have hr : (r : ℝ) = 1 - 3 * depth x y := rfl
  rcases r.2.1.eq_or_lt with h | h
  · refine ⟨0, 1, ⟨le_rfl, zero_le_one, le_rfl, Or.inl rfl⟩, r, ?_, ?_⟩
    · unfold U
      linarith
    · unfold W
      linarith
  let a := (x - depth x y) / (r : ℝ)
  let b := (y - 2 * depth x y) / (r : ℝ)
  have ha : (r : ℝ) * a = x - depth x y := mul_div_cancel₀ _ h.ne'
  have hb : (r : ℝ) * b = y - 2 * depth x y := mul_div_cancel₀ _ h.ne'
  refine ⟨a, b, ⟨?_, ?_, ?_, ?_⟩, r, ?_, ?_⟩
  · exact div_nonneg (by linarith) h.le
  · exact div_le_div_of_nonneg_right (by linarith) h.le
  · exact (div_le_one h).mpr (by linarith)
  · rcases hc with he | he | he
    · exact Or.inl (by simp [a, he])
    · exact Or.inr (Or.inl (mul_left_cancel₀ h.ne' (by linarith)))
    · exact Or.inr (Or.inr (mul_left_cancel₀ h.ne' (by linarith)))
  · unfold U
    linarith
  · unfold W
    linarith

def code (m : ℝ) (u : unitInterval) : ℝ := (m + 2) * u

private theorem code_bounds (hm : 0 < m) (u : unitInterval) :
    0 ≤ code m u ∧ code m u ≤ m + 2 := by
  unfold code
  exact ⟨mul_nonneg (by linarith) u.2.1, mul_le_of_le_one_right (by linarith) u.2.2⟩

private theorem border_code (hm : 0 < m) (u : unitInterval) :
    Border (X m (code m u)) (Y m (code m u)) :=
  border hm (code_bounds hm u).1 (code_bounds hm u).2

theorem code_eq_iff (hm : 0 < m) (u v : unitInterval) :
    (X m (code m u) = X m (code m v) ∧ Y m (code m u) = Y m (code m v)) ↔ Seam u v := by
  have hp : m + 2 ≠ 0 := by linarith
  constructor
  · rintro ⟨hx, hy⟩
    have h := border_injective hm (code_bounds hm u).1 (code_bounds hm u).2
      (code_bounds hm v).1 (code_bounds hm v).2 hx hy
    have h0 (w : unitInterval) (hw : code m w = 0) : w = 0 :=
      Subtype.ext ((mul_eq_zero.mp hw).resolve_left hp)
    have h1 (w : unitInterval) (hw : code m w = m + 2) : w = 1 :=
      Subtype.ext (mul_left_cancel₀ hp (hw.trans (mul_one _).symm))
    rcases h with he | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl (Subtype.ext (mul_left_cancel₀ hp he))
    · exact Or.inr (Or.inl ⟨h0 u hu, h1 v hv⟩)
    · exact Or.inr (Or.inr ⟨h1 u hu, h0 v hv⟩)
  · intro huv
    have h0 := base hm le_rfl hm.le
    have h1 := vertical (show m + 1 ≤ m + 2 by linarith) le_rfl
    rcases huv with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨rfl, rfl⟩
    all_goals
      simp [code, h0.1, h0.2, h1.1, h1.2]
      linarith

/-- Radial filling using the boundary parametrization with m units of base length. -/
def fill (hm : 0 < m) (p : unitInterval × unitInterval) : Triangle :=
  ⟨(U (X m (code m p.1)) p.2, W (Y m (code m p.1)) p.2), by
    obtain ⟨hx, hxy, hy, _⟩ := border_code hm p.1
    have h₀ := mul_nonneg p.2.2.1 hx
    have h₁ := mul_le_mul_of_nonneg_left hxy p.2.2.1
    have h₂ := mul_le_mul_of_nonneg_left hy p.2.2.1
    dsimp only [U, W]
    exact ⟨by linarith [p.2.2.2], by linarith [p.2.2.2], by linarith [p.2.2.2]⟩⟩

theorem continuous_fill (hm : 0 < m) : Continuous (fill hm) := by
  unfold fill
  apply Continuous.subtype_mk
  unfold U W X Y code
  fun_prop

theorem fill_surjective (hm : 0 < m) : Surjective (fill hm) := by
  rintro ⟨⟨x, y⟩, hx, hxy, hy⟩
  obtain ⟨a, b, hb, r, ha, hr⟩ := exists_ray hx hxy hy
  obtain ⟨t, ht, htm, he, he'⟩ := hits_border hm hb
  have hp : 0 < m + 2 := by linarith
  let u : unitInterval := ⟨t / (m + 2), div_nonneg ht hp.le, (div_le_one hp).mpr htm⟩
  have hu : code m u = t := mul_div_cancel₀ _ hp.ne'
  refine ⟨(u,r), Subtype.ext ?_⟩
  change (U (X m (code m u)) r, W (Y m (code m u)) r) = (x,y)
  rw [hu, he, he', ha, hr]

theorem fill_eq_iff (hm : 0 < m) (p q : unitInterval × unitInterval) :
    fill hm p = fill hm q ↔ ConeEq p q := by
  rcases p with ⟨u,r⟩
  rcases q with ⟨v,s⟩
  rw [Subtype.ext_iff, Prod.mk.injEq]
  change (U (X m (code m u)) r = U (X m (code m v)) s ∧
    W (Y m (code m u)) r = W (Y m (code m v)) s) ↔ r = s ∧ (r = 0 ∨ Seam u v)
  constructor
  · rintro ⟨hx, hy⟩
    have h := depth_ray (border_code hm u) r
    rw [hx, hy, depth_ray (border_code hm v) s] at h
    have he : r = s := Subtype.ext (by linarith)
    subst s
    refine ⟨rfl, ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    have hn : (r : ℝ) ≠ 0 := fun ht => hr (Subtype.ext ht)
    exact Or.inr ((code_eq_iff hm u v).mp ⟨mul_left_cancel₀ hn (add_left_cancel hx),
      mul_left_cancel₀ hn (add_left_cancel hy)⟩)
  · rintro ⟨rfl, h⟩
    rcases h with rfl | h
    · simp [U, W]
    · obtain ⟨hx, hy⟩ := (code_eq_iff hm u v).mpr h
      rw [hx, hy]
      exact ⟨rfl, rfl⟩

theorem chart (hm : 0 < m) (a : ℝ) :
    ∃ H : Disk ≃ₜ Triangle, ∀ p, H (cone a p) = fill hm p :=
  same_fibres (cone_quotient a)
    (IsQuotientMap.of_surjective_continuous (fill_surjective hm) (continuous_fill hm))
    (fun p q => (cone_eq_iff a p q).trans (fill_eq_iff hm p q).symm)

end Triangle
end HKPolygon
