import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A marked closed disk in polar coordinates

Angles are measured in turns. The polar parametrization of the actual complex
unit disk is a quotient map of a square. Its only identifications are the two
ends of each angular interval and the entire radius-zero edge.
-/

noncomputable section
namespace HKPolygon
open Set Topology Function Real

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

/-- Descent along a quotient map, with the value on each fibre explicit. -/
theorem descend {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {g : X → Z} (hp : IsQuotientMap p) (hg : Continuous g)
    (he : ∀ x y, p x = p y → g x = g y) :
    ∃ h : Y → Z, Continuous h ∧ ∀ x, h (p x) = g x := by
  choose q hq using hp.surjective
  have h : (g ∘ q) ∘ p = g := funext fun x => he _ _ (hq (p x))
  exact ⟨g ∘ q, hp.continuous_iff.mpr (h.symm ▸ hg), fun x => congrFun h x⟩

/-- Angle a in turns, radius r. -/
def radial (a : ℝ) (r : unitInterval) : Disk :=
  ⟨((r : ℝ) : ℂ) * (Circle.exp (a * (2 * π)) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.2.1]
    exact r.2.2⟩

@[simp] theorem norm_radial (a : ℝ) (r : unitInterval) :
    ‖(radial a r : ℂ)‖ = (r : ℝ) := by
  change ‖((r : ℝ) : ℂ) * (Circle.exp (a * (2 * π)) : ℂ)‖ = (r : ℝ)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg r.2.1]

theorem radial_add_one (a : ℝ) (r : unitInterval) : radial (a + 1) r = radial a r := by
  apply Subtype.ext
  simp only [radial, add_mul, one_mul, Circle.exp_add_two_pi]

theorem radial_zero (a b : ℝ) : radial a 0 = radial b 0 := by
  apply Subtype.ext
  simp [radial]

/-- The closed angular interval starts at a. -/
def cone (a : ℝ) (x : unitInterval × unitInterval) : Disk :=
  radial (a + x.1) x.2

theorem continuous_cone (a : ℝ) : Continuous (cone a) := by
  unfold cone radial
  apply Continuous.subtype_mk
  fun_prop

/-- Coincidence of the two endpoints of an angular interval. -/
def Seam (u v : unitInterval) : Prop :=
  u = v ∨ u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0

/-- The small amount of nonuniqueness in polar coordinates. -/
def ConeEq (x y : unitInterval × unitInterval) : Prop :=
  x.2 = y.2 ∧ (x.2 = 0 ∨ Seam x.1 y.1)

private theorem seam_of_turns {a : ℝ} {u v : unitInterval}
    (h : Circle.exp ((a + u) * (2 * π)) = Circle.exp ((a + v) * (2 * π))) :
    Seam u v := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  rw [← add_mul] at hm
  have he := mul_right_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) hm
  rcases lt_trichotomy m 0 with hn | rfl | hp
  · have hh : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    refine Or.inr (Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩)
    · change (u : ℝ) = 0
      linarith [u.2.1, v.2.2]
    · change (v : ℝ) = 1
      linarith [u.2.1, v.2.2]
  · simp only [Int.cast_zero, add_zero, add_right_inj] at he
    exact Or.inl (Subtype.ext he)
  · have hh : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    refine Or.inr (Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩)
    · change (u : ℝ) = 1
      linarith [u.2.2, v.2.1]
    · change (v : ℝ) = 0
      linarith [u.2.2, v.2.1]

theorem cone_eq_iff (a : ℝ) (x y : unitInterval × unitInterval) :
    cone a x = cone a y ↔ ConeEq x y := by
  rcases x with ⟨u, r⟩
  rcases y with ⟨v, s⟩
  change radial (a + u) r = radial (a + v) s ↔ r = s ∧ (r = 0 ∨ Seam u v)
  constructor
  · intro h
    have hh := congrArg (fun z : Disk => ‖(z : ℂ)‖) h
    simp only [norm_radial] at hh
    have hrs : r = s := Subtype.ext hh
    subst s
    refine ⟨rfl, ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    have hne : (r : ℝ) ≠ 0 := fun he => hr (Subtype.ext he)
    have ht := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hne) (congrArg Subtype.val h)
    exact Or.inr (seam_of_turns (a := a) (Circle.ext ht))
  · rintro ⟨rfl, h⟩
    rcases h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact radial_zero _ _
    · rfl
    · simp [radial_add_one]
    · simp [radial_add_one]

theorem cone_surjective (a : ℝ) : Surjective (cone a) := by
  rintro ⟨z, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases h0 : z = 0
  · subst z
    exact ⟨(0, 0), Subtype.ext (by simp [cone, radial])⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  let c : Circle := ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), div_self hn]⟩
  obtain ⟨b, hb⟩ := Circle.exp_surjective c
  let u : unitInterval := ⟨Int.fract (b / (2 * π) - a), Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩
  have hu : Circle.exp ((a + u) * (2 * π)) = c := by
    rw [← hb]
    refine Circle.exp_eq_exp.mpr ⟨-⌊b / (2 * π) - a⌋, ?_⟩
    simp only [u, Int.fract, Int.cast_neg]
    have hp : (2 : ℝ) * π ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨(u, ⟨‖z‖, norm_nonneg z, hz⟩), Subtype.ext ?_⟩
  change (‖z‖ : ℂ) * (Circle.exp ((a + u) * (2 * π)) : ℂ) = z
  rw [hu]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)

theorem cone_quotient (a : ℝ) : IsQuotientMap (cone a) :=
  IsQuotientMap.of_surjective_continuous (cone_surjective a) (continuous_cone a)

/-- Two quotient presentations with the same fibres describe homeomorphic
spaces. The equality on representatives fixes the boundary parametrization. -/
theorem same_fibres {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {q : X → Z} (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (he : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ H : Y ≃ₜ Z, ∀ x, H (p x) = q x := by
  obtain ⟨u, cu, hu⟩ := descend hp hq.continuous (fun x y => (he x y).mp)
  obtain ⟨v, cv, hv⟩ := descend hq hp.continuous (fun x y => (he x y).mpr)
  have vu : LeftInverse v u := by
    intro y
    obtain ⟨x, rfl⟩ := hp.surjective y
    rw [hu, hv]
  have uv : RightInverse v u := by
    intro z
    obtain ⟨x, rfl⟩ := hq.surjective z
    rw [hv, hu]
  exact ⟨⟨⟨u, v, vu, uv⟩, cu, cv⟩, hu⟩

end HKPolygon
