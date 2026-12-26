import MyMathProject.TopologyPilot.HKLoopInput
import MyMathProject.TopologyPilot.HKFacePatch

/-! # A homeomorphism from a round disk to a square, linear near the centre

Use coordinates on the horizontal plane and leave the third coordinate fixed.
Write n for the Euclidean norm of a horizontal vector and s for the maximum
of its two absolute coordinates. On each ray, replace s by max(s, 2 n - 1).
This is the identity for n ≤ 1/2 and sends n = 1 exactly to s = 1.

A homogeneous gauge rescaling alone does not give a linear map near zero.
The cutoff is chosen so that both radial maps have explicit formulas.
-/

noncomputable section
namespace HKRound
open HKRim HKDisk HKSpace Set Metric Topology

/-- Forget the third coordinate of a point in the horizontal plane. -/
def coords : plane ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := fun x : plane => ![(x : E) 0,(x : E) 1]
    invFun := fun v => ⟨!₂[v 0,v 1,0],rfl⟩
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> rfl
    map_smul' := by
      intro r x
      funext i
      fin_cases i <;> rfl
    left_inv := by
      intro x
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i
      · rfl
      · rfl
      · exact x.property.symm
    right_inv := by
      intro v
      funext i
      fin_cases i <;> rfl } : plane ≃ₗ[ℝ] V)

theorem coords_le (x : plane) : ‖coords x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  fin_cases i
  · exact PiLp.norm_apply_le (x : E) 0
  · exact PiLp.norm_apply_le (x : E) 1

private def base (x : E) : plane := ⟨!₂[x 0,x 1,0],rfl⟩

private theorem base_plane (x : plane) : base x = x := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · exact x.property.symm

/-- Orthogonal splitting with the last coordinate as height. -/
def splitE : E ≃L[ℝ] plane × ℝ :=
  LinearEquiv.toContinuousLinearEquiv ({
    toFun := fun x : E => (base x, x 2)
    invFun := fun v => !₂[(v.1 : E) 0,(v.1 : E) 1,v.2]
    map_add' := by
      intro x y
      refine Prod.ext (Subtype.ext (PiLp.ext ?_)) rfl
      intro i
      fin_cases i <;> simp [base]
    map_smul' := by
      intro r x
      refine Prod.ext (Subtype.ext (PiLp.ext ?_)) rfl
      intro i
      fin_cases i <;> simp [base]
    left_inv := by
      intro x
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    right_inv := by
      rintro ⟨x,r⟩
      exact Prod.ext (base_plane x) rfl } : E ≃ₗ[ℝ] plane × ℝ)

theorem splitE_plane (x : plane) : splitE x = (x,0) :=
  Prod.ext (base_plane x) x.property

private def outward (x : plane) : plane :=
  (max ‖coords x‖ (2 * ‖x‖ - 1) / ‖coords x‖) • x

private def inward (x : plane) : plane :=
  ((‖coords x‖ + 1) / max (‖coords x‖ + 1) (2 * ‖x‖)) • x

private theorem coords_pos {x : plane} (hx : x ≠ 0) : 0 < ‖coords x‖ :=
  norm_pos_iff.mpr (fun he => hx (coords.map_eq_zero_iff.mp he))

private theorem outward_fixed {x : plane} (h : 2 * ‖x‖ ≤ ‖coords x‖ + 1) : outward x = x := by
  by_cases hx : x = 0
  · simp [outward, hx]
  rw [outward, max_eq_left (by linarith), div_self (coords_pos hx).ne', one_smul]

private theorem inward_fixed {x : plane} (h : 2 * ‖x‖ ≤ ‖coords x‖ + 1) : inward x = x := by
  rw [inward, max_eq_left h, div_self (by positivity), one_smul]

private theorem outward_small {x : plane} (hx : ‖x‖ < 1 / 2) : outward x = x :=
  outward_fixed (by linarith [norm_nonneg (coords x)])

private theorem continuous_outward : Continuous outward := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply continuousAt_id.congr
    filter_upwards [ball_mem_nhds (0 : plane) (by norm_num : (0:ℝ) < 1 / 2)] with y hy
    exact (outward_small (mem_ball_zero_iff.mp hy)).symm
  have hn := (coords_pos hx).ne'
  unfold outward
  fun_prop (disch := assumption)

private theorem continuous_inward : Continuous inward := by
  have h (x : plane) : max (‖coords x‖ + 1) (2 * ‖x‖) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'
  unfold inward
  fun_prop (disch := exact h _)


private theorem inward_outward (x : plane) : inward (outward x) = x := by
  by_cases h : 2 * ‖x‖ ≤ ‖coords x‖ + 1
  · rw [outward_fixed h, inward_fixed h]
  have hx : x ≠ 0 := by intro he; subst x; simp at h
  have hn := norm_pos_iff.mpr hx
  have hs := coords_pos hx
  let c := (2 * ‖x‖ - 1) / ‖coords x‖
  have hc : 1 ≤ c := (one_le_div hs).mpr (by linarith)
  have hc' : 0 < c := one_pos.trans_le hc
  have eq : c * ‖coords x‖ + 1 = 2 * ‖x‖ := by
    unfold c
    rw [div_mul_cancel₀ _ hs.ne']
    ring
  have ho : outward x = c • x := by
    rw [outward, max_eq_right (by linarith)]
  rw [ho, inward, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc', eq,
    max_eq_right (by nlinarith), smul_smul]
  have e : 2 * ‖x‖ / (2 * (c * ‖x‖)) * c = 1 := by field_simp
  rw [e, one_smul]

private theorem outward_inward (x : plane) : outward (inward x) = x := by
  by_cases h : 2 * ‖x‖ ≤ ‖coords x‖ + 1
  · rw [inward_fixed h, outward_fixed h]
  have hx : x ≠ 0 := by intro he; subst x; simp at h
  have hn := norm_pos_iff.mpr hx
  have hs := coords_pos hx
  let c := (‖coords x‖ + 1) / (2 * ‖x‖)
  have hc : c ≤ 1 := (div_le_one (by positivity : 0 < 2 * ‖x‖)).mpr (le_of_not_ge h)
  have hc' : 0 < c := by unfold c; positivity
  have eq : 2 * (c * ‖x‖) - 1 = ‖coords x‖ := by
    rw [show 2 * (c * ‖x‖) = c * (2 * ‖x‖) by ring]
    unfold c
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  have hi : inward x = c • x := by
    rw [inward, max_eq_right (le_of_not_ge h)]
  rw [hi, outward, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc', eq,
    max_eq_right (mul_le_of_le_one_left hs.le hc), smul_smul]
  have e : ‖coords x‖ / (c * ‖coords x‖) * c = 1 := by field_simp
  rw [e, one_smul]

/-- This is a homeomorphism on the entire plane, including the unbounded
complement of the disk. -/
def stretch : plane ≃ₜ plane :=
  ⟨⟨outward,inward,inward_outward,outward_inward⟩,continuous_outward,continuous_inward⟩

theorem norm_stretch (x : plane) : ‖coords (stretch x)‖ = max ‖coords x‖ (2 * ‖x‖ - 1) := by
  change ‖coords (outward x)‖ = _
  by_cases hx : x = 0
  · subst x
    norm_num [outward]
  have hs := coords_pos hx
  rw [outward, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_max_of_le_left hs.le) hs.le), div_mul_cancel₀ _ hs.ne']


/-- Apply the plane map at every height, preserving height. -/
def ambient : E ≃ₜ (V × ℝ) :=
  splitE.toHomeomorph.trans
    ((stretch.trans coords.toHomeomorph).prodCongr (Homeomorph.refl ℝ))

theorem ambient_plane (x : plane) : ambient x = (coords (stretch x),0) := by
  change (coords (stretch (splitE x).1),(splitE x).2) = _
  rw [splitE_plane]

theorem ambient_small (x : plane) (hx : ‖x‖ < 1 / 2) : ambient x = (coords x,0) := by
  rw [ambient_plane, show stretch x = x from outward_small hx]

private theorem plane_image {S : Set E} {D : Set V}
    (hs : ∀ x ∈ S, x 2 = 0)
    (hd : ∀ x : plane, (x : E) ∈ S ↔ coords (stretch x) ∈ D) :
    ambient '' S = D ×ˢ {0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let p : plane := ⟨x,hs x hx⟩
    rw [show ambient x = (coords (stretch p),0) from ambient_plane p]
    exact ⟨(hd p).mp hx,rfl⟩
  · rintro ⟨v,r⟩ ⟨hv,hr⟩
    change r = 0 at hr
    subst r
    obtain ⟨x,hx⟩ := (stretch.trans coords.toHomeomorph).surjective v
    change coords (stretch x) = v at hx
    exact ⟨x,(hd x).mpr (by rw [hx]; exact hv), by rw [ambient_plane,hx]⟩

theorem ambient_disk : ambient '' disk = (closedBall 0 1 : Set V) ×ˢ {0} := by
  apply plane_image (fun _ hx => hx.2)
  intro x
  rw [mem_closedBall_zero_iff, norm_stretch, max_le_iff]
  change (‖x‖ ≤ 1 ∧ (x : E) 2 = 0) ↔ _
  exact ⟨fun h => ⟨(coords_le x).trans h.1, by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2],x.property⟩⟩

theorem ambient_standard : ambient '' standard = (sphere 0 1 : Set V) ×ˢ {0} := by
  apply plane_image (fun _ hx => hx.2)
  intro x
  rw [mem_sphere_zero_iff_norm, norm_stretch]
  change (‖x‖ = 1 ∧ (x : E) 2 = 0) ↔ _
  have hs := coords_le x
  constructor
  · intro hx
    rw [max_eq_right (by linarith [hx.1])]
    linarith [hx.1]
  · intro h
    refine ⟨?_,x.property⟩
    rcases le_total ‖coords x‖ (2 * ‖x‖ - 1) with hle | hle
    · rw [max_eq_right hle] at h
      linarith
    · rw [max_eq_left hle] at h
      linarith

/-- Flatten the standard round disk and its rim into the square model
while keeping linear coordinates on a fixed open neighbourhood of 0. -/
theorem flatten :
    ∃ (h : E ≃ₜ (V × ℝ)) (L : plane ≃L[ℝ] V) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ h '' disk = (closedBall 0 1 : Set V) ×ˢ {0} ∧
      h '' standard = (sphere 0 1 : Set V) ×ˢ {0} ∧
      ∀ x : plane, ‖x‖ < δ → h x = (L x,0) :=
  ⟨ambient,coords,1 / 2,by norm_num,by norm_num,ambient_disk,ambient_standard,ambient_small⟩

end HKRound
