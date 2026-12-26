import MyMathProject.TopologyPilot.HKShearVertical

/-!
# Longitude correction by a shear in a torus collar

After scaling, the angular correction fits inside the middle half of
the collar. It can be recovered from height alone. A height-dependent
rotation has an explicit inverse at every time.
-/

noncomputable section
namespace HKShear
open HKDisk HKDisk.Tube Set Metric

theorem encode (b : ℝ) {d : ℝ} (hd : 0 < d) (a : C(T,ℝ)) :
    ∃ (u : C(T,ℝ)) (v : C(ℝ,ℝ)), (∀ x, |u x| ≤ d / 2) ∧
      (∀ s, d ≤ dist s b → v s = 0) ∧ ∀ x, v (b + u x) = a x := by
  obtain ⟨B,hB,bounded⟩ := (isCompact_range a.continuous).isBounded.exists_pos_norm_le
  let c := (d / 2) / B
  have hc : 0 < c := div_pos (half_pos hd) hB
  let u : C(T,ℝ) := ⟨fun x => c * a x,continuous_const.mul a.continuous⟩
  have small (x : T) : |u x| ≤ d / 2 := by
    change |c * a x| ≤ _
    rw [abs_mul,abs_of_pos hc,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (bounded _ (mem_range_self x)) hc.le).trans_eq
      (div_mul_cancel₀ _ hB.ne')
  let v : C(ℝ,ℝ) := ⟨fun s => (s-b) / c * min 1 (2 * (Motion.cutoff b hd s : ℝ)),
    ((continuous_id.sub continuous_const).div_const _).mul
      (continuous_const.min (continuous_const.mul (Motion.cutoff_cont b hd).subtype_val))⟩
  refine ⟨u,v,small,?_,?_⟩
  · intro s far
    simp [v,Motion.cutoff_far b hd far]
  · intro x
    have near : dist (b + u x) b ≤ d / 2 := by
      rw [Real.dist_eq,add_sub_cancel_left]
      exact small x
    have eq : 1 ≤ 2 * (Motion.cutoff b hd (b + u x) : ℝ) := by
      have bound : 1 / 2 ≤ (d - dist (b + u x) b) / d := (le_div_iff₀ hd).mpr (by linarith)
      have h : 1 / 2 ≤ (Motion.cutoff b hd (b + u x) : ℝ) :=
        bound.trans (le_max_left _ _)
      linarith
    change (b + u x - b) / c * min 1 (2 * (Motion.cutoff b hd (b + u x) : ℝ)) = a x
    rw [min_eq_left eq,mul_one,add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ hc.ne'

private def rotation (v : C(ℝ,ℝ)) (t : unitInterval) (s : ℝ) : Circle :=
  Circle.exp ((t : ℝ) * v s)

/-- Correct the longitude uniformly on each torus. Height and the second
circle coordinate are fixed throughout the motion. -/
theorem horizontal (b : ℝ) {d : ℝ} (v : C(ℝ,ℝ)) (far : ∀ s, d ≤ dist s b → v s = 0) :
    ∃ m : Motion (T × ℝ),
      (∀ t p, d ≤ dist p.2 b → m.run t p = p) ∧
      ∀ (x : T) (s : ℝ), m.run 1 (x,s) = ((x.1 / Circle.exp (v s),x.2),s) := by
  let F (t : unitInterval) : (T × ℝ) ≃ₜ (T × ℝ) :=
    { toFun p := ((p.1.1 / rotation v t p.2,p.1.2),p.2)
      invFun p := ((p.1.1 * rotation v t p.2,p.1.2),p.2)
      left_inv p := Prod.ext (Prod.ext (div_mul_cancel _ _) rfl) rfl
      right_inv p := Prod.ext (Prod.ext (mul_div_cancel_right _ _) rfl) rfl
      continuous_toFun := by unfold rotation; fun_prop
      continuous_invFun := by unfold rotation; fun_prop }
  have cf : Continuous (fun p : unitInterval × T × ℝ => F p.1 p.2) := by
    change Continuous (fun p : unitInterval × T × ℝ =>
      ((p.2.1.1 / rotation v p.1 p.2.2,p.2.1.2),p.2.2))
    unfold rotation
    fun_prop
  have cg : Continuous (fun p : unitInterval × T × ℝ => (F p.1).symm p.2) := by
    change Continuous (fun p : unitInterval × T × ℝ =>
      ((p.2.1.1 * rotation v p.1 p.2.2,p.2.1.2),p.2.2))
    unfold rotation
    fun_prop
  refine ⟨⟨F,cf,cg,?_⟩,?_,?_⟩
  · apply Homeomorph.ext
    intro p
    change ((p.1.1 / rotation v 0 p.2,p.1.2),p.2) = p
    simp [rotation]
  · intro t p h
    change ((p.1.1 / rotation v t p.2,p.1.2),p.2) = p
    simp [rotation,far p.2 h]
  · intro x s
    change ((x.1 / rotation v 1 s,x.2),s) = _
    simp [rotation]

end HKShear
