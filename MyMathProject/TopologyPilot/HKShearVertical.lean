import MyMathProject.TopologyPilot.HKDiskPolar

/-!
# Moving a torus normally inside its collar

The displacement on the middle torus can be any continuous function of
both torus coordinates, bounded by half the collar radius. The same
uniform contraction estimate as in HKDiskFibre proves continuity of the
family of inverses. No Lipschitz condition is imposed along the torus.
-/

noncomputable section
namespace HKShear
open HKDisk HKDisk.Tube Set Metric
open scoped NNReal

variable (b : ℝ) {d : ℝ} (hd : 0 < d) (u : C(T,ℝ))

private def bump (t : unitInterval) (x : T) (s : ℝ) : ℝ :=
  (Motion.cutoff b hd s : ℝ) * ((t : ℝ) * u x)

private theorem bump_cont :
    Continuous (fun p : unitInterval × T × ℝ =>
      (p.2.1, p.2.2 + bump b hd u p.1 p.2.1 p.2.2)) := by
  unfold bump
  exact continuous_snd.fst.prodMk (continuous_snd.snd.add
    (((Motion.cutoff_cont b hd).comp continuous_snd.snd).subtype_val.mul
      (continuous_fst.subtype_val.mul (u.continuous.comp continuous_snd.fst))))

private theorem cutoff_lip (s t : ℝ) :
    |(Motion.cutoff b hd s : ℝ) - (Motion.cutoff b hd t : ℝ)| ≤ dist s t / d := by
  change |max ((d - dist s b) / d) 0 - max ((d - dist t b) / d) 0| ≤ _
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hd,abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le s t b) hd.le

variable (hu : ∀ x, |u x| ≤ d / 2)

include hu in
private theorem contraction (t : unitInterval) (x : T) (y : ℝ) :
    ContractingWith (⟨1 / 2,by norm_num⟩ : ℝ≥0)
      (fun s => y - bump b hd u t x s) := by
  refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro s w
  rw [dist_sub_left,Real.dist_eq,bump,bump,← sub_mul,abs_mul]
  have h : |(t : ℝ) * u x| ≤ d / 2 := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans (hu x)
  refine (mul_le_mul (cutoff_lip b hd s w) h (abs_nonneg _)
    (div_nonneg dist_nonneg hd.le)).trans ?_
  change dist s w / d * (d / 2) ≤ 1 / 2 * dist s w
  exact le_of_eq (by field_simp)

private def undo (t : unitInterval) (x : T) (y : ℝ) :=
  ContractingWith.fixedPoint _ (contraction b hd u hu t x y)

private theorem undo_cont :
    Continuous (fun p : unitInterval × T × ℝ => undo b hd u hu p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let w := undo b hd u hu p.1 p.2.1 p.2.2
  have eq : p.2.2 - bump b hd u p.1 p.2.1 w = w :=
    (contraction b hd u hu p.1 p.2.1 p.2.2).fixedPoint_isFixedPt
  let err (q : unitInterval × T × ℝ) :=
    dist w (q.2.2 - bump b hd u q.1 q.2.1 w) / (1 - 1 / 2)
  have cont : Continuous err := by unfold err bump; fun_prop
  have zero : err p = 0 := by simp only [err,eq,dist_self,zero_div]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Filter.Tendsto err (nhds p) (nhds 0) by rw [← zero]; exact cont.continuousAt)
  refine .of_forall fun q => ?_
  change dist (undo b hd u hu q.1 q.2.1 q.2.2) w ≤ err q
  rw [dist_comm]
  exact (contraction b hd u hu q.1 q.2.1 q.2.2).dist_fixedPoint_le w

private def liftLevel (t : unitInterval) : (T × ℝ) ≃ₜ (T × ℝ) where
  toFun p := (p.1,p.2 + bump b hd u t p.1 p.2)
  invFun p := (p.1,undo b hd u hu t p.1 p.2)
  left_inv p := Prod.ext rfl
    ((contraction b hd u hu t p.1 _).fixedPoint_unique (x := p.2)
      (show p.2 + bump b hd u t p.1 p.2 - bump b hd u t p.1 p.2 = p.2 by
        rw [add_sub_cancel_right])).symm
  right_inv p := Prod.ext rfl (eq_sub_iff_add_eq.mp
    (show p.2 - bump b hd u t p.1 (undo b hd u hu t p.1 p.2) =
      undo b hd u hu t p.1 p.2 from (contraction b hd u hu t p.1 p.2).fixedPoint_isFixedPt).symm)
  continuous_toFun := (bump_cont b hd u).comp ((continuous_const (y := t)).prodMk continuous_id)
  continuous_invFun := continuous_fst.prodMk
    ((undo_cont b hd u hu).comp ((continuous_const (y := t)).prodMk continuous_id))

include hu hd in
/-- Move the middle level to the graph of u, leaving both ends fixed. -/
theorem vertical :
    ∃ m : Motion (T × ℝ),
      (∀ t p, d ≤ dist p.2 b → m.run t p = p) ∧
      ∀ x : T, m.run 1 (x,b) = (x,b + u x) := by
  let m : Motion (T × ℝ) :=
    { run := liftLevel b hd u hu
      cont := bump_cont b hd u
      rev := continuous_snd.fst.prodMk (undo_cont b hd u hu)
      start := by
        apply Homeomorph.ext
        intro p
        change (p.1,p.2 + bump b hd u 0 p.1 p.2) = p
        simp [bump] }
  refine ⟨m,?_,?_⟩
  · intro t p far
    change (p.1,p.2 + bump b hd u t p.1 p.2) = p
    simp [bump,Motion.cutoff_far b hd far]
  · intro x
    change (x,b + bump b hd u 1 x b) = _
    simp [bump,Motion.cutoff_here]

end HKShear
