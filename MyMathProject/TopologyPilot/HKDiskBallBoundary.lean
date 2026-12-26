import MyMathProject.TopologyPilot.HKDiskSphereLift
import MyMathProject.TopologyPilot.HKDiskLine

/-! A closed ball and its boundary in an arbitrary Euclidean chart. -/

noncomputable section
namespace HKDisk.Line

open Set Topology Metric

variable {B : Type} [TopologicalSpace B] {φ : OpenPartialHomeomorph E B}
  {v : B → W} {A : Set B}

/-- A continuous chart on all of Euclidean three-space contracts every
    compact subset of its target through that target. -/
theorem section_in_chart (all : ∀ x, x ∈ φ.source)
    (cont : Continuous (fun p : B × W => collapse (v p.1) p.2))
    (nz : ∀ y, v y ≠ 0) (c : IsCompact A) (sub : A ⊆ φ.target) :
    ∃ s : C(A,W), ∀ x, s x ≠ 0 ∧ ∃ u : ℂ, s x = u • v x := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp c
  have cp : Continuous φ := continuousOn_univ.mp (φ.continuousOn.mono (fun x _ => all x))
  have ci : Continuous (fun x : A => φ.symm x) :=
    φ.continuousOn_symm.comp_continuous continuous_subtype_val (fun x => sub x.property)
  let H : C(unitInterval × A,B) := ⟨fun p => φ ((p.1 : ℝ) • φ.symm p.2),
    cp.comp (continuous_fst.subtype_val.smul (ci.comp continuous_snd))⟩
  obtain ⟨s,hs⟩ := nonvanishing cont nz H (φ 0) (by intro x; simp [H])
  refine ⟨s, fun x => ?_⟩
  simpa [H, φ.right_inv (sub x.property)] using hs x

theorem boundary_in_chart [T2Space B] (all : ∀ x, x ∈ φ.source)
    {r : ℝ} (hr : 0 < r) :
    ∃ i : S₂ → φ '' closedBall (0 : E) r, IsClosedEmbedding i ∧
      ∀ x, x ∈ range i ↔ (x : B) ∉ φ '' ball (0 : E) r := by
  have cp : Continuous φ := continuousOn_univ.mp (φ.continuousOn.mono (fun x _ => all x))
  have inj : Function.Injective φ := fun _ _ h => φ.injOn (all _) (all _) h
  have norm (z : S₂) : ‖r • (z : E)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp z.property, mul_one]
  let i (z : S₂) : φ '' closedBall (0 : E) r :=
    ⟨φ (r • (z : E)), ⟨_, mem_closedBall_zero_iff.mpr (norm z).le, rfl⟩⟩
  have ci : Continuous i := by
    apply Continuous.subtype_mk
    exact cp.comp ((continuous_const (y := r)).smul
      (show Continuous (fun z : S₂ => (z : E)) from continuous_subtype_val))
  have ii : Function.Injective i := by
    intro z w h
    exact Subtype.ext (smul_right_injective E hr.ne' (inj (congrArg Subtype.val h)))
  refine ⟨i, ci.isClosedEmbedding ii, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩ ⟨y, hy, h⟩
    have eq : y = r • (z : E) := inj h
    rw [eq, mem_ball_zero_iff, norm z] at hy
    exact lt_irrefl r hy
  · intro out
    obtain ⟨y, hy, he⟩ := x.property
    have yn : ‖y‖ = r := le_antisymm (mem_closedBall_zero_iff.mp hy)
      (not_lt.mp (fun lt => out ⟨y,mem_ball_zero_iff.mpr lt,he⟩))
    let z : S₂ := ⟨r⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, yn, inv_mul_cancel₀ hr.ne'])⟩
    refine ⟨z, Subtype.ext ?_⟩
    change φ (r • r⁻¹ • y) = x
    rw [smul_inv_smul₀ hr.ne', he]

end HKDisk.Line

