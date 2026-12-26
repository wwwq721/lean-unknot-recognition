import MyMathProject.TopologyPilot.HKDiskSection
import MyMathProject.TopologyPilot.HKDiskBallBoundary

/-!
# A global nonzero section when the field is constant outside a chart

This explicit rank-one version of the clutching argument only requires
a Euclidean chart containing the compact region where the field varies.
The ambient space itself need not be contractible.
-/

noncomputable section
namespace HKDisk.Line

open Set Topology Metric

variable {B : Type} [TopologicalSpace B] [T2Space B] {φ : OpenPartialHomeomorph E B}
  {v : B → W} {A : Set B} {R : ℂ}

theorem global_section (all : ∀ x, x ∈ φ.source)
    (cont : Continuous (fun p : B × W => collapse (v p.1) p.2))
    (nz : ∀ y, v y ≠ 0) (c : IsCompact A) (sub : A ⊆ φ.target)
    (nr : R ≠ 0) (outside : ∀ y ∉ A, v y = (0,R)) :
    ∃ s : C(B,W), ∀ x, s x ≠ 0 ∧ ∃ u : ℂ, s x = u • v x := by
  have cp : Continuous φ := continuousOn_univ.mp (φ.continuousOn.mono (fun x _ => all x))
  obtain ⟨r,hr,bound⟩ := (c.image_of_continuousOn
    (φ.continuousOn_symm.mono sub)).isBounded.exists_pos_norm_le
  let U := φ '' ball (0 : E) (r + 1)
  let K := φ '' closedBall (0 : E) (r + 1)
  have ou : IsOpen U := φ.isOpen_image_of_subset_source isOpen_ball (fun x _ => all x)
  have ck : IsCompact K := (isCompact_closedBall _ _).image cp
  have kt : K ⊆ φ.target := by
    rintro _ ⟨x, _, rfl⟩
    exact φ.map_source (all x)
  have au : A ⊆ U := by
    intro y hy
    exact ⟨φ.symm y, mem_ball_zero_iff.mpr
      ((bound _ ⟨y,hy,rfl⟩).trans_lt (lt_add_one r)), φ.right_inv (sub hy)⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp ck
  obtain ⟨i,hi,bd⟩ := boundary_in_chart all (add_pos hr one_pos)
  obtain ⟨s,hs⟩ := section_in_chart all cont nz ck kt
  exact paste_section ck.isClosed ou (image_mono ball_subset_closedBall) hi bd nr
    (fun y hy => outside y (fun h => hy (au h))) s hs

end HKDisk.Line

