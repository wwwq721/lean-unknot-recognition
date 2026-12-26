import MyMathProject.TopologyPilot.HKRound
import MyMathProject.TopologyPilot.HKDiskTest
import MyMathProject.TopologyPilot.HKAccept

/-! # Straight Euclidean coordinates near an interior face of the square disk -/
noncomputable section
namespace HKRoundChart
open HKRim HKDisk HKDisk.Tube HKSpace HKDirect HKFacePatch Set Metric Topology
open HKPresentation HKExterior HKCriterion HKTile
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}

theorem round_chart {j : V → S3} (c : OpenPartialHomeomorph (V × ℝ) S3)
    (chart : ∀ z ∈ closedBall (0:V) 1, (z,(0:ℝ)) ∈ c.source ∧ c (z,0) = j z) :
    ∃ (a : OpenPartialHomeomorph E S3) (L : plane ≃L[ℝ] V) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ disk ⊆ a.source ∧ a '' standard = j '' sphere 0 1 ∧
      ∀ x : plane, ‖x‖ < δ → a x = j (L x) := by
  obtain ⟨h,L,δ,hd,hu,hdisk,hrim,hlin⟩ := HKRound.flatten
  let a := h.toOpenPartialHomeomorph.trans c
  have source : disk ⊆ a.source := by
    intro x hx
    refine ⟨mem_univ _,?_⟩
    change h x ∈ c.source
    have p : h x ∈ (closedBall 0 1 : Set V) ×ˢ ({0} : Set ℝ) := hdisk ▸ mem_image_of_mem h hx
    have z : (h x).2 = 0 := p.2
    have w := (chart _ p.1).1
    rwa [← z] at w
  refine ⟨a,L,δ,hd,hu,source,?_,?_⟩
  · change (c ∘ h) '' standard = _
    rw [image_comp,hrim]
    ext y
    constructor
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      change t = 0 at ht
      subst t
      exact ⟨z,hz,(chart z (sphere_subset_closedBall hz)).2.symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z,0),⟨hz,rfl⟩,(chart z (sphere_subset_closedBall hz)).2⟩
  · intro x hx
    have dx : (x:E) ∈ disk := ⟨(hx.trans_le hu).le,x.property⟩
    have hm : h x ∈ (closedBall 0 1 : Set V) ×ˢ ({0} : Set ℝ) := hdisk ▸ mem_image_of_mem h dx
    rw [hlin x hx] at hm
    change c (h x) = j (L x)
    rw [hlin x hx]
    exact (chart _ hm.1).2

end HKRoundChart
end