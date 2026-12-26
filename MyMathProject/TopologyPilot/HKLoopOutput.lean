import MyMathProject.TopologyPilot.HKLoopInput

/-!
# From a marked PL disk to a compression of the tubular boundary

The new curve may differ from the one used in the input. Its longitudinal
projection remains essential, and its entire parametrisation is simple.
-/
noncomputable section
namespace HKRim
open Set Metric Topology HKSpace HKDisk.Tube HKExterior HKPolygon HKCollarDisc
open PoincareMT.M76.Dehn HKLongitude HKCriterion
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}

def Compression (e : OpenPartialHomeomorph X S3) (r : ℝ) : Prop :=
  ∃ γ : C(Circle,T), Function.Injective γ ∧ Essential γ ∧ Embedded e r γ

theorem rim_image (j : V → S3) :
    j '' sphere 0 1 = (fun z : Disk => j (pair.box.symm z).val) '' outer := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    let u : Square := ⟨x,sphere_subset_closedBall hx⟩
    refine ⟨pair.box u,(rim_iff pair u).mpr hx,?_⟩
    simp only [Homeomorph.symm_apply_apply,u]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨_,(rim_iff pair (pair.box.symm z)).mp ?_,rfl⟩
    rwa [Homeomorph.apply_symm_apply]

theorem output (hr : 0 < r) (he : solid r ⊆ e.source)
    (j : V → S3) (rim : C(Edge,Wall e r))
    (hi : IsEmbedding (fun x : Square => j x))
    (maps : MapsTo j (closedBall 0 1) (exterior e r))
    (edge : ∀ x : Edge, j x = (rim x : S3))
    (proper : ∀ z : Square, j z ∈ frontier (exterior e r) ↔ z.val ∈ sphere 0 1)
    (essential : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((squareRimLoop.map rim.continuous).map (longitude hr he).continuous)) ≠ 1) :
    ∃ γ : C(Circle,T), Function.Injective γ ∧ Essential γ ∧
      j '' sphere 0 1 = e '' (atRadius r '' range γ) ∧ Embedded e r γ := by
  let γ : C(Circle,T) := ⟨fun z => (shellHomeo hr he).symm (rim (pair.loop.symm z)),
    (shellHomeo hr he).symm.continuous.comp (rim.continuous.comp pair.loop.symm.continuous)⟩
  let f : Disk → S3 := fun z => j (pair.box.symm z).val
  have boundary (z : Circle) : f (rimPoint z) = e (atRadius r (γ z)) := by
    have hx : pair.box.symm (rimPoint z) = inc (pair.loop.symm z) := by
      apply pair.box.injective
      rw [Homeomorph.apply_symm_apply,pair.rim,Homeomorph.apply_symm_apply]
    change j (pair.box.symm (rimPoint z)).val =
      ((shellHomeo hr he (γ z)) : S3)
    rw [hx]
    change j (pair.loop.symm z) =
      ((shellHomeo hr he ((shellHomeo hr he).symm (rim (pair.loop.symm z)))) : S3)
    rw [edge,Homeomorph.apply_symm_apply]
  have emb : IsEmbedding f := hi.comp pair.box.symm.isEmbedding
  have bd : f '' outer = e '' (atRadius r '' range γ) := by
    rw [← range_rimPoint,← range_comp,← range_comp,← range_comp]
    exact congrArg range (funext boundary)
  refine ⟨γ,?_,?_,(rim_image j).trans bd,f,emb,fun z => maps (pair.box.symm z).property,?_,bd⟩
  · intro z w eq
    have h := emb.injective (show f (rimPoint z) = f (rimPoint w) by rw [boundary,boundary,eq])
    exact Circle.ext (congrArg (fun u : Disk => u.val) h)
  · intro h
    let a : C(Edge,Circle) := (longitude hr he).comp rim
    let L : C(Edge,Circle) := ⟨pair.loop,pair.loop.continuous⟩
    have hc := ((ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(T,Circle))).comp h).comp
      (ContinuousMap.Homotopic.refl L)
    have heq : ContinuousMap.fst.comp (γ.comp L) = a := by
      ext z
      simp [γ,L,longitude,a]
    have ceq : (ContinuousMap.fst : C(T,Circle)).comp ((model 0 0).comp L) =
        ContinuousMap.const Edge 1 := by ext z; simp [model]
    have h' : a.Homotopic (ContinuousMap.const Edge 1) := by
      rw [← heq,← ceq]
      exact hc
    exact essential (killed squareRimLoop h')
  · intro z hz
    by_contra hn
    have h : j (pair.box.symm z) ∈ frontier (exterior e r) :=
      ⟨subset_closure (maps (pair.box.symm z).property),hn⟩
    have h' := (rim_iff pair _).mpr ((proper _).mp h)
    rw [Homeomorph.apply_symm_apply] at h'
    exact hz h'

end HKRim
end