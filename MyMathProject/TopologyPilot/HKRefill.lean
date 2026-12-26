import MyMathProject.TopologyPilot.HKGeometric

/-!
# Turning an arbitrary topological compression into a loop theorem input

A continuous parameterisation of the normal disk need not itself be PL.
Recover a filling of a standard longitude by a boundary homotopy. This
lets the loop theorem produce a different, genuinely PL disk.
-/
noncomputable section
namespace HKRim
open HKDisk HKDisk.Tube HKSpace HKCriterion HKExterior HKLongitude HKPolygon
open HKCollarDisc HKProperFill Set Topology
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}

theorem longitude_bounds (hr : 0 < r) (he : solid r ⊆ e.source)
    (h : Compression e r) : ∃ k, Bounds (sectionCurve k) e r := by
  obtain ⟨γ,k,_,⟨f,emb,out,_,bd⟩,w⟩ := orient hr he h
  have eq : model 1 k = sectionCurve k := by ext z <;> simp [model,sectionCurve]
  rw [eq] at w
  refine ⟨k,bounds_homotopy hr he ?_ w⟩
  have cg : Continuous (fun z => e (atRadius r (γ z))) :=
    e.continuousOn.comp_continuous (by unfold atRadius; fun_prop)
      (fun z => he (level_mem hr.le (γ z)))
  let g := f ∘ HKPlaneDisc.homeo.symm
  have sub (z : Circle) : e (atRadius r (γ z)) ∈ range g := by
    refine image_subset_range g rim ?_
    rw [show g = f ∘ HKPlaneDisc.homeo.symm from rfl,image_comp,HKPlaneDisc.symm_image_rim,bd]
    exact ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨D,h0,inD,h1⟩ := contract_in_disk (emb.comp HKPlaneDisc.homeo.symm.isEmbedding) cg sub
  refine ⟨D,h0,fun p => ?_,h1⟩
  obtain ⟨z,hz⟩ := inD p
  rw [← hz]
  exact out _

theorem refill (hr : 0 < r) (he : solid r ⊆ e.source) (h : Compression e r) :
    ∃ (f : C(Square,exterior e r)) (b : C(Edge,Wall e r)),
      (∀ x : Edge, (f (inc x) : S3) = (b x : S3)) ∧
      (∀ x : Edge, longitude hr he (b x) = pair.loop x) := by
  obtain ⟨k,F,h0,out,h1⟩ := longitude_bounds hr he h
  have agrees (p q : HKProperFill.P) (eq : point p = point q) : F p = F q := by
    by_cases hp : (p.1 : ℝ) = 0
    · have a : p.1 = 0 := Subtype.ext hp
      have b := (point_time eq).symm.trans a
      exact (congrArg F (show p = (0,p.2) from Prod.ext a rfl)).trans
        (((h0 p.2).trans (h0 q.2).symm).trans
          (congrArg F (show q = (0,q.2) from Prod.ext b rfl)).symm)
    · exact congrArg F (point_inj hp eq)
  obtain ⟨f,cf,hf⟩ := HKPolygon.descend point_quotient F.continuous agrees
  have outside (z : HKPolygon.Disk) : f z ∈ exterior e r := by
    obtain ⟨p,rfl⟩ := point_surjective z
    rw [hf]
    exact out p
  refine ⟨⟨fun z => ⟨f (pair.box z),outside _⟩,
    (cf.comp pair.box.continuous).subtype_mk _⟩,given hr he k,?_,projection hr he k⟩
  intro x
  change f (pair.box (inc x)) = _
  rw [pair.rim,← point_one,hf,h1]
  rfl

end HKRim
end