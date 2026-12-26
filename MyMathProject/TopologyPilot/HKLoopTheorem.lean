import MyMathProject.TopologyPilot.HKRefill
import MyMathProject.TopologyPilot.HKPL063
import MyMathProject.TopologyPilot.HKPL064

/-!
# The marked loop theorem applied to an unknot exterior

The marked relatively open subset is the entire frontier. The target
of the marking is the longitudinal circle. No piecewise linearity of
the original parametrised curve, nor any fixed-boundary Dehn axiom,
is used. The chosen ambient PL domain is an explicit input.
-/
noncomputable section
namespace HKRim
open Set Metric Topology HKSpace HKDisk.Tube HKExterior HKPresentation HKCriterion
open HKTile HKHaken PoincareMT.M76 PoincareMT.M76.Dehn
variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {ι : Type*}
variable {t : ℕ} {P : Triangulation t}

theorem pl_of_input (hr : 0 < r) (he : solid r ⊆ e.source) {A : Charts ι}
    (pl : PLDomain A (exterior e r)) (data :
      ∃ (f : C(Square,exterior e r)) (b : C(Edge,Wall e r)),
        (∀ x : Edge, (f (inc x) : S3) = (b x : S3)) ∧
        (∀ x : Edge, longitude hr he (b x) = pair.loop x)) : PLCompression A hr he := by
  obtain ⟨f,b,hb,hp⟩ := data
  have isopen : IsOpen ((Subtype.val : Wall e r → S3) ⁻¹' frontier (exterior e r)) := by
    rw [show (Subtype.val : Wall e r → S3) ⁻¹' frontier (exterior e r) = univ from
      eq_univ_of_forall (fun z => z.property)]
    exact isOpen_univ
  let back : C(Circle,Edge) := ⟨pair.loop.symm,pair.loop.symm.continuous⟩
  have section' : ∀ x, back (((longitude hr he).comp b) x) = x := by
    intro x
    change pair.loop.symm (longitude hr he (b x)) = x
    rw [hp,Homeomorph.symm_apply_apply]
  have hclass := squareRimLoop_map_class_ne_one_of_retraction
    ((longitude hr he).comp b) back section'
  exact exists_marked_boundary_disk_with_essential_image A (exterior e r) pl
    (frontier (exterior e r)) (Subset.refl _) isopen f b hb (longitude hr he) hclass

theorem pl_disk (hr : 0 < r) (he : solid r ⊆ e.source) {A : Charts ι}
    (pl : PLDomain A (exterior e r)) (h : Unknot (e '' core)) :
    PLCompression A hr he := pl_of_input hr he pl (input hr he h)

theorem pl_iff_compression (hr : 0 < r) (he : solid r ⊆ e.source) {A : Charts ι}
    (pl : PLDomain A (exterior e r)) :
    PLCompression A hr he ↔ Compression e r :=
  ⟨fun h => h.embedded,fun h => pl_of_input hr he pl (refill hr he h)⟩

theorem compression (hr : 0 < r) (he : solid r ⊆ e.source) {A : Charts ι}
    (pl : PLDomain A (exterior e r)) (h : Unknot (e '' core)) :
    Compression e r := (pl_disk hr he pl h).embedded

theorem oriented_compression (hr : 0 < r) (he : solid r ⊆ e.source) {A : Charts ι}
    (pl : PLDomain A (exterior e r)) (h : Unknot (e '' core)) :
    ∃ (γ : C(Circle,T)) (k : ℤ), Function.Injective γ ∧ Embedded e r γ ∧
      γ.Homotopic (model 1 k) :=
  orient hr he (compression hr he pl h)

theorem normalized (C : Chart P e r) {A : Charts ι}
    (pl : PLDomain A (exterior e r)) (reg : NormalizePL A C)
    (h : Unknot (e '' core)) : ∃ x, Candidate C x := by
  obtain ⟨x,hx⟩ := reg (pl_disk C.positive C.source pl h)
  exact ⟨x,(essential_disk_iff C x).mp hx⟩

end HKRim
end