import MyMathProject.TopologyPilot.HKRim
import MyMathProject.TopologyPilot.HKPL008

/-!
# Input to the PL loop theorem for a tame unknot

We use the projection to the longitudinal circle on the actual frontier
of the closed exterior. On the rim the projection is a homeomorphism,
with no orientation convention needed. There is no PL requirement on
the parametrisation of the tube or on its chosen curve.
-/
noncomputable section
namespace HKRim
open Set Metric Topology HKSpace HKDisk.Tube HKExterior HKPolygon HKCollarDisc
open PoincareMT.M76.Dehn HKLongitude
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}
abbrev Wall (e : OpenPartialHomeomorph X S3) (r : ℝ) := ↥(frontier (exterior e r))

theorem shell_mem (hr : 0 < r) (he : solid r ⊆ e.source) (z : T) :
    e (atRadius r z) ∈ frontier (exterior e r) := by
  rw [front hr he]
  exact ⟨_,(wall_iff _).mpr (by simp [atRadius,abs_of_pos hr]),rfl⟩

def shellCoord (hr : 0 < r) (he : solid r ⊆ e.source) (z : T) : Wall e r :=
  ⟨e (atRadius r z),shell_mem hr he z⟩

theorem shell_bij (hr : 0 < r) (he : solid r ⊆ e.source) :
    Function.Bijective (shellCoord hr he) := by
  constructor
  · intro a b hab
    have eq := e.injOn (he (level_mem hr.le a)) (he (level_mem hr.le b))
      (congrArg Subtype.val hab)
    have h : r • (a.2 : ℂ) = r • (b.2 : ℂ) := congrArg Prod.snd eq
    exact Prod.ext (congrArg (Prod.fst : X → Circle) eq) (Circle.ext (smul_right_injective ℂ hr.ne' h))
  · rintro ⟨x,hx⟩
    rw [front hr he] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    have hn := (wall_iff _).mp hp
    have nz : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ hr.ne')
    have eq : atRadius r (p.1,phase p.2) = p := by
      refine Prod.ext rfl ?_
      change r • (phase p.2 : ℂ) = p.2
      rw [phase_coe nz,hn,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    exact ⟨(p.1,phase p.2),Subtype.ext (congrArg e eq)⟩

def shellHomeo (hr : 0 < r) (he : solid r ⊆ e.source) : T ≃ₜ Wall e r :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (shell_bij hr he))
    ((e.continuousOn.comp_continuous (show Continuous (atRadius r) by unfold atRadius; fun_prop)
      (fun z => he (level_mem hr.le z))).subtype_mk _)

def longitude (hr : 0 < r) (he : solid r ⊆ e.source) : C(Wall e r,Circle) :=
  ⟨fun y => ((shellHomeo hr he).symm y).1,(shellHomeo hr he).symm.continuous.fst⟩

def given (hr : 0 < r) (he : solid r ⊆ e.source) (k : ℤ) : C(Edge,Wall e r) :=
  ⟨fun z => shellHomeo hr he (sectionCurve k (pair.loop z)),
    (shellHomeo hr he).continuous.comp ((sectionCurve k).continuous.comp pair.loop.continuous)⟩

theorem projection (hr : 0 < r) (he : solid r ⊆ e.source) (k : ℤ) (z : Edge) :
    longitude hr he (given hr he k z) = pair.loop z := by
  change ((shellHomeo hr he).symm (shellHomeo hr he _)).1 = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem input (hr : 0 < r) (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    ∃ (f : C(Square,exterior e r)) (b : C(Edge,Wall e r)),
      (∀ x : Edge, (f (inc x) : S3) = (b x : S3)) ∧
      (∀ x : Edge, longitude hr he (b x) = pair.loop x) := by
  obtain ⟨k,_,_,⟨d⟩⟩ := HKCollarDisc.existence_same hr he h
  refine ⟨d.toExterior.comp ⟨pair.box,pair.box.continuous⟩,given hr he k,?_,projection hr he k⟩
  intro x
  change d.f (pair.box (inc x)) = _
  rw [pair.rim,d.edge]
  rfl

/-- If a circle-valued map contracts, it kills every based loop.
The conjugation takes care of the moving basepoint. -/
theorem killed {Y : Type} [TopologicalSpace Y] {z : Y} (ρ : Path z z)
    {a : C(Y,Circle)} {b : Circle} (h : a.Homotopic (ContinuousMap.const Y b)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ρ.map a.continuous)) = 1 := by
  obtain ⟨H⟩ := h
  have hh := H.loop_quotient_eq_whisker ρ
  have eq : ρ.map (ContinuousMap.const Y b).continuous =
      Path.refl (ContinuousMap.const Y b z) := by ext; rfl
  rw [hh,eq]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm]
  rfl

end HKRim
end