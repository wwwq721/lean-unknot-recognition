import MyMathProject.TopologyPilot.HKDegree
import MyMathProject.TopologyPilot.HKDiskEssential

/-! An essential peripheral loop bounding a continuous disk in the exterior. -/
noncomputable section
namespace HKExterior
open HKSpace HKDisk HKDisk.Tube Set Topology HKDegree
variable {M : Type} [TopologicalSpace M] {e : OpenPartialHomeomorph X M} {r : ℝ}

theorem fst_winding {γ : C(Circle,T)} {p q : ℤ}
    (h : ContinuousMap.Homotopic γ (model p q)) :
    ContinuousMap.Homotopic (⟨fun z => (γ z).1,γ.continuous.fst⟩ : C(Circle,Circle))
      (power p) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun x => (H x).1,H.continuous.fst⟩,?_,?_⟩⟩
  · intro z
    exact congrArg Prod.fst (H.apply_zero z)
  · intro z
    exact congrArg Prod.fst (H.apply_one z)

theorem peripheral (hr : 0 < r) (he : solid r ⊆ e.source) (d : Filling e r) :
    ∃ γ : C(Circle,T), Essential γ ∧
      (∀ p q, ContinuousMap.Homotopic γ (model p q) → p = 1) ∧
      (∀ z, d.cap (d.link z) = e (atRadius r (γ z))) := by
  let w (z : Circle) := e.symm (d.cap (d.link z))
  have a (z : Circle) : ‖(w z).2‖ = r ∧ e (w z) = d.cap (d.link z) ∧
      d.cap (d.link z) ∈ e.target := by
    obtain ⟨p,hp,eq⟩ := d.boundary z
    have h := (wall_iff p).mp hp
    have m := he ((solid_iff p).mpr h.le)
    have k : w z = p := by unfold w; rw [← eq,e.left_inv m]
    rw [k]
    exact ⟨h,eq,eq ▸ e.map_source m⟩
  have cw : Continuous w := e.symm.continuousOn.comp_continuous
    (d.cc.comp d.cont) (fun z => (a z).2.2)
  have nz (z : Circle) : (w z).2 ≠ 0 := norm_ne_zero_iff.mp ((a z).1.symm ▸ hr.ne')
  let γ : C(Circle,T) := ⟨fun z => ((w z).1,phase (w z).2),
    cw.fst.prodMk (continuous_phase cw.snd nz)⟩
  have deg (p q : ℤ) (h : ContinuousMap.Homotopic γ (model p q)) : p = 1 :=
    degree d p (fst_winding h)
  refine ⟨γ,fun h => zero_ne_one (deg 0 0 h),deg,fun z => ?_⟩
  have eq : atRadius r (γ z) = w z := by
    apply Prod.ext
    · rfl
    · change r • (phase (w z).2 : ℂ) = (w z).2
      rw [phase_coe (nz z),(a z).1,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [eq,(a z).2.1]

theorem cone (d : Filling e r) :
    ∃ D : C(unitInterval × Circle,M), (∀ z, D (0,z) = D (0,1)) ∧
      (∀ p, D p ∈ exterior e r) ∧ ∀ z, D (1,z) = d.cap (d.link z) := by
  refine ⟨⟨fun q => d.cap (HKCap.shrink q.1 (d.link q.2)),
    d.cc.comp (HKCap.continuous_shrink.comp
      (continuous_fst.prodMk (d.cont.comp continuous_snd)))⟩,?_,fun p => d.ext _,?_⟩
  · intro z
    have hz : HKCap.shrink 0 (d.link z) = HKCap.shrink 0 (d.link 1) := by
      apply Subtype.ext
      simp [HKCap.shrink]
    exact congrArg d.cap hz
  · intro z
    exact congrArg d.cap (HKCap.shrink_one _)

def Peripheral (e : OpenPartialHomeomorph X M) (r : ℝ) : Prop :=
  ∃ γ : C(Circle,T), Essential γ ∧
    (∀ p q, ContinuousMap.Homotopic γ (model p q) → p = 1) ∧
    ∃ D : C(unitInterval × Circle,M), (∀ z, D (0,z) = D (0,1)) ∧
      (∀ p, D p ∈ exterior e r) ∧ ∀ z, D (1,z) = e (atRadius r (γ z))

theorem unknot_peripheral {e : OpenPartialHomeomorph X S3} (hr : 0 < r)
    (he : solid r ⊆ e.source) (h : Unknot (e '' core)) : Peripheral e r := by
  obtain ⟨d⟩ := necessary hr he h
  obtain ⟨γ,hg,hp,hb⟩ := peripheral hr he d
  obtain ⟨D,h0,hext,hed⟩ := cone d
  exact ⟨γ,hg,hp,D,h0,hext,fun z => (hed z).trans (hb z)⟩

end HKExterior