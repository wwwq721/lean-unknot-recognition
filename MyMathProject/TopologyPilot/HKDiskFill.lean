import MyMathProject.TopologyPilot.HKDiskFrame
import MyMathProject.TopologyPilot.HKDiskPhase

/-!
# Winding obstruction from a disk avoiding the core

The filling may fail to be embedded. It only has to be a continuous
map contracting the given torus curve in the complement of the core.
Neither an exterior circle map nor a prescribed framing is required.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric Line

variable {r R : ℝ}

/-- Simultaneous radial paths from the axis to a torus curve. -/
def radialPaths (hr : 0 ≤ r) (γ : C(Circle,T)) : C(unitInterval × Circle,solid r) where
  toFun p := ⟨atRadius ((p.1 : ℝ) * r) (γ p.2), by
    apply solid_norm.mpr
    simpa [atRadius, abs_of_nonneg hr, abs_of_nonneg p.1.property.1] using
      mul_le_of_le_one_left hr p.1.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold atRadius
    fun_prop

def onAxis (hr : 0 ≤ r) : C(Circle,solid r) :=
  ⟨fun z => ⟨(z,0), ⟨mem_univ _, mem_closedBall_self hr⟩⟩, by fun_prop⟩

variable {B : Type} [TopologicalSpace B] {e : OpenPartialHomeomorph X B}
  {γ : C(Circle,T)} {D : C(unitInterval × Circle,B)}

/-- A nonzero section on the union of the tube and the filling is enough.
    This statement does not require a Euclidean ambient space. -/
theorem winding_of_section (hr : 0 < r) (big : r < R) (sub : solid R ⊆ e.source)
    (start : ∀ z, D (0,z) = D (0,1)) (avoid : ∀ p, D p ∉ e '' core)
    (edge : ∀ z, D (1,z) = e (atRadius r (γ z)))
    {A : Set B} (tub : e '' solid r ⊆ A) (filled : range D ⊆ A)
    (s : C(A,W)) (hs : ∀ x, s x ≠ 0 ∧ ∃ c : ℂ, s x = c • frame e R x) :
    ∃ p k : ℤ, ContinuousMap.Homotopic γ (model p (p * k)) := by
  have subr : solid r ⊆ e.source := fun x hx =>
    sub (solid_norm.mpr ((solid_norm.mp hx).trans big.le))
  let u : C(solid r,A) :=
    ⟨fun x => ⟨e x, tub ⟨x, x.property, rfl⟩⟩,
      (e.continuousOn.comp_continuous continuous_subtype_val
        (fun x : solid r => subr x.property)).subtype_mk _⟩
  let v : C(unitInterval × Circle,A) :=
    ⟨fun p => ⟨D p, filled ⟨p, rfl⟩⟩, D.continuous.subtype_mk _⟩
  have vec (x : A) : ∃ c : ℂ, c ≠ 0 ∧ s x = c • frame e R x := by
    obtain ⟨nz, c, hc⟩ := hs x
    exact ⟨c, fun h => nz (by rw [hc, h, zero_smul]), hc⟩
  have nf (x : solid r) : (s (u x)).1 ≠ 0 := by
    obtain ⟨c, hn, hc⟩ := vec (u x)
    rw [hc, Prod.smul_fst]
    exact smul_ne_zero hn (frame_first big sub x.property)
  have ns (p : unitInterval × Circle) : (s (v p)).2 ≠ 0 := by
    obtain ⟨c, hn, hc⟩ := vec (v p)
    rw [hc, Prod.smul_snd]
    exact smul_ne_zero hn (frame_second (hr.trans big) sub (avoid p))
  let P : C(solid r,Circle) :=
    ⟨fun x => phase (s (u x)).1, continuous_phase (s.continuous.comp u.continuous).fst nf⟩
  let Q : C(unitInterval × Circle,Circle) :=
    ⟨fun p => phase (s (v p)).2, continuous_phase (s.continuous.comp v.continuous).snd ns⟩
  refine phase_winding γ (P.comp (radialPaths hr.le γ)) Q (P.comp (onAxis hr.le)) (Q (0,1))
    ?_ ?_ ?_
  · intro z
    exact congrArg P (Subtype.ext (by simp [radialPaths, atRadius, onAxis]))
  · intro z
    have eq : v (0,z) = v (0,1) := Subtype.ext (start z)
    exact congrArg (fun x => phase (s x).2) eq
  · intro z
    have eq : u (radialPaths hr.le γ (1,z)) = v (1,z) := by
      apply Subtype.ext
      change e (atRadius ((↑(1 : unitInterval) : ℝ) * r) (γ z)) = D (1,z)
      simp [edge]
    obtain ⟨c, hn, hc⟩ := vec (v (1,z))
    change phase (s (v (1,z))).2 / phase (s (u (radialPaths hr.le γ (1,z)))).1 = _
    rw [eq, hc, show (v (1,z) : B) = _ from edge z, frame_level hr.le big sub]
    exact phase_ratio hn hr big (γ z).2

/-- An arbitrary continuous filling off the core in three-space forces
    the meridional winding to be a multiple of the longitudinal winding. -/
theorem winding_of_fill {e : OpenPartialHomeomorph X E} {D : C(unitInterval × Circle,E)}
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (start : ∀ z, D (0,z) = D (0,1)) (avoid : ∀ p, D p ∉ e '' core)
    (edge : ∀ z, D (1,z) = e (atRadius r (γ z))) :
    ∃ p k : ℤ, ContinuousMap.Homotopic γ (model p (p * k)) := by
  obtain ⟨R, big, subR⟩ := larger hr.le sub
  have c : IsCompact (e '' solid r ∪ range D) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (e.continuousOn.mono sub)).union (isCompact_range D.continuous)
  obtain ⟨s, hs⟩ := nonvanishing_on (continuous_frame (hr.trans big) subR)
    (frame_nonzero (hr.trans big) subR) c
  exact winding_of_section hr big subR start avoid edge subset_union_left subset_union_right s hs

end HKDisk.Tube

