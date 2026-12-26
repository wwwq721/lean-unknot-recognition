import MyMathProject.TopologyPilot.HKShearCollar
import MyMathProject.TopologyPilot.HKShearLift
import MyMathProject.TopologyPilot.HKPrimitive

/-!
# Ambient isotopy between the core and a longitudinal torus curve

For the classical torus classification compare Rolfsen, *Knots and Links*,
§2.C. Here the motions are constructed directly in three dimensions.
An angle extension, two normal displacements and a shear turn the loop
into a section over longitude. A fiberwise motion then reaches the core.
-/

noncomputable section
namespace HKShear
open HKDisk HKDisk.Tube HKSpace Set Topology Metric

variable {r : ℝ} {γ : C(Circle,T)}

/-- The first winding can have either sign. The second winding is
unrestricted, and neither coordinate is assumed to be monotone. -/
theorem core_to_shell {e : OpenPartialHomeomorph X E}
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (simple : Function.Injective γ) {p q : ℤ} (unit : p = 1 ∨ p = -1)
    (w : ContinuousMap.Homotopic γ (model p q)) :
    Ambient (e '' core) (shell e r (range γ)) := by
  obtain ⟨a,ha⟩ := angle simple w
  let f := polar.trans e
  have level (x : T) : (x,Real.log r) ∈ f.source := by
    refine ⟨show (x,Real.log r) ∈ polar.source from trivial,?_⟩
    change polar (x,Real.log r) ∈ e.source
    rw [polar_level hr]
    exact sub (level_mem hr.le x)
  have same (δ : Circle → T) :
      f '' range (fun z => (δ z,Real.log r)) = shell e r (range δ) := by
    rw [shell,← range_comp,← range_comp,← range_comp]
    apply congrArg range
    funext z
    exact congrArg e (polar_level hr (δ z))
  have move := correct_first level unit a ha
  let v (z : Circle) := (γ (z ^ p)).2
  have cv : Continuous v := by unfold v; fun_prop
  have graph_eq : range (fun z : Circle => (z ^ p,(γ z).2)) =
      range (fun z : Circle => (z,v z)) := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨z ^ p,Prod.ext rfl (by simp [v,twice unit])⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨z ^ p,Prod.ext (twice unit z) rfl⟩
  rw [same γ,same (fun z => (z ^ p,(γ z).2)),graph_eq] at move
  exact (section_ambient hr.le sub cv).trans move.symm

variable {e : OpenPartialHomeomorph X S3}

/-- A simple essential curve of class (p, pk) is ambient isotopic to
the core in S³, with no torus classification hypothesis. -/
theorem sphere_classified
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (simple : Function.Injective γ) (essential : Essential γ)
    {p k : ℤ} (w : ContinuousMap.Homotopic γ (model p (p * k))) :
    Ambient3 (e '' core) (e '' (atRadius r '' range γ)) := by
  have unit := HKPrimitive.longitudinal simple (essential.nonzero w) w
  obtain ⟨R,big,_,q,hq⟩ := room_beyond hr sub
  have incl : solid r ⊆ solid R := fun _ hx => solid_norm.mpr ((solid_norm.mp hx).trans big.le)
  have c : core ⊆ solid r := by
    rintro _ ⟨z,rfl⟩
    exact ⟨mem_univ _,mem_closedBall_self hr.le⟩
  have d : atRadius r '' range γ ⊆ solid r := by
    rintro _ ⟨z,_,rfl⟩
    exact level_mem hr.le z
  exact relative_chart sub c d ⟨q,fun h => hq (image_mono incl h)⟩
    (fun _ h => core_to_shell hr h simple unit w)

/-- The disk determines its own winding constraint, including framing. -/
theorem sphere_core_to_boundary
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (simple : Function.Injective γ) (essential : Essential γ)
    {f : disk → S3} (emb : IsEmbedding f)
    (boundary : f '' rim = e '' (atRadius r '' range γ))
    (disj : Disjoint (range f) (e '' core)) :
    Ambient3 (e '' core) (e '' (atRadius r '' range γ)) := by
  obtain ⟨p,k,w⟩ := sphere_disk_winding hr sub emb boundary disj
  exact sphere_classified hr sub simple essential w

end HKShear
