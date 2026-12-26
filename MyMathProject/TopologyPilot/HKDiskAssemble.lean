import MyMathProject.TopologyPilot.HKDiskPatch
import Mathlib.Topology.IsLocalHomeomorph

/-! Assembling local coordinates along an embedded compact set. One map
    is given on the pieces. The pieces need only define local charts near
    each point and have no double points on the compact set itself. -/

noncomputable section
namespace HKDisk
open Set Topology Filter Metric

/-- Pointwise chart conditions and injectivity on a compact subset give
    a single open chart on a neighborhood of the entire subset. -/
theorem compact_coordinates {X : Type} [TopologicalSpace X] [Nonempty X] {s : Set X}
    {f : X → E} (compact : IsCompact s) (injective : InjOn f s)
    (charts : IsLocalHomeomorphOn f s) :
    ∃ e : OpenPartialHomeomorph X E, s ⊆ e.source ∧ f = e := by
  let V := {x : X | ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧ f = e}
  have op : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨e, hx, he⟩
    exact mem_of_superset (e.open_source.mem_nhds hx) fun y hy => ⟨e, hy, he⟩
  have sv : s ⊆ V := fun x hx => charts x hx
  obtain ⟨u, ou, su, inj⟩ := injective.exists_isOpen_superset compact
    (fun _ hx => charts.continuousAt hx) (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := charts x hx
      exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩)
  let w := u ∩ V
  have ow : IsOpen w := ou.inter op
  have hw : IsLocalHomeomorphOn f w := fun _ hx => hx.2
  have iw : InjOn f w := inj.mono inter_subset_left
  have openmap : IsOpenMap (w.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    change 𝓝 (f x) ≤ map (f ∘ (Subtype.val : w → X)) (𝓝 x)
    rw [← map_map, map_nhds_subtype_val, ow.nhdsWithin_eq x.property,
      hw.map_nhds_eq x.property]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict iw.toPartialEquiv
    hw.continuousOn openmap ow, fun x hx => ⟨su hx, sv hx⟩, rfl⟩

theorem disk_compact : IsCompact disk := by
  have hs : IsClosed disk :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2) continuous_const)
  exact (isCompact_closedBall (0 : E) 1).of_isClosed_subset hs (fun x hx => by
    rw [mem_closedBall, dist_zero_right]; exact hx.1)

/-- No ambient extension of the assembled disk is required. The local
    chart data are required all the way to its boundary. -/
theorem assembled_patch {f : E → E} (inj : InjOn f disk) (charts : IsLocalHomeomorphOn f disk)
    {p : plane} (hp : ‖p‖ < 1) (reg : PlanePatch f p) : RegularDisk (f '' standard) := by
  obtain ⟨e, sub, rfl⟩ := compact_coordinates disk_compact inj charts
  exact regularAt_regularDisk sub (p := p) hp p.property (planePatch_regularAt reg)

/-- Merely affine behavior on one open patch of the disk suffices, since
    the given disk is already injective. -/
theorem assembled_affine {f : E → E} (inj : InjOn f disk) (charts : IsLocalHomeomorphOn f disk)
    {p : plane} (hp : ‖p‖ < 1) (B : plane →L[ℝ] E) (v : E)
    (eq : ∀ᶠ x : plane in 𝓝 p, B x + v = f x) : RegularDisk (f '' standard) := by
  obtain ⟨e, sub, rfl⟩ := compact_coordinates disk_compact inj charts
  have hs : (p : E) ∈ e.source := sub ⟨hp.le, p.property⟩
  exact assembled_patch inj charts hp ⟨B, affinePatch_injective hs eq,
    (B.hasStrictFDerivAt.add_const v).congr_of_eventuallyEq eq⟩

end HKDisk

