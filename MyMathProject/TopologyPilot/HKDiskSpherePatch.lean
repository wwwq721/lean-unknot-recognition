import MyMathProject.TopologyPilot.HKDiskSphereAmbient

/-!
# A charted spanning disk in the three-sphere

Only one interior patch must be regular in finite coordinates. The rest
of the disk may pass through infinity. First shrink in a chart containing
the disk, then straighten in the original Euclidean coordinates.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric HKSpace

def finiteChart : OpenPartialHomeomorph E S3 :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph (OnePoint.some : E → S3)

/-- Only the restriction to the two-dimensional plane is differentiated. -/
def SpherePlanePatch (d : OpenPartialHomeomorph E S3) (p : plane) : Prop :=
  d p ∈ finiteChart.target ∧ PlanePatch (fun x => finiteChart.symm (d x)) p

variable {d : OpenPartialHomeomorph E S3}

theorem disk_outside (sub : disk ⊆ d.source) : ∃ q, q ∉ d '' disk := by
  have h0 : (0 : E) ∈ d.source := sub ⟨by simp, rfl⟩
  obtain ⟨δ,hδ,small⟩ := Metric.isOpen_iff.mp d.open_source 0 h0
  let x : E := EuclideanSpace.single 2 (δ / 2)
  have hx : x ∈ d.source := small (mem_ball_zero_iff.mpr (by
    simpa [x, abs_of_pos hδ] using half_lt_self hδ))
  refine ⟨d x, ?_⟩
  rintro ⟨y,hy,eq⟩
  have h : x 2 = 0 := (d.injOn (sub hy) hx eq) ▸ hy.2
  exact (half_pos hδ).ne' (by simpa [x] using h)

theorem sphere_shrink (sub : disk ⊆ d.source) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Ambient3 (d '' standard) (d '' circle r) :=
  relative_chart sub standard_subset_disk (circle_in_disk hr hr') (disk_outside sub)
    (fun _ h => Chart.shrink h hr hr')

/-- A regular Euclidean germ of the disk at its center is enough to
    straighten the small circle, even when the original disk meets infinity. -/
theorem sphere_regular_center (sub : disk ⊆ d.source)
    {f : E → E} {A : E ≃L[ℝ] E} (hf : HasStrictFDerivAt f A.toContinuousLinearMap 0)
    (he : ∀ᶠ x in 𝓝 (0 : E), x ∈ disk → OnePoint.some (f x) = d x) :
    Unknot (d '' standard) := by
  obtain ⟨U,hu,hit⟩ := Perturb.near_linear hf
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu he)
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (half_pos hε) zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  have inU : circle r ⊆ U ∩ {x | x ∈ disk → OnePoint.some (f x) = d x} := by
    intro x hx
    apply hsub
    rw [mem_ball, dist_zero_right, circle_norm hr hx]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have eq : inSphere (f '' circle r) = d '' circle r := by
    rw [inSphere, image_image]
    exact image_congr fun _ hx => (inU hx).2 (circle_in_disk hr hr' hx)
  have core := hit (circle r) (fun _ hx => (inU hx).1)
  have a : Ambient standard (A '' circle r) :=
    (Mat.linear A).trans ((standard_circle hr hr').conj A.toHomeomorph)
  have straight := extend_ambient (core.symm.trans a.symm)
  rw [eq] at straight
  exact sphere_trans (sphere_shrink sub hr hr') straight

/-- A single regular point in the interior parameter plane suffices. -/
theorem sphere_patch_unknot (sub : disk ⊆ d.source) {p : plane} (hp : ‖p‖ < 1)
    (patch : SpherePlanePatch d p) : Unknot (d '' standard) := by
  obtain ⟨finite, reg⟩ := patch
  obtain ⟨f,A,hf,he⟩ := planePatch_regularAt reg
  have mem : (p : E) ∈ d.source := sub ⟨hp.le,p.property⟩
  have near : ∀ᶠ x in 𝓝 (p : E), d x ∈ finiteChart.target :=
    (d.continuousAt mem).eventually (finiteChart.open_target.eventually_mem finite)
  obtain ⟨H,hm,hb,hu⟩ := Shift.shift_exists (p : E) hp p.property
  let g := H.transOpenPartialHomeomorph d
  have eq : g '' standard = d '' standard := image_congr fun x hx => congrArg d (hb hx)
  rw [← eq]
  refine sphere_regular_center (d := g) (fun _ hx => sub (hm hx))
    (f := fun x => f (x + p)) (A := A) ?_ ?_
  · have ha : HasStrictFDerivAt (fun x : E => x + p) (ContinuousLinearMap.id ℝ E) (0 : E) :=
      (hasStrictFDerivAt_id (0 : E)).add_const (p : E)
    have h : HasStrictFDerivAt f A.toContinuousLinearMap ((0 : E) + p) := by simpa using hf
    exact h.comp (0 : E) ha
  · have h : Filter.Tendsto (fun x : E => x + p) (𝓝 0) (𝓝 (p : E)) := by
      simpa using! (continuous_id.add (continuous_const (y := (p : E)))).tendsto (0 : E)
    filter_upwards [hu,h.eventually he,h.eventually near] with x hx heq hfin
    intro xd
    change finiteChart (f (x + p)) = d (H x)
    rw [← hx] at heq hfin ⊢
    rw [heq (hm xd), finiteChart.right_inv hfin]

/-- In finite coordinates any affine face gives the patch, since chart
    injectivity already forces the affine derivative to have rank two. -/
theorem sphere_affine_patch (sub : disk ⊆ d.source) {p : plane} (hp : ‖p‖ < 1)
    (B : plane →L[ℝ] E) (v : E)
    (aff : ∀ᶠ x : plane in 𝓝 p, OnePoint.some (B x + v) = d x) :
    SpherePlanePatch d p := by
  have ord (x : E) : x ∈ finiteChart.source := trivial
  have f : d p ∈ finiteChart.target := by
    rw [← aff.self_of_nhds]
    exact finiteChart.map_source (ord _)
  let e := d.trans finiteChart.symm
  have hs : (p : E) ∈ e.source := ⟨sub ⟨hp.le,p.property⟩,f⟩
  have eq : ∀ᶠ x : plane in 𝓝 p, B x + v = e x := by
    filter_upwards [aff] with x hx
    change B x + v = finiteChart.symm (d x)
    rw [← hx]
    exact (finiteChart.left_inv (ord _)).symm
  exact ⟨f, B, affinePatch_injective hs eq,
    (B.hasStrictFDerivAt.add_const v).congr_of_eventuallyEq eq⟩

end HKDisk.Tube

