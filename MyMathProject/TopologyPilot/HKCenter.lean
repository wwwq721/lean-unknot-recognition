import MyMathProject.TopologyPilot.HKFacePatch
import MyMathProject.TopologyPilot.HKGeometric

/-!
# From a chartwise PL square to a regular patch of an ambient disk

Only transitions from the chosen atlas to the finite chart are used.
They need to be locally piecewise affine near the image of the center,
away from infinity. The center itself may map to infinity.
-/
noncomputable section
namespace HKCenter

open HKSpace HKRim HKDisk HKDisk.Tube HKFacePatch Set Metric Geometry Topology

variable {ι : Type*} {A : Charts ι} {j : V → S3} {a : OpenPartialHomeomorph E S3}
    {U : Set S3} {δ : ℝ}

/-- The coordinate changes on the finite part of a specified region. -/
def CompatibleOn (A : Charts ι) (U : Set S3) : Prop :=
  ∀ i, LocallyPiecewiseAffineOn (finiteChart.symm ∘ (A i).symm)
    ((A i).target ∩ (A i).symm ⁻¹' (U ∩ finiteChart.target))

/-- Compatibility on each full overlap with finite Euclidean coordinates. -/
def Compatible (A : Charts ι) : Prop :=
  ∀ i, LocallyPiecewiseAffineOn (finiteChart.symm ∘ (A i).symm)
    ((A i).target ∩ (A i).symm ⁻¹' finiteChart.target)

/-- At an interior parameter, a relative coordinate neighborhood contains
an ambient open set. Shrink to a finite polyhedron in the overlap, so the
Euclidean coordinate formula is valid on the whole resulting carrier. -/
theorem finite_coordinates_near (hc : CompatibleOn A U)
    (hj : PolyhedralPLInCharts A j (closedBall 0 1)) {x : V}
    (hx : x ∈ interior (closedBall (0 : V) 1)) (hxU : j x ∈ U ∩ finiteChart.target) :
    ∃ D : Set V, x ∈ interior D ∧ MapsTo j D (U ∩ finiteChart.target) ∧
      FinitePiecewiseAffineOn (finiteChart.symm ∘ j) D := by
  obtain ⟨i, J, W, _, _, hW, hxW, hWJ, into, coord⟩ :=
    hj.coordinates ⟨x, interior_subset hx⟩
  have hxJ : x ∈ interior J.space := by
    obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hW
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mem_interior_iff_mem_nhds.mp hx, ho.mem_nhds (show x ∈ O from hxW)]
      with y hy hyo
    exact hWJ ⟨⟨y, hy⟩, hyo, rfl⟩
  have hxA := into (interior_subset hxJ)
  have hxT : ((A i) ∘ j) x ∈
      (A i).target ∩ (A i).symm ⁻¹' (U ∩ finiteChart.target) := by
    refine ⟨(A i).map_source hxA, ?_⟩
    change (A i).symm (A i (j x)) ∈ U ∩ finiteChart.target
    rwa [(A i).left_inv hxA]
  obtain ⟨K, hK, hxK, sub⟩ := SimplicialComplex.exists_finite_neighborhood_subset_normed
    isCompact_singleton
    ((coord.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior
      (hc i).isOpen) (singleton_subset_iff.mpr ⟨hxJ, hxT⟩)
  have subJ : K.space ⊆ J.space := fun _ hy => interior_subset (sub hy).1
  have back (y : V) (hy : y ∈ K.space) :
      (A i).symm (((A i) ∘ j) y) = j y := (A i).left_inv (into (subJ hy))
  have comp := (hc i).comp_finitePiecewiseAffineOn (coord.restrict K hK subJ)
    (fun _ hy => (sub hy).2)
  refine ⟨K.space, hxK (mem_singleton x), ?_, comp.congr ?_⟩
  · intro y hy
    rw [← back y hy]
    exact (sub hy).2.2
  · intro y hy
    exact congrArg finiteChart.symm (back y hy)

/-- A nontrivial neighborhood supplies a second parameter if the center
is the unique preimage of infinity. -/
private theorem finite_point (hi : InjOn j (closedBall 0 1))
    {W : Set V} (hW : W ∈ 𝓝 (0 : V)) :
    ∃ x ∈ W, x ∈ interior (closedBall (0 : V) 1) ∧ j x ∈ finiteChart.target := by
  have h0 : (0 : V) ∈ interior (closedBall (0 : V) 1) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)
  by_cases hfin : j 0 ∈ finiteChart.target
  · exact ⟨0, mem_of_mem_nhds hW, h0, hfin⟩
  have near : W ∩ interior (closedBall (0 : V) 1) ∈ 𝓝[≠] (0 : V) :=
    mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hW (isOpen_interior.mem_nhds h0))
  obtain ⟨x, ⟨hx, hxD⟩, hne⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem near (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : V)))
  refine ⟨x, hx, hxD, ?_⟩
  by_contra hn
  have outside (z : S3) (hz : z ∉ finiteChart.target) : z = OnePoint.infty := by
    apply OnePoint.notMem_range_coe_iff.mp
    rintro ⟨p,rfl⟩
    exact hz (finiteChart.map_source (show p ∈ finiteChart.source from mem_univ _))
  have h : j x = j 0 := (outside _ hn).trans (outside _ hfin).symm
  exact hne (hi (interior_subset hxD) (interior_subset h0) h)

/-- A linear change of central parameters carries the finite polyhedron
back to the disk plane. No bound on the operator norm of the change of
coordinates is needed. -/
theorem patch_on (hc : CompatibleOn A U) (hU : U ∈ 𝓝 (j 0))
    (hj : PolyhedralPLInCharts A j (closedBall 0 1)) (hi : InjOn j (closedBall 0 1))
    (L : plane ≃L[ℝ] V) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (eq : ∀ x : plane, ‖x‖ < δ → a x = j (L x)) : PLPatch a := by
  have hj0 : ContinuousAt j 0 :=
    hj.continuousOn.continuousAt
      (closedBall_mem_nhds _ one_pos)
  have near : L.symm ⁻¹' ball 0 δ ∈ 𝓝 (0 : V) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact ball_mem_nhds _ hd)
  obtain ⟨x, ⟨hx, hxu⟩, hxD, hfin⟩ := finite_point hi
    (Filter.inter_mem near (hj0.preimage_mem_nhds hU))
  obtain ⟨D, hxI, into, hf⟩ := finite_coordinates_near hc hj hxD ⟨hxu, hfin⟩
  let S := ball (0 : plane) δ ∩ L.symm '' interior D
  have sub : S ⊆ L.symm '' D := fun _ hy => image_mono interior_subset hy.2
  refine ⟨S, L.symm '' D, (finiteChart.symm ∘ j) ∘ L,
    isOpen_ball.inter (L.symm.isOpenMap _ isOpen_interior),
    ⟨L.symm x, hx, mem_image_of_mem _ hxI⟩,
    fun _ hy => (mem_ball_zero_iff.mp hy.1).trans_le hd1, sub,
    hf.precomp_affineEquiv L.toContinuousAffineEquiv, ?_⟩
  intro p hp
  have hpD : L p ∈ D := by
    obtain ⟨y, hy, rfl⟩ := sub hp
    rwa [L.apply_symm_apply]
  rw [eq p (mem_ball_zero_iff.mp hp.1)]
  exact finiteChart.right_inv (into hpD).2

theorem patch (hc : Compatible A)
    (hj : PolyhedralPLInCharts A j (closedBall 0 1)) (hi : InjOn j (closedBall 0 1))
    (L : plane ≃L[ℝ] V) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (eq : ∀ x : plane, ‖x‖ < δ → a x = j (L x)) : PLPatch a :=
  patch_on (U := univ) (by simpa [CompatibleOn, Compatible] using hc)
    Filter.univ_mem hj hi L hd hd1 eq

end HKCenter