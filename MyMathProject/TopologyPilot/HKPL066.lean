-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL017
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL038
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL050
import MyMathProject.TopologyPilot.HKPL054
import MyMathProject.TopologyPilot.HKPL065

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalDiskProduct
section
/-!
# The actual original-atlas product of a proper disk

The record retains the whole closed product, literal original disk
values and exact original-frontier preimage. Its producer follows
in the next module. See Hudson1969, pp.58--63 and rigidity034.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]

/-- A constructed original-chart product on the entire closed
source. No relative openness or lateral marking is included here.
See rigidity034, sections4--5. -/
structure OriginalDiskProduct
    (e : ι → OpenPartialHomeomorph X V3) (R : Set X) (j : V2 → X) where
  map : V2 × ℝ → X
  polyhedral : PolyhedralPLInCharts e map (D ×ˢ I)
  injective : InjOn map (D ×ˢ I)
  embedding : Topology.IsClosedEmbedding (fun z : (D ×ˢ I : Set (V2 × ℝ)) => map z)
  inside : MapsTo map (D ×ˢ I) R
  central : ∀ z ∈ D, map (z, 0) = j z
  proper : ∀ x ∈ D ×ˢ I, map x ∈ frontier R ↔ x.1 ∈ Q

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.IntrinsicDiskFaces
section
/-!
# The actual intrinsic disk face bounds and triangular cofaces

The retained original disk parameter embeds the complete marked graph
disk as the literal unit square. Its actual image dimension and convex
carrier purity give the original face bounds and cofaces.
See Hudson1969, pp.8--9, 15--19 and rigidity017, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1

/-- The literal retained parameter is injective on the whole graph
disk and has image exactly the original square. See rigidity017, section1. -/
theorem intrinsic_disk_parameter_image {X E : Type*}
    (F : X → E) (j : V2 → X) (u : E → V2)
    (hu : ∀ z : D, u (F (j z)) = (z : V2)) :
    InjOn u (F '' (j '' D)) ∧ u '' (F '' (j '' D)) = D := by
  constructor
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ h
    have hzv : z = v := (hu ⟨z, hz⟩).symm.trans (h.trans (hu ⟨v, hv⟩))
    exact congrArg (fun x => F (j x)) hzv
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rw [hu ⟨z, hz⟩]
      exact hz
    · intro z hz
      exact ⟨F (j z), ⟨j z, ⟨z, hz, rfl⟩, rfl⟩, hu ⟨z, hz⟩⟩

/-- The same intrinsic disk mark has dimension at most two and is
purely triangular, derived from its retained square parameter.
No dimension or purity premise is supplied. See rigidity017, section1. -/
theorem intrinsic_disk_face_dimensions
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (F : X → E) (j : V2 → X) (u : E → V2)
    (hspace : K.space = F '' (j '' D))
    (hu : ∀ z : D, u (F (j z)) = (z : V2)) (hf : K.AffineOnFaces u) :
    (∀ s ∈ K.faces, s.card ≤ 3) ∧
      ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  classical
  obtain ⟨hinj, himage⟩ := intrinsic_disk_parameter_image F j u hu
  have hi : InjOn u K.space := hspace.symm ▸ hinj
  let L := hf.embeddedImage hi
  have hL : L.faces.Finite := hf.embeddedImage_finite hi hK
  have hLs : L.space = D := by
    rw [hf.embeddedImage_space, hspace, himage]
  refine ⟨?_, ?_⟩
  · intro s hs
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      hf.face_card_le_of_injOn hi hs
  · intro s hs
    have hsL : s.image u ∈ L.faces :=
      (hf.image_mem_embeddedImage_iff hi (K.subset_space hs)).mpr hs
    have hcv : Convex ℝ L.space := hLs.symm ▸ convex_closedBall (0 : V2) 1
    have hint : (interior L.space).Nonempty := by
      rw [hLs, interior_closedBall']
      exact ⟨0, mem_ball_self zero_lt_one⟩
    obtain ⟨t, ht, hst, htc⟩ := L.exists_full_coface_of_convex_space hL hcv hint hsL
    obtain ⟨v, hv, hsv, hvc, _⟩ := hf.pullback_embeddedImage_coface hi hs ht hst
      (show t.card = 3 by simpa using htc)
    exact ⟨v, hv, hsv, hvc⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalDiskModelFacts
section
/-!
# Literal parameters and heights on the original disk model

The same inverse transports full marked membership. Its original square
parameter gives disk purity, while the fixed chart labels give affine
heights with precisely the whole disk as their zero set in the region.
See rigidity018, section4 and Hudson1969, pp.12--19, 58--63.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Every retained marked complex is finite. See rigidity018, section2. -/
theorem marked_finite (i : Fin 4) : (T.marked i).faces.Finite :=
  T.finite.subset (T.marked_le i)

/-- The actual original inverse is injective on the whole modeled
carrier. See rigidity018, section4. -/
theorem inverse_injOn : InjOn (fun x => (T.inverse x : X)) T.ambient.space := by
  intro x hx y hy hxy
  have h : T.model.symm ⟨x, hx⟩ = T.model.symm ⟨y, hy⟩ := by
    apply Subtype.ext
    exact (T.inverse_eq ⟨x, hx⟩).symm.trans (hxy.trans (T.inverse_eq ⟨y, hy⟩))
  exact congrArg Subtype.val (T.model.symm.injective h)

/-- Membership in the complete original region is exactly membership
in its retained full mark. See rigidity018, sections2--4. -/
theorem inverse_mem_region_iff {x : T.index → ℝ × V3} (hx : x ∈ T.ambient.space) :
    (T.inverse x : X) ∈ R ↔ x ∈ (T.marked 0).space := by
  rw [T.region_space]
  exact original_model_mem_image_iff T.model T.graph T.inverse T.model_eq T.inverse_eq
    (T.region_interior.trans interior_subset) ⟨x, hx⟩

/-- The literal original disk image is exactly the retained full disk
mark on the entire modeled carrier. See rigidity018, sections2--4. -/
theorem inverse_mem_disk_iff {x : T.index → ℝ × V3} (hx : x ∈ T.ambient.space) :
    (T.inverse x : X) ∈ j '' D ↔ x ∈ (T.marked 2).space := by
  rw [T.disk_space]
  apply original_model_mem_image_iff T.model T.graph T.inverse T.model_eq T.inverse_eq
    (z := ⟨x, hx⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact interior_subset (T.region_interior (T.disk_in_region hz))

/-- Every point of the same whole disk mark retains its original
square parameter and actual original inverse value. See rigidity018. -/
theorem parameter_disk_point {x : T.index → ℝ × V3} (hx : x ∈ (T.marked 2).space) :
    T.parameter x ∈ D ∧ j (T.parameter x) = (T.inverse x : X) :=
  disk_parameter_eq_model_inverse T.model T.graph T.inverse T.model_eq T.inverse_eq
    (fun _ hz => interior_subset (T.region_interior (T.disk_in_region hz)))
    T.parameter T.parameter_original (T.disk_space.subset hx)

/-- The original square parameter bounds every actual disk face.
See rigidity017, section1 and rigidity018, section4. -/
theorem disk_face_card_le {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) : s.card ≤ 3 :=
  (intrinsic_disk_face_dimensions (T.marked 2) (T.marked_finite 2)
    T.graph j T.parameter T.disk_space T.parameter_original
    (fun t ht => T.parameter_affine t (T.marked_le 2 ht))).1 s hs

/-- The original square parameter constructs a triangular coface of
every actual disk face, in the same mark. See rigidity018, section4. -/
theorem exists_disk_triangle_coface {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) :
    ∃ t ∈ (T.marked 2).faces, s ⊆ t ∧ t.card = 3 :=
  (intrinsic_disk_face_dimensions (T.marked 2) (T.marked_finite 2)
    T.graph j T.parameter T.disk_space T.parameter_original
    (fun t ht => T.parameter_affine t (T.marked_le 2 ht))).2 s hs

/-- The literal labelled normal coordinate of the selected original
chart at a disk vertex. See rigidity016 and rigidity018, section4. -/
def height (p : (T.marked 2).vertices) (x : T.index → ℝ × V3) : ℝ :=
  T.weight (T.chart_index p) * (T.chart (T.chart_index p) (T.inverse x)).2

open Classical in
/-- A fixed scalar normal projection is affine on every whole selected
star face. No regularity of a product chart is used. See rigidity018. -/
theorem height_affine (p : (T.marked 2).vertices) :
    (T.ambient.closedStar p).AffineOnFaces (T.height p) := by
  let a : C3 →L[ℝ] ℝ :=
    T.weight (T.chart_index p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  exact (T.star_affine p).postcomp a.toContinuousAffineMap

open Classical in
/-- The entire region part of a selected star has exactly the whole
original disk mark as the height zero set. See rigidity018, section4. -/
theorem height_eq_zero_iff (p : (T.marked 2).vertices)
    {x : T.index → ℝ × V3} (hx : x ∈ (T.ambient.closedStar p).space)
    (hxR : x ∈ (T.marked 0).space) : T.height p x = 0 ↔ x ∈ (T.marked 2).space := by
  have hstar : T.ambient.closedStar p ≤ T.ambient := fun _ ht => ht.1
  have hxK : x ∈ T.ambient.space :=
    SimplicialComplex.space_subset_of_le hstar hx
  have hxsource := T.star_source p hx
  have hxregion : (T.inverse x : X) ∈ R := (T.inverse_mem_region_iff hxK).mpr hxR
  rw [height, mul_eq_zero, or_iff_right (T.weight_nonzero (T.chart_index p))]
  apply Iff.trans _ (T.inverse_mem_disk_iff hxK)
  rcases T.chart_model (T.chart_index p) with hi | hb
  · exact (hi.2 _ hxsource).symm
  · have hnonneg := (hb.1 _ hxsource).mp hxregion
    exact ⟨fun h => (hb.2 _ hxsource).mpr ⟨hnonneg, h⟩,
      fun h => ((hb.2 _ hxsource).mp h).2⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalDiskRim
section
/-!
# The entire original disk rim has no triangular faces

The unchanged parameter embeds the whole rim mark as the literal
square boundary. Its empty interior forces the original face bound.
See Hudson1969, pp.8--9 and rigidity019, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The retained original parameter is injective on the complete
rim mark and maps it onto the whole square boundary. See rigidity019. -/
theorem rim_parameter_image :
    InjOn T.parameter (T.marked 3).space ∧ T.parameter '' (T.marked 3).space = Q := by
  rw [T.rim_space]
  have hu (z : V2) (hz : z ∈ Q) : T.parameter (T.graph (j z)) = z :=
    T.parameter_original ⟨z, sphere_subset_closedBall hz⟩
  constructor
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ h
    have hzv : z = v := (hu z hz).symm.trans (h.trans (hu v hv))
    exact congrArg (fun x => T.graph (j x)) hzv
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rw [hu z hz]
      exact hz
    · intro z hz
      exact ⟨T.graph (j z), ⟨j z, ⟨z, hz, rfl⟩, rfl⟩, hu z hz⟩

/-- Every face of the actual original rim has at most two vertices.
No boundary dimension is supplied as a premise. See rigidity019, section1. -/
theorem rim_face_card_le {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 3).faces) : s.card ≤ 2 := by
  have hf : (T.marked 3).AffineOnFaces T.parameter :=
    fun t ht => T.parameter_affine t (T.marked_le 3 ht)
  obtain ⟨hi, himage⟩ := T.rim_parameter_image
  have hint : interior (T.parameter '' (T.marked 3).space) = ∅ := by
    rw [himage, interior_sphere']
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    hf.face_card_le_of_injOn_of_empty_interior hi hint hs

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalDiskParameter
section
/-!
# Whole original disk parameters and retained marked inclusions

The unchanged square parameter is injective on the entire disk mark.
Its complete rim image identifies precisely the rim points and faces.
See Hudson1969, pp.8--9,15--19 and rigidity022, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The literal whole disk parameter is injective and has image the
complete original square. See rigidity022, section1. -/
theorem disk_parameter_image :
    InjOn T.parameter (T.marked 2).space ∧ T.parameter '' (T.marked 2).space = D := by
  rw [T.disk_space]
  exact intrinsic_disk_parameter_image T.graph j T.parameter T.parameter_original

/-- The same actual rim mark is contained in both the disk and the
old-boundary mark as entire carriers. See rigidity022, section1. -/
theorem rim_space_subsets :
    (T.marked 3).space ⊆ (T.marked 2).space ∧
      (T.marked 3).space ⊆ (T.marked 1).space := by
  rw [← T.disk_boundary_inter]
  exact ⟨inter_subset_left, inter_subset_right⟩

/-- A whole disk point maps to the original square rim exactly when
it belongs to the retained rim mark. See rigidity022, section1. -/
theorem parameter_mem_rim_iff {x : T.index → ℝ × V3}
    (hx : x ∈ (T.marked 2).space) : T.parameter x ∈ Q ↔ x ∈ (T.marked 3).space := by
  obtain ⟨hi, _⟩ := T.disk_parameter_image
  obtain ⟨_, hQ⟩ := T.rim_parameter_image
  constructor
  · intro hxQ
    obtain ⟨y, hy, hyx⟩ := hQ.symm.subset hxQ
    exact hi (T.rim_space_subsets.1 hy) hx hyx ▸ hy
  · intro hxQ
    exact hQ.subset (mem_image_of_mem T.parameter hxQ)

/-- The complete original disk carrier lies in the same retained
region carrier, by the literal model inverse. See rigidity022, section1. -/
theorem disk_space_subset_region : (T.marked 2).space ⊆ (T.marked 0).space := by
  intro x hx
  have hxK : x ∈ T.ambient.space := SimplicialComplex.space_subset_of_le (T.marked_le 2) hx
  obtain ⟨hz, hjz⟩ := T.parameter_disk_point hx
  exact (T.inverse_mem_region_iff hxK).mp (hjz ▸ T.disk_in_region hz)

/-- The actual whole rim is a subcomplex of the original disk mark.
The proof uses their common geometric complex and stored fullness.
See rigidity022, section1. -/
theorem rim_le_disk : T.marked 3 ≤ T.marked 2 := by
  intro s hs
  apply T.marked_full 2 s (T.marked_le 3 hs)
  intro x hx
  have hxK := T.ambient.face_subset_vertices (T.marked_le 3 hs) hx
  exact (SimplicialComplex.vertex_mem_subcomplex_space_iff (T.marked_le 2) hxK).mp
    (T.rim_space_subsets.1 ((T.marked 3).subset_space hs hx))

/-- The same whole rim is also a subcomplex of the original boundary
mark. See rigidity022, section1. -/
theorem rim_le_boundary : T.marked 3 ≤ T.marked 1 := by
  intro s hs
  apply T.marked_full 1 s (T.marked_le 3 hs)
  intro x hx
  have hxK := T.ambient.face_subset_vertices (T.marked_le 3 hs) hx
  exact (SimplicialComplex.vertex_mem_subcomplex_space_iff (T.marked_le 1) hxK).mp
    (T.rim_space_subsets.2 ((T.marked 3).subset_space hs hx))

/-- For an actual disk face, old-boundary face membership is exactly
rim face membership. This retains every vertex of the original face.
See rigidity022, section1. -/
theorem disk_face_mem_boundary_iff {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) :
    s ∈ (T.marked 1).faces ↔ s ∈ (T.marked 3).faces := by
  constructor
  · intro hsB
    apply T.marked_full 3 s (T.marked_le 2 hs)
    intro x hx
    have hxK := T.ambient.face_subset_vertices (T.marked_le 2 hs) hx
    apply (SimplicialComplex.vertex_mem_subcomplex_space_iff (T.marked_le 3) hxK).mp
    exact T.disk_boundary_inter ▸
      ⟨(T.marked 2).subset_space hs hx, (T.marked 1).subset_space hsB hx⟩
  · exact fun hsQ => T.rim_le_boundary hsQ

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalDualRegion
section
/-!
# Entire original region duals and their complete marked rim contact

Both region and old-boundary restrictions use the same four retained
marks. Intersecting with the whole disk gives its own actual dual and
the exact union of its centroid link and rim dual.
See Hudson1969, pp.8--9,58--63 and rigidity022, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- The literal part of an ambient dual block in the complete original
region mark. See rigidity022, section3. -/
noncomputable def dualRegion (s : Finset (T.index → ℝ × V3)) :
    Set (T.index → ℝ × V3) :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (T.ambient.barycentricDualBlock s).space ∩ (T.marked 0).space

open Classical in
/-- The complete rim includes both the ambient centroid link in the
region and the entire original boundary contact. See rigidity022. -/
noncomputable def dualRegionRim (s : Finset (T.index → ℝ × V3)) :
    Set (T.index → ℝ × V3) :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (((T.ambient.barycentricDualBlock s).link (s.centroid ℝ id)).space ∩
    (T.marked 0).space) ∪ ((T.ambient.barycentricDualBlock s).space ∩ (T.marked 1).space)

open Classical in
/-- The whole disk contact of the literal region dual is precisely
the dual formed in the same disk mark. See rigidity022, section3. -/
theorem dualRegion_inter_disk (s : Finset (T.index → ℝ × V3)) :
    let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
    T.dualRegion s ∩ (T.marked 2).space = ((T.marked 2).barycentricDualBlock s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  have hND := T.ambient.barycentricDualBlock_space_inter_subcomplex
    (T.marked 2) (T.marked_le 2) s
  change ((T.ambient.barycentricDualBlock s).space ∩ (T.marked 0).space) ∩
    (T.marked 2).space = ((T.marked 2).barycentricDualBlock s).space
  ext x
  constructor
  · exact fun hx => hND.subset ⟨hx.1.1, hx.2⟩
  · intro hx
    obtain ⟨hxN, hxD⟩ := hND.symm.subset hx
    exact ⟨⟨hxN, T.disk_space_subset_region hxD⟩, hxD⟩

open Classical in
/-- The whole original-boundary contact of a disk dual is exactly
the dual in the unchanged complete rim mark. See rigidity022, section3. -/
theorem disk_dual_inter_boundary (s : Finset (T.index → ℝ × V3)) :
    let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
    let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
    ((T.marked 2).barycentricDualBlock s).space ∩ (T.marked 1).space =
      ((T.marked 3).barycentricDualBlock s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  change ((T.marked 2).barycentricDualBlock s).space ∩ (T.marked 1).space = _
  rw [← T.ambient.barycentricDualBlock_space_inter_subcomplex
    (T.marked 2) (T.marked_le 2) s, inter_assoc, T.disk_boundary_inter]
  exact T.ambient.barycentricDualBlock_space_inter_subcomplex
    (T.marked 3) (T.marked_le 3) s

open Classical in
/-- Every point of the complete region-dual rim on the disk belongs
to its literal centroid link or to the whole rim dual, and conversely.
No disk-boundary conclusion is assumed. See rigidity022, section3. -/
theorem dualRegionRim_inter_disk {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) :
    let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
    let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
    T.dualRegionRim s ∩ (T.marked 2).space =
      (((T.marked 2).barycentricDualBlock s).link (s.centroid ℝ id)).space ∪
        ((T.marked 3).barycentricDualBlock s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  let N := T.ambient.barycentricDualBlock s
  let L := (T.marked 2).barycentricDualBlock s
  let cs := s.centroid ℝ id
  have hND : N.space ∩ (T.marked 2).space = L.space :=
    T.ambient.barycentricDualBlock_space_inter_subcomplex (T.marked 2) (T.marked_le 2) s
  have hLN : L ≤ N :=
    T.ambient.barycentricDualBlock_mono_of_subcomplex (T.marked 2) (T.marked_le 2) s
  have hlink : (L.link cs).space = L.space ∩ (N.link cs).space :=
    SimplicialComplex.link_space_eq_inter_of_closedStar_eq N L hLN cs
      ((T.marked 2).barycentricDualBlock_closedStar_faceCentroid hs)
  have hNL : (N.link cs).space ⊆ N.space :=
    SimplicialComplex.space_subset_of_le (show N.link cs ≤ N from fun _ ht => ht.1)
  have hrim : T.dualRegionRim s ∩ (T.marked 2).space =
      (L.link cs).space ∪ (L.space ∩ (T.marked 1).space) := by
    change (((N.link cs).space ∩ (T.marked 0).space) ∪
        (N.space ∩ (T.marked 1).space)) ∩ (T.marked 2).space = _
    ext x
    constructor
    · intro hx
      rcases hx.1 with hxL | hxB
      · exact Or.inl (hlink.symm.subset ⟨hND.subset ⟨hNL hxL.1, hx.2⟩, hxL.1⟩)
      · exact Or.inr ⟨hND.subset ⟨hxB.1, hx.2⟩, hxB.2⟩
    · rintro (hxL | hxB)
      · obtain ⟨hxD, hxN⟩ := hlink.subset hxL
        have h := hND.symm.subset hxD
        exact ⟨Or.inl ⟨hxN, T.disk_space_subset_region h.2⟩, h.2⟩
      · have h := hND.symm.subset hxB.1
        exact ⟨Or.inr ⟨h.1, hxB.2⟩, h.2⟩
  exact hrim.trans (congrArg (fun B => (L.link cs).space ∪ B) (T.disk_dual_inter_boundary s))

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalBoundaryMembership
section
/-!
# Literal original frontier membership in the common model

Compactness of the original neighborhood puts the entire frontier
inside it. The retained model then identifies the whole old-frontier
mark with actual inverse membership. See rigidity021, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The entire original frontier lies in the same compact model
neighborhood. The original Hausdorff instance is retained.
See rigidity021, section2. -/
theorem frontier_subset_neighborhood : frontier R ⊆ T.neighborhood :=
  frontier_subset_closure.trans (closure_minimal
    (T.region_interior.trans interior_subset) T.compact_neighborhood.isClosed)

/-- The full old-frontier mark is exactly original inverse frontier
membership on the complete modeled carrier. See rigidity021, section2. -/
theorem inverse_mem_boundary_iff {x : T.index → ℝ × V3}
    (hx : x ∈ T.ambient.space) :
    (T.inverse x : X) ∈ frontier R ↔ x ∈ (T.marked 1).space := by
  rw [T.boundary_space]
  exact original_model_mem_image_iff T.model T.graph T.inverse T.model_eq T.inverse_eq
    T.frontier_subset_neighborhood ⟨x, hx⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalRegionClosed
section
/-!
# Compactness of the same original region and full boundary retention

The retained inverse maps the entire finite region mark onto exactly
the original R. No compactness premise is added to the model record.
See rigidity025, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The complete finite region carrier maps onto exactly the original
region under the retained inverse. See rigidity025, section1. -/
theorem inverse_region_image :
    (fun x => (T.inverse x : X)) '' (T.marked 0).space = R := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (T.inverse_mem_region_iff
      (SimplicialComplex.space_subset_of_le (T.marked_le 0) hx)).mpr hx
  · intro y hy
    have hyC : y ∈ T.neighborhood := interior_subset (T.region_interior hy)
    have hFy : T.graph y ∈ (T.marked 0).space :=
      T.region_space.symm.subset ⟨y, hy, rfl⟩
    refine ⟨T.graph y, hFy, ?_⟩
    change (T.inverse (T.graph y) : X) = y
    rw [← T.model_eq ⟨y, hyC⟩, T.inverse_eq (T.model ⟨y, hyC⟩),
      T.model.symm_apply_apply]

include T in
/-- The actual original region is compact as the image of its whole
finite carrier under the continuous model inverse. See rigidity025. -/
theorem isCompact_region : IsCompact R := by
  rw [← T.inverse_region_image]
  exact ((T.marked 0).isCompact_space_of_finite (T.marked_finite 0)).image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn
      (T.inverse_continuous.mono (SimplicialComplex.space_subset_of_le (T.marked_le 0))))

variable [T2Space X]

include T in
/-- Hausdorffness of the original topology makes the same compact
region closed. See rigidity025, section1. -/
theorem isClosed_region : IsClosed R := T.isCompact_region.isClosed

/-- Every point of the complete old-frontier mark remains in the
same entire original region carrier. See rigidity025, section1. -/
theorem boundary_space_subset_region : (T.marked 1).space ⊆ (T.marked 0).space := by
  rw [T.boundary_space, T.region_space]
  exact image_mono T.isClosed_region.frontier_subset

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalLowerIncidence
section
/-!
# Complete original lower-dual incidences

The same full marks determine singleton triangle bases, the complete
old-frontier edge contact and exact intersections of actual duals.
See Hudson1969, pp.8--9,58--63 and rigidity025, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The whole base of an actual disk triangle is its unchanged
centroid. Maximality comes from the original parameter bound.
See rigidity025, section1. -/
theorem triangle_base_eq_singleton {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    T.dualRegion s ∩ (T.marked 2).space = {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  rw [T.dualRegion_inter_disk]
  apply (T.marked 2).barycentricDualBlock_space_eq_singleton_of_maximal hs
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hcard]
    exact T.disk_face_card_le ht)).symm

/-- An original disk triangle cannot be an old-boundary face,
because the entire rim mark has at most two vertices per face.
See rigidity025, section1. -/
theorem disk_triangle_not_boundary {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    s ∉ (T.marked 1).faces := by
  intro hsB
  have hbound := T.rim_face_card_le ((T.disk_face_mem_boundary_iff hs).mp hsB)
  omega

/-- The full old-frontier contact of a boundary-edge base is exactly
the original edge centroid. See rigidity025, section1. -/
theorem boundary_edge_base_contact {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 2)
    (hsB : s ∈ (T.marked 1).faces) :
    (T.dualRegion s ∩ (T.marked 2).space) ∩ (T.marked 1).space =
      {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  rw [T.dualRegion_inter_disk, T.disk_dual_inter_boundary]
  apply (T.marked 3).barycentricDualBlock_space_eq_singleton_of_maximal
    ((T.disk_face_mem_boundary_iff hs).mp hsB)
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hcard]
    exact T.rim_face_card_le ht)).symm

open Classical in
/-- Every strict original coface dual lies on the complete rim
of the original smaller-face dual. See rigidity025, section1. -/
theorem dualRegion_subset_rim_of_ssubset {s t : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hst : s ⊂ t) :
    T.dualRegion t ⊆ T.dualRegionRim s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.ambient.barycentricDualBlock s
  let M := T.ambient.barycentricDualBlock t
  have hMN : M ≤ N := T.ambient.barycentricDualBlock_antitone hst.subset
  have hML : M ≤ N.link (s.centroid ℝ id) := by
    intro a ha
    have haN := hMN ha
    have hastar : a ∈ (N.closedStar (s.centroid ℝ id)).faces :=
      (T.ambient.barycentricDualBlock_closedStar_faceCentroid (T.marked_le 2 hs)).symm ▸ haN
    refine ⟨haN, ?_, hastar.2⟩
    intro hcs
    obtain ⟨u, hu, htu, he⟩ := ha.2 _ hcs
    have heq : (⟨u, hu⟩ : T.ambient.faces) = ⟨s, T.marked_le 2 hs⟩ :=
      T.ambient.faceCentroid_injective he
    have hus : u = s := congrArg Subtype.val heq
    exact hst.not_subset (hus ▸ htu)
  intro x hx
  exact Or.inl ⟨SimplicialComplex.space_subset_of_le hML hx.1, hx.2⟩

open Classical in
/-- Entire region duals intersect in the literal union-label dual.
This includes all points of both region cuts. See rigidity025. -/
theorem dualRegion_inter (s t : Finset (T.index → ℝ × V3)) :
    T.dualRegion s ∩ T.dualRegion t = T.dualRegion (s ∪ t) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have h := T.ambient.barycentricDualBlock_space_inter s t
  ext x
  constructor
  · exact fun hx => ⟨h.subset ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  · intro hx
    have hxt := h.symm.subset hx.1
    exact ⟨⟨hxt.1, hx.2⟩, hxt.2, hx.2⟩

/-- Fullness excludes the whole ambient dual of incompatible
original disk vertices. See rigidity025, section1. -/
theorem dualRegion_eq_empty_of_not_disk_face {s : Finset (T.index → ℝ × V3)}
    (hne : s.Nonempty) (hverts : (s : Set (T.index → ℝ × V3)) ⊆ (T.marked 2).vertices)
    (hs : s ∉ (T.marked 2).faces) : T.dualRegion s = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have hsA : s ∉ T.ambient.faces := fun h => hs (T.marked_full 2 s h (fun _ hv => hverts hv))
  have he := T.ambient.barycentricDualBlock_space_eq_empty_of_not_face hne hsA
  change (T.ambient.barycentricDualBlock s).space ∩ (T.marked 0).space = ∅
  rw [he, empty_inter]

open Classical in
/-- The entire old-boundary contact of a region dual is precisely
the dual formed in the same old-boundary mark. See rigidity025. -/
theorem dualRegion_inter_boundary [T2Space X] (s : Finset (T.index → ℝ × V3)) :
    let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
    T.dualRegion s ∩ (T.marked 1).space = ((T.marked 1).barycentricDualBlock s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  change ((T.ambient.barycentricDualBlock s).space ∩ (T.marked 0).space) ∩
    (T.marked 1).space = _
  rw [inter_assoc, inter_eq_right.mpr T.boundary_space_subset_region]
  exact T.ambient.barycentricDualBlock_space_inter_subcomplex
    (T.marked 1) (T.marked_le 1) s

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleNormalIntervals
section
/-!
# Actual whole normal intervals of the original disk triangles

The selected original chart-star embedding supplies the two ambient
tetrahedra and the complete dual interval in the same graph complex.
See rigidity017--018 and Hudson1969, pp.58--63.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- Each actual disk triangle has its complete ambient dual interval
with the two actual tetrahedron centroids as boundary. The graph ambient
dimension is unrestricted. See rigidity018, section4. -/
theorem exists_triangle_normal_interval {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ t ∈ T.ambient.faces, ∃ u ∈ T.ambient.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 4 ∧ u.card = 4 ∧ t ≠ u ∧
      (∀ v ∈ T.ambient.faces, s ⊆ v → v.card = 4 → v = t ∨ v = u) ∧
      IsFinitePLBallPair ℝ (T.ambient.barycentricDualBlock s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (T.ambient.barycentricDualBlock s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((T.ambient.barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).face_subset_vertices hs hps⟩
  have hc : s.card = Module.finrank ℝ C3 := by
    simpa [Module.finrank_prod] using hscard
  have h := T.ambient.exists_dual_interval_of_embedded_star
    (T.marked_le 2 hs) hc hps (fun x => T.chart (T.chart_index pD) (T.inverse x))
    (T.star_affine pD) (T.star_injective pD) (T.star_interior pD)
  simpa [Module.finrank_prod] using h

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.OriginalEdgeChartWitnesses
section
/-!
# Actual opposite chart-sign witnesses on original edge-dual rims

One fixed original chart constructs both tetrahedral cofaces of the
chosen triangle and gives their strict opposite centroid signs. The
same centroids lie on the full original edge-dual link.
See Hudson1969, pp.12--19,58--63 and rigidity023, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- A triangle through an actual disk edge has two original
tetrahedral rim centroids with strict opposite values of every
nonconstant chart scalar zero on that triangle. The dimension
belongs to the actual C3 target. See rigidity023, section3. -/
theorem exists_edge_chart_sign_witnesses
    (p : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hps : (p : T.index → ℝ × V3) ∈ s) (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (ht : t ∈ T.ambient.faces) (htcard : t.card = 3)
    (hst : s ⊆ t) (A : C3 →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hzero : ∀ x ∈ t, A (T.chart (T.chart_index p) (T.inverse x)) = 0) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ ((T.ambient.barycentricDualBlock s).link
        (s.centroid ℝ id)).space ∧
      v.centroid ℝ id ∈ ((T.ambient.barycentricDualBlock s).link
        (s.centroid ℝ id)).space ∧
      A (T.chart (T.chart_index p) (T.inverse (u.centroid ℝ id))) < 0 ∧
      0 < A (T.chart (T.chart_index p) (T.inverse (v.centroid ℝ id))) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let f : (T.index → ℝ × V3) → C3 := fun x => T.chart (T.chart_index p) (T.inverse x)
  have h3 : Module.finrank ℝ C3 = 3 := by simp [Module.finrank_prod]
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huv, _⟩ :=
    T.ambient.exists_paired_facet_of_embedded_star T.finite ht
      (htcard.trans h3.symm) (hst hps) f
      (T.star_affine p) (T.star_injective p) (T.star_interior p)
  have huc' : u.card = 4 := by simpa only [h3] using huc
  have hvc' : v.card = 4 := by simpa only [h3] using hvc
  have hstar {w : Finset (T.index → ℝ × V3)}
      (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w ∈ (T.ambient.closedStar p).faces :=
    ⟨hw, by simpa only [Finset.insert_eq_of_mem (htw (hst hps))] using hw⟩
  have hsign := (T.star_affine p).opposite_centroid_signs
    (T.star_injective p) (hstar ht Subset.rfl) (hstar hu htu) (hstar hv htv)
    (htcard.trans h3.symm) huc hvc htu htv huv A hA hzero
  have hmark {w : Finset (T.index → ℝ × V3)}
      (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) (hwc : w.card = 4) :
      w.centroid ℝ id ∈ ((T.ambient.barycentricDualBlock s).link
        (s.centroid ℝ id)).space := by
    apply T.ambient.cofaceCentroid_mem_dualBlock_link (T.marked_le 2 hs) hw (hst.trans htw)
    intro he
    rw [he, hwc] at hscard
    omega
  rcases hsign with h | h
  · exact ⟨u, hu, v, hv, htu, htv, huc', hvc', hmark hu htu huc',
      hmark hv htv hvc', h.1, h.2⟩
  · exact ⟨v, hv, u, hu, htv, htu, hvc', huc', hmark hv htv hvc',
      hmark hu htu huc', h.2, h.1⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.DualPointCoface
section
/-!
# Every whole dual point lies in an original coface

The maximal original face of the defining centroid chain contains
the entire barycentric simplex. See Hudson1969, pp.8--9, checked
M76 derivation351b and rigidity019, section5.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the complete geometric dual block lies in the hull
of an actual original coface. No dimension or region-interior
assumption is used. See rigidity019, section5. -/
theorem exists_coface_of_mem_dualBlock
    (K : SimplicialComplex ℝ E) [Fintype K.faces] {s : Finset E} {x : E}
    (hx : x ∈ (K.barycentricDualBlock s).space) :
    ∃ t ∈ K.faces, s ⊆ t ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha, hchain, hfa⟩ := (K.barycentricSubdivision_faces f).mp hf.1
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  have hcent : m.val.centroid ℝ id ∈ f :=
    hfa.symm ▸ Finset.mem_image.mpr ⟨m, hm, rfl⟩
  obtain ⟨u, hu, hsu, hum⟩ := hf.2 _ hcent
  have humEq : (⟨u, hu⟩ : K.faces) = m := K.faceCentroid_injective hum
  have hum' : u = m.val := congrArg Subtype.val humEq
  refine ⟨m.val, m.property, hum' ▸ hsu, ?_⟩
  apply convexHull_min _ (convex_convexHull ℝ _) hxf
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
  exact convexHull_mono (him i hi)
    (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalDualRegionFacts
section
/-!
# Original chart heights on entire region duals

Every dual point lies in an actual original coface, so the complete
dual stays in every selected vertex star. The literal original inverse
supplies height continuity there. See rigidity024, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- A whole original region dual lies in each of its selected vertex
stars. No graph-ambient dimension is used. See rigidity024, section1. -/
theorem dualRegion_subset_star (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s) :
    T.dualRegion s ⊆ (T.ambient.closedStar p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  intro x hx
  obtain ⟨t, ht, hst, hxt⟩ := T.ambient.exists_coface_of_mem_dualBlock hx.1
  exact (T.ambient.closedStar p).convexHull_subset_space
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩ hxt

open Classical in
/-- The unchanged labelled normal coordinate is continuous on the
complete selected original star. See rigidity024, section1. -/
theorem continuousOn_height_star (p : (T.marked 2).vertices) :
    ContinuousOn (T.height p) (T.ambient.closedStar p).space := by
  have hstar : T.ambient.closedStar p ≤ T.ambient := fun _ ht => ht.1
  have hgc : ContinuousOn (fun x => (T.inverse x : X))
      (T.ambient.closedStar p).space :=
    continuous_subtype_val.comp_continuousOn
      (T.inverse_continuous.mono (SimplicialComplex.space_subset_of_le hstar))
  exact continuousOn_const.mul
    (((T.chart (T.chart_index p)).continuousOn.comp hgc (T.star_source p)).snd)

/-- Restriction of the same continuous height to the entire literal
region dual. See rigidity024, section1. -/
theorem continuousOn_height_dualRegion (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s) :
    ContinuousOn (T.height p) (T.dualRegion s) :=
  (T.continuousOn_height_star p).mono (T.dualRegion_subset_star p hps)

/-- Every original region-dual point has precisely the same complete
disk-zero test for its selected height. See rigidity024, section1. -/
theorem height_eq_zero_iff_on_dualRegion (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s)
    {x : T.index → ℝ × V3} (hx : x ∈ T.dualRegion s) :
    T.height p x = 0 ↔ x ∈ (T.marked 2).space :=
  T.height_eq_zero_iff p (T.dualRegion_subset_star p hps hx) hx.2

/-- Original face inclusion reverses the entire region dual, with
the same full region mark retained. See rigidity024, section5. -/
theorem dualRegion_antitone {s t : Finset (T.index → ℝ × V3)} (hst : s ⊆ t) :
    T.dualRegion t ⊆ T.dualRegion s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  intro x hx
  exact ⟨SimplicialComplex.space_subset_of_le
    (T.ambient.barycentricDualBlock_antitone hst) hx.1, hx.2⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Topology.Mathlib.SubcomplexCarrierNeighborhood
section
/-!
# Whole faces retained by a relative carrier neighborhood

Intrinsic-interior density and the geometric intersection law put a
whole face in a subcomplex whenever its carrier contains a relative
neighborhood of one point of that face. See Hudson1969, pp.8--9 and
rigidity019, section2.
-/

set_option autoImplicit false

open Set
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A subcomplex containing a relative ambient-carrier neighborhood
at a point of a face contains that entire face. No graph ambient
interior is required. See rigidity019, section2. -/
theorem face_mem_subcomplex_of_carrier_nhds
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K)
    {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hA : A.space ∈ 𝓝[K.space] x) :
    s ∈ A.faces := by
  obtain ⟨U, hU, hxU, hUA⟩ := mem_nhdsWithin.mp hA
  obtain ⟨y, hyi, hyU⟩ :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior_inter_open_nonempty
      hU ⟨x, hx, hxU⟩
  have hyA : y ∈ A.space :=
    hUA ⟨hyU, K.convexHull_subset_space hs (intrinsicInterior_subset hyi)⟩
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hyA
  exact A.down_closed ht (K.subset_of_mem_intrinsicInterior_face hs (hAK ht) hyi hyt)
    (K.nonempty_of_mem_faces hs)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.OriginalRegionCofaces
section
/-!
# Whole original triangle cofaces lie in the region

The full rim mark supplies an original interior vertex on every disk
triangle. Continuity of the literal model inverse gives a relative
carrier neighborhood there, forcing all ambient cofaces into the
original region mark. See rigidity019, section2.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped Topology

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Each disk triangle has a vertex whose literal inverse lies in
the interior of the original region. See rigidity019, section2. -/
theorem exists_triangle_vertex_interior
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) : ∃ p ∈ s, (T.inverse p : X) ∈ interior R := by
  have hsK := T.marked_le 2 hs
  have hsnot : s ∉ (T.marked 3).faces := by
    intro h
    have hbound := T.rim_face_card_le h
    omega
  obtain ⟨p, hps, hpQ⟩ := SimplicialComplex.exists_vertex_off_full_subcomplex
    (T.marked_le 3) (T.marked_full 3) hsK hsnot
  have hpD : p ∈ (T.marked 2).space := (T.marked 2).subset_space hs hps
  have hpK : p ∈ T.ambient.space := T.ambient.subset_space hsK hps
  have hpB : p ∉ (T.marked 1).space := by
    intro h
    exact hpQ (T.disk_boundary_inter ▸ ⟨hpD, h⟩)
  obtain ⟨hpParam, hjp⟩ := T.parameter_disk_point hpD
  have hpR : (T.inverse p : X) ∈ R := hjp ▸ T.disk_in_region hpParam
  refine ⟨p, hps, (mem_interior_iff_notMem_frontier hpR).mpr ?_⟩
  intro hpfront
  apply hpB
  rw [T.boundary_space]
  refine ⟨T.inverse p, hpfront, ?_⟩
  rw [T.inverse_eq ⟨p, hpK⟩, ← T.model_eq (T.model.symm ⟨p, hpK⟩),
    T.model.apply_symm_apply]

/-- An actual original interior point of a modeled face forces the
whole face into the region mark. See rigidity019, section2. -/
theorem face_mem_region_of_inverse_interior
    {t : Finset (T.index → ℝ × V3)} (ht : t ∈ T.ambient.faces)
    {x : T.index → ℝ × V3} (hx : x ∈ convexHull ℝ (t : Set _))
    (hxI : (T.inverse x : X) ∈ interior R) : t ∈ (T.marked 0).faces := by
  have hxK : x ∈ T.ambient.space := T.ambient.convexHull_subset_space ht hx
  have hg : ContinuousOn (fun y => (T.inverse y : X)) T.ambient.space :=
    continuous_subtype_val.comp_continuousOn T.inverse_continuous
  have hpre : (fun y => (T.inverse y : X)) ⁻¹' interior R ∈ 𝓝[T.ambient.space] x :=
    (hg x hxK).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hxI)
  apply SimplicialComplex.face_mem_subcomplex_of_carrier_nhds (T.marked_le 0) ht hx
  filter_upwards [hpre, self_mem_nhdsWithin] with y hy hyK
  exact (T.inverse_mem_region_iff hyK).mp (interior_subset hy)

/-- Every ambient coface of an actual disk triangle belongs to the
original region, including both tetrahedral cofaces. See rigidity019. -/
theorem triangle_coface_mem_region
    {s t : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) (ht : t ∈ T.ambient.faces) (hst : s ⊆ t) :
    t ∈ (T.marked 0).faces := by
  obtain ⟨p, hps, hpI⟩ := T.exists_triangle_vertex_interior hs hscard
  exact T.face_mem_region_of_inverse_interior ht
    (subset_convexHull ℝ _ (hst hps)) hpI

open Classical in
/-- The complete ambient dual block of a disk triangle is unchanged
on passing to the original region complex. See rigidity019, section2. -/
theorem triangle_dualBlock_eq_region
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    let : Fintype (T.marked 0).faces := (T.marked_finite 0).fintype
    (T.marked 0).barycentricDualBlock s = T.ambient.barycentricDualBlock s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 0).faces := (T.marked_finite 0).fintype
  exact T.ambient.barycentricDualBlock_eq_of_cofaces_in_subcomplex
    (T.marked 0) (T.marked_le 0) s
    (fun t ht hst => T.triangle_coface_mem_region hs hscard ht hst)

open Classical in
/-- Every point of the whole triangle normal interval lies in the
original region mark. See rigidity019, section2. -/
theorem triangle_dualBlock_subset_region
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.barycentricDualBlock s).space ⊆ (T.marked 0).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 0).faces := (T.marked_finite 0).fintype
  change (T.ambient.barycentricDualBlock s).space ⊆ (T.marked 0).space
  rw [← T.triangle_dualBlock_eq_region hs hscard]
  exact (SimplicialComplex.space_subset_of_le ((T.marked 0).barycentricDualBlock_le s)).trans
    (T.marked 0).barycentricSubdivision_isSubdivision.space_eq.subset

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalEdgeNormalWitnesses
section
/-!
# Strict weighted normal witnesses on original region edge rims

The same weighted original chart scalar orders the actual tetrahedral
cofaces of a disk triangle. Both whole cofaces lie in the original
region, so their centroids are on its edge rim. See rigidity024, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The actual weighted normal has opposite strict values at two
original tetrahedron centroids on the complete region edge rim.
No weight sign or rim witness is supplied. See rigidity024, section2. -/
theorem exists_edge_normal_witnesses
    (p : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hps : (p : T.index → ℝ × V3) ∈ s) (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (ht : t ∈ (T.marked 2).faces) (htcard : t.card = 3)
    (hst : s ⊆ t) :
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ T.dualRegionRim s ∧
      v.centroid ℝ id ∈ T.dualRegionRim s ∧
      T.height p (u.centroid ℝ id) < 0 ∧ 0 < T.height p (v.centroid ℝ id) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let ell : C3 →ₗ[ℝ] ℝ :=
    T.weight (T.chart_index p) • LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    apply T.weight_nonzero (T.chart_index p)
    change T.weight (T.chart_index p) * 1 = 0 at h
    simpa only [mul_one] using h
  have htstar : t ∈ (T.ambient.closedStar p).faces := by
    refine ⟨T.marked_le 2 ht, ?_⟩
    simpa only [Finset.insert_eq_of_mem (hst hps)] using (T.marked_le 2 ht)
  have hzero : ∀ x ∈ t, ell (T.chart (T.chart_index p) (T.inverse x)) = 0 := by
    intro x hx
    change T.height p x = 0
    have hxD := (T.marked 2).subset_space ht hx
    exact (T.height_eq_zero_iff p ((T.ambient.closedStar p).subset_space htstar hx)
      (T.disk_space_subset_region hxD)).mpr hxD
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huQ, hvQ, hun, hvp⟩ :=
    T.exists_edge_chart_sign_witnesses p hps hs hscard (T.marked_le 2 ht) htcard hst
      ell.toAffineMap hell hzero
  have hregion {w : Finset (T.index → ℝ × V3)}
      (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w.centroid ℝ id ∈ (T.marked 0).space :=
    (T.marked 0).convexHull_subset_space
      (T.triangle_coface_mem_region ht htcard hw htw)
      (w.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hw))
  exact ⟨u, hu, v, hv, htu, htv, huc, hvc,
    Or.inl ⟨huQ, hregion hu htu⟩, Or.inl ⟨hvQ, hregion hv htv⟩, hun, hvp⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.OriginalDiskEdgeCofaces
section
/-!
# Actual original disk edge cofaces from the unchanged square parameter

The complete parameter image is the square, and its whole rim is the
retained rim mark. Geometric planar facet incidence therefore supplies
one boundary coface or two interior cofaces, with original labels.
See Hudson1969, pp.8--9,58--63 and rigidity022, section2.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- A whole original rim edge has exactly one original disk triangle
coface. Two would put its planar relative interior inside the square.
See rigidity022, section2. -/
theorem exists_rim_edge_triangle_coface
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (hsQ : s ∈ (T.marked 3).faces) :
    ∃ t ∈ (T.marked 2).faces, s ⊆ t ∧ t.card = 3 ∧
      ∀ v ∈ (T.marked 2).faces, s ⊆ v → v.card = 3 → v = t := by
  classical
  let K := T.marked 2
  have hf : K.AffineOnFaces T.parameter :=
    fun t ht => T.parameter_affine t (T.marked_le 2 ht)
  obtain ⟨hi, himage⟩ := T.disk_parameter_image
  let L := hf.embeddedImage hi
  let q := s.image T.parameter
  have hLs : L.space = D := (hf.embeddedImage_space hi).trans himage
  have hq : q ∈ L.faces :=
    (hf.image_mem_embeddedImage_iff hi (K.subset_space hs)).mpr hs
  have hqc : q.card = Module.finrank ℝ V2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hscard] using
      (Finset.card_image_iff.mpr (hi.mono (K.subset_space hs)))
  have hqfront : convexHull ℝ (q : Set V2) ⊆ frontier L.space := by
    intro y hy
    have hyim : y ∈ T.parameter '' convexHull ℝ (s : Set (T.index → ℝ × V3)) := by
      rw [hf.image_convexHull hs]
      simpa only [q, Finset.coe_image] using hy
    obtain ⟨x, hx, rfl⟩ := hyim
    rw [hLs, frontier_closedBall']
    exact (T.rim_parameter_image).2.subset
      (mem_image_of_mem T.parameter ((T.marked 3).convexHull_subset_space hsQ hx))
  obtain ⟨t, ht, hst, htc⟩ := T.exists_disk_triangle_coface hs
  refine ⟨t, ht, hst, htc, ?_⟩
  intro v hv hsv hvc
  by_contra hvne
  have htL : t.image T.parameter ∈ L.faces :=
    (hf.image_mem_embeddedImage_iff hi (K.subset_space ht)).mpr ht
  have hvL : v.image T.parameter ∈ L.faces :=
    (hf.image_mem_embeddedImage_iff hi (K.subset_space hv)).mpr hv
  have htcL : (t.image T.parameter).card = Module.finrank ℝ V2 + 1 := by
    simpa [htc] using Finset.card_image_iff.mpr (hi.mono (K.subset_space ht))
  have hvcL : (v.image T.parameter).card = Module.finrank ℝ V2 + 1 := by
    simpa [hvc] using Finset.card_image_iff.mpr (hi.mono (K.subset_space hv))
  have hneL : t.image T.parameter ≠ v.image T.parameter := by
    intro he
    have him : T.parameter '' (t : Set (T.index → ℝ × V3)) =
        T.parameter '' (v : Set (T.index → ℝ × V3)) := by
      simpa only [Finset.coe_image] using
        congrArg (fun a : Finset V2 => (a : Set V2)) he
    have htv : t = v := Finset.coe_injective
      ((hi.image_eq_image_iff (K.subset_space ht) (K.subset_space hv)).mp him)
    exact hvne htv.symm
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (q : Set V2))
    (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hq)).convexHull
  have hyint := L.mem_interior_space_of_paired_facet hqc htL hvL htcL hvcL
    (Finset.image_subset_image hst) (Finset.image_subset_image hsv) hneL hy
  exact (hqfront (intrinsicInterior_subset hy)).2 hyint

/-- An actual disk edge outside the full rim mark has exactly two
distinct original triangle cofaces, with the exhaustive alternative.
Only the actual planar parameter target carries the dimension bound.
See rigidity022, section2. -/
theorem exists_interior_edge_triangle_cofaces
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (hsQ : s ∉ (T.marked 3).faces) :
    ∃ t ∈ (T.marked 2).faces, ∃ v ∈ (T.marked 2).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      ∀ u ∈ (T.marked 2).faces, s ⊆ u → u.card = 3 → u = t ∨ u = v := by
  classical
  let K := T.marked 2
  have hf : K.AffineOnFaces T.parameter :=
    fun t ht => T.parameter_affine t (T.marked_le 2 ht)
  obtain ⟨hi, himage⟩ := T.disk_parameter_image
  let L := hf.embeddedImage hi
  have hL : L.faces.Finite := hf.embeddedImage_finite hi (T.marked_finite 2)
  have hLs : L.space = D := (hf.embeddedImage_space hi).trans himage
  have hsL : s.image T.parameter ∈ L.faces :=
    (hf.image_mem_embeddedImage_iff hi (K.subset_space hs)).mpr hs
  have hscL : (s.image T.parameter).card = Module.finrank ℝ V2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hscard] using
      (Finset.card_image_iff.mpr (hi.mono (K.subset_space hs)))
  obtain ⟨p, hps, hpQ⟩ := SimplicialComplex.exists_vertex_off_full_subcomplex
    (T.marked_le 3) (T.marked_full 3) (T.marked_le 2 hs) hsQ
  have hpK : p ∈ K.space := K.subset_space hs hps
  have hpD : T.parameter p ∈ D := himage.subset (mem_image_of_mem T.parameter hpK)
  have hpint : T.parameter p ∈ interior D := by
    apply (mem_interior_iff_notMem_frontier hpD).mpr
    rw [frontier_closedBall']
    exact fun h => hpQ ((T.parameter_mem_rim_iff hpK).mp h)
  have hcount := L.faceLink_ncard_eq_two_of_hull_meets_interior hL hsL hscL
    ⟨T.parameter p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩),
      hLs.symm ▸ hpint⟩
  rw [hf.ncard_embeddedImage_faceLink hi hs, K.ncard_faceLink_vertices_eq_cofaces,
    hscard] at hcount
  obtain ⟨t, v, htv, heq⟩ := ncard_eq_two.mp hcount
  have ht : t ∈ {u : Finset (T.index → ℝ × V3) |
      u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} := heq.symm.subset (Or.inl rfl)
  have hv : v ∈ {u : Finset (T.index → ℝ × V3) |
      u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} := heq.symm.subset (Or.inr rfl)
  exact ⟨t, ht.1, v, hv.1, ht.2.2, hv.2.2, ht.2.1, hv.2.1, htv,
    fun u hu hsu huc => heq.subset ⟨hu, huc, hsu⟩⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Arcs.OriginalEdgeZeroArcs
section
/-!
# Whole original disk edge zero arcs with both literal endpoints

The actual disk cofaces determine the complete dual interval. Its
whole region-rim contact is exactly the two original centroid endpoints,
including the old-frontier endpoint in the boundary case.
See Hudson1969, pp.8--9,58--63 and rigidity022, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
private theorem rim_edge_dualBlock_space
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 3).faces)
    (hscard : s.card = 2) :
    let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
    ((T.marked 3).barycentricDualBlock s).space = {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  change ((T.marked 3).barycentricDualBlock s).space = {s.centroid ℝ id}
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hverts : (a : Set (T.index → ℝ × V3)) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨t, ht, hst, hty⟩ := ha.2 y hy
      have hts : t = s := (Finset.eq_of_subset_of_card_le hst (by
        have hbound := T.rim_face_card_le ht
        omega)).symm
      exact hty.symm.trans (congrArg (fun v => v.centroid ℝ id) hts)
    simpa only [convexHull_singleton] using convexHull_mono hverts hxa
  · rintro x rfl
    exact ((T.marked 3).barycentricDualBlock s).vertices_subset_space
      ((T.marked 3).faceCentroid_mem_barycentricDualBlock_vertices hs)

/-- Every actual disk edge has a complete finite PL zero interval,
and its two distinct original centroid endpoints are exactly the whole
region-dual rim contact. No region-disk certificate is supplied.
See rigidity022, section4. -/
theorem exists_edge_zero_arc
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) :
    ∃ a z : (T.index → ℝ × V3), a ≠ z ∧
      IsFinitePLBallPair ℝ (T.dualRegion s ∩ (T.marked 2).space) {a, z} ∧
      T.dualRegionRim s ∩ (T.marked 2).space = {a, z} := by
  classical
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  let L := (T.marked 2).barycentricDualBlock s
  let B := (T.marked 3).barycentricDualBlock s
  let cs := s.centroid ℝ id
  have hzero : T.dualRegion s ∩ (T.marked 2).space = L.space :=
    T.dualRegion_inter_disk s
  have hrim : T.dualRegionRim s ∩ (T.marked 2).space =
      (L.link cs).space ∪ B.space := T.dualRegionRim_inter_disk hs
  have hbound : ∀ v ∈ (T.marked 2).faces, v.card ≤ 2 + 1 :=
    fun _ hv => T.disk_face_card_le hv
  by_cases hsQ : s ∈ (T.marked 3).faces
  · obtain ⟨t, ht, hst, htc, hunique⟩ := T.exists_rim_edge_triangle_coface hs hscard hsQ
    have hpair := (T.marked 2).barycentricDualBlock_of_single_coface
      hbound hs ht hscard htc hst hunique
    have hB : B.space = {cs} := rim_edge_dualBlock_space T hsQ hscard
    have hne : cs ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : (T.marked 2).faces) = ⟨t, ht⟩ :=
        (T.marked 2).faceCentroid_injective he
      have hst' : s = t := congrArg Subtype.val heq
      rw [hst', htc] at hscard
      omega
    refine ⟨cs, t.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.2.1
    · rw [hrim, hpair.2.2, hB]
      ext x
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
  · obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hcofaces⟩ :=
      T.exists_interior_edge_triangle_cofaces hs hscard hsQ
    have hpair := (T.marked 2).isFinitePLBallPair_barycentricDualBlock_of_paired_facet
      hbound hs ht hv hscard htc hvc hst hsv htv hcofaces
    have hlink := (T.marked 2).barycentricDualBlock_link_space_of_paired_facet
      hbound hs ht hv hscard htc hvc hst hsv hcofaces
    have hB : B.space = ∅ :=
      (T.marked 3).barycentricDualBlock_space_eq_empty_of_not_face
        ((T.marked 2).nonempty_of_mem_faces hs) hsQ
    have hne : t.centroid ℝ id ≠ v.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 2).faces) = ⟨v, hv⟩ :=
        (T.marked 2).faceCentroid_injective he
      exact htv (congrArg Subtype.val heq)
    refine ⟨t.centroid ℝ id, v.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.1
    · rw [hrim, hlink, hB, union_empty]

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalEdgeDualDisks
section
/-!
# Whole ambient dual disks of the original proper-disk edges

The same selected original chart produces the complete polygon face
link and hence the whole actual dual disk. Its old-boundary and normal
cuts remain separate. See Hudson1969, pp.58--63 and rigidity020, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- Each actual disk edge has its complete ambient dual disk and
literal centroid-link boundary, produced by its original selected
chart. This makes no region-containment assertion. See rigidity020. -/
theorem isFinitePLBallPair_edge_dualBlock
    {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2) :
    let : Fintype T.ambient.faces := T.finite.fintype
    IsFinitePLBallPair (ℝ × ℝ) (T.ambient.barycentricDualBlock s).space
      ((T.ambient.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).face_subset_vertices hs hps⟩
  have h3 : Module.finrank ℝ C3 = 3 := by simp [Module.finrank_prod]
  obtain ⟨n, P, hPi, hP, hPs⟩ := T.ambient.exists_polygon_faceLink_of_embedded_star
    T.finite h3 (T.marked_le 2 hs) hscard hps
    (fun x => T.chart (T.chart_index pD) (T.inverse x))
    (T.star_affine pD) (T.star_injective pD) (T.star_interior pD)
  exact T.ambient.isFinitePLBallPair_dualBlock_of_polygon_faceLink
    (T.marked_le 2 hs) P hPi hP hPs

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexBlocks
section
/-!
# Actual original vertex blocks and their centered charts

The literal barycentric vertex star inherits the same original chart.
Its image interior is obtained from an open neighborhood in the
original X, with no graph-ambient interior assumption. See Hudson1969,
pp.8--9, 58--63 and rigidity021, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- The unchanged ambient dual block at an actual disk vertex.
See Hudson pp.8--9 and rigidity021, section1. -/
noncomputable def vertexBlock (p : (T.marked 2).vertices) :
    SimplicialComplex ℝ (T.index → ℝ × V3) :=
  let : Fintype T.ambient.faces := T.finite.fintype
  T.ambient.barycentricDualBlock {(p : T.index → ℝ × V3)}

open Classical in
/-- The complete actual vertex dual has the literal centered
original chart, with image interior in C3 and all whole-face affine
formulas retained. See rigidity021, section1. -/
theorem vertexBlock_centered_chart (p : (T.marked 2).vertices) :
    (T.vertexBlock p).faces.Finite ∧
      (p : T.index → ℝ × V3) ∈ (T.vertexBlock p).vertices ∧
      (T.vertexBlock p).closedStar p = T.vertexBlock p ∧
      MapsTo (fun x => (T.inverse x : X)) (T.vertexBlock p).space
        (T.chart (T.chart_index p)).source ∧
      ∃ f : (T.index → ℝ × V3) → C3,
        (T.vertexBlock p).AffineOnFaces f ∧
        InjOn f (T.vertexBlock p).space ∧ f p = 0 ∧
        (0 : C3) ∈ interior (f '' (T.vertexBlock p).space) ∧
        ∀ x, f x = T.chart (T.chart_index p) (T.inverse x) -
          T.chart (T.chart_index p) (T.inverse p) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.vertexBlock p
  let H := T.chart (T.chart_index p)
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.vertices := T.marked_le 2 p.property
  have hNfinite : N.faces.Finite := T.ambient.barycentricDualBlock_finite {p.val}
  have hpN : (p : T.index → ℝ × V3) ∈ N.vertices := by
    simpa only [N, vertexBlock, Finset.centroid_singleton, id_eq] using
      T.ambient.faceCentroid_mem_barycentricDualBlock_vertices hpK
  have hNstar : N.closedStar p = N := by
    simpa only [N, vertexBlock, Finset.centroid_singleton, id_eq] using
      T.ambient.barycentricDualBlock_closedStar_faceCentroid hpK
  have hNS : N.space ⊆ (T.ambient.closedStar p).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hst⟩ :=
      T.ambient.exists_original_star_face_of_vertex_dual_face hpK hs
    exact (T.ambient.closedStar p).convexHull_subset_space ht (hst hxs)
  have hNsource : MapsTo (fun x => (T.inverse x : X)) N.space H.source :=
    fun _ hx => T.star_source p (hNS hx)
  have hHaffine : N.AffineOnFaces (fun x => H (T.inverse x)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ :=
      T.ambient.exists_original_star_face_of_vertex_dual_face hpK hs
    obtain ⟨a, ha⟩ := T.star_affine p t ht
    exact ⟨a, fun _ hx => ha (hst hx)⟩
  let K' := T.ambient.barycentricSubdivision
  have hKs : K'.space = T.ambient.space :=
    T.ambient.barycentricSubdivision_isSubdivision.space_eq
  let H' : T.neighborhood ≃ₜ K'.space :=
    T.model.trans (Homeomorph.setCongr hKs.symm)
  have hg' (z : K'.space) : (T.inverse z : X) = (H'.symm z : X) :=
    T.inverse_eq ⟨z, hKs.subset z.property⟩
  have hpK' : (p : T.index → ℝ × V3) ∈ K'.vertices :=
    (T.ambient.barycentricDualBlock_le {p.val}) hpN
  have hpD : (T.inverse p : X) ∈ j '' closedBall (0 : V2) 1 :=
    (T.inverse_mem_disk_iff (T.ambient.vertices_subset_space hpK)).mpr
      ((T.marked 2).vertices_subset_space p.property)
  have hpR : (T.inverse p : X) ∈ R := by
    obtain ⟨z, hz, hzp⟩ := hpD
    exact hzp ▸ T.disk_in_region hz
  have hNs : N = K'.closedStar p :=
    T.ambient.barycentricDualBlock_singleton_eq_closedStar hpK
  have hsource' : MapsTo (fun x => (T.inverse x : X)) (K'.closedStar p).space
      H.source := by
    rw [← hNs]
    exact hNsource
  obtain ⟨hHinj, _, hHint⟩ := K'.exists_original_open_neighborhood_inside_closedStar
    T.ambient.barycentricSubdivision_finite H' T.inverse hg' hpK'
    (T.region_interior hpR) H hsource'
  rw [← hNs] at hHinj hHint
  let a : C3 →ᴬ[ℝ] C3 := ContinuousAffineMap.id ℝ C3 -
    ContinuousAffineMap.const ℝ C3 (H (T.inverse p))
  let f : (T.index → ℝ × V3) → C3 :=
    fun x => H (T.inverse x) - H (T.inverse p)
  have hf : N.AffineOnFaces f := hHaffine.postcomp a
  have hfi : InjOn f N.space := by
    intro x hx y hy hxy
    exact hHinj hx hy (sub_left_inj.mp hxy)
  have hfp : f p = 0 := sub_self _
  let aH := (ContinuousAffineEquiv.constVAdd ℝ C3 (-(H (T.inverse p)))).toHomeomorph
  have hopen : IsOpen (aH '' interior ((fun x => H (T.inverse x)) '' N.space)) :=
    aH.isOpenMap _ isOpen_interior
  have hsub : aH '' interior ((fun x => H (T.inverse x)) '' N.space) ⊆
      f '' N.space := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    refine ⟨x, hx, ?_⟩
    change H (T.inverse x) - H (T.inverse p) = -H (T.inverse p) + H (T.inverse x)
    rw [sub_eq_add_neg, add_comm]
  have hz : (0 : C3) ∈ aH '' interior ((fun x => H (T.inverse x)) '' N.space) := by
    refine ⟨H (T.inverse p), hHint, ?_⟩
    change -H (T.inverse p) + H (T.inverse p) = 0
    exact neg_add_cancel _
  exact ⟨hNfinite, hpN, hNstar, hNsource, f, hf, hfi, hfp,
    interior_maximal hsub hopen hz, fun _ => rfl⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalFrontierStars
section
/-!
# Genuine planar charts of original boundary stars along the disk

The actual original frontier subtype supplies its open plane chart.
Continuity of the unchanged graph transports a complete boundary-star
neighborhood into that chart. All face formulas keep the same inverse.
See Hudson1969, pp.15--19,58--63 and rigidity023, section1.
-/

set_option autoImplicit false

open Set Metric Geometry Filter
open scoped Topology

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- The same original pair chart restricts to a whole face-affine
boundary star with genuine planar image interior at the original
vertex. No interior in the graph ambient is used. See rigidity023. -/
theorem exists_frontier_star_plane_chart (p : (T.marked 2).vertices)
    (hpfront : (T.inverse p : X) ∈ frontier R) :
    ∃ f : (T.index → ℝ × V3) → P2,
      ((T.marked 1).closedStar p).AffineOnFaces f ∧
      InjOn f ((T.marked 1).closedStar p).space ∧
      f p ∈ interior (f '' ((T.marked 1).closedStar p).space) ∧
      ∀ x, f x = ((T.chart (T.chart_index p) (T.inverse x)).1.2,
        (T.chart (T.chart_index p) (T.inverse x)).2) := by
  classical
  let H := T.chart (T.chart_index p)
  let S := (T.marked 1).closedStar p
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.vertices := T.marked_le 2 p.property
  have hpKs := T.ambient.vertices_subset_space hpK
  have hpH : (T.inverse p : X) ∈ H.source := T.star_source p
    ((T.ambient.closedStar p).vertices_subset_space
      ⟨hpK, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        using (show {p.val} ∈ T.ambient.faces from hpK)⟩)
  have hhalf : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
    rcases T.chart_model (T.chart_index p) with ⟨hinside, _⟩ | ⟨hhalf, _⟩
    · exact False.elim (hpfront.2 (hinside hpH))
    · exact hhalf
  let ell : C3 →L[ℝ] ℝ :=
    { toFun := fun z => z.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let rho : C3 →L[ℝ] P2 :=
    { toFun := fun z => (z.1.2, z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let a : P2 →L[ℝ] C3 :=
    { toFun := fun z => ((0, z.1), z.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := by fun_prop }
  have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
    intro he
    have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have hfront := H.isImage_frontier_of_affine_nonneg ell.toContinuousAffineMap hell hhalf
  let x0 : frontier R := ⟨T.inverse p, hpfront⟩
  obtain ⟨q, hqs, _, hqval, _⟩ := H.exists_affine_hypersurface_chart
    ell.toContinuousAffineMap hfront a.toContinuousAffineMap rho.toContinuousAffineMap
    (fun _ => rfl) (by
      intro z hz
      change ((0, z.1.2), z.2) = z
      exact Prod.ext (Prod.ext hz.symm rfl) rfl)
    (fun _ => rfl) x0
  have hSstar : S ≤ T.ambient.closedStar p :=
    fun _ hs => ⟨T.marked_le 1 hs.1, T.marked_le 1 hs.2⟩
  have hSbound : S ≤ T.marked 1 := fun _ hs => hs.1
  have hSK : S.space ⊆ T.ambient.space :=
    SimplicialComplex.space_subset_of_le (hSbound.trans (T.marked_le 1))
  have hSS : MapsTo (fun x => (T.inverse x : X)) S.space H.source :=
    fun _ hx => T.star_source p (SimplicialComplex.space_subset_of_le hSstar hx)
  have hSF : MapsTo (fun x => (T.inverse x : X)) S.space (frontier R) :=
    fun _ hx => (T.inverse_mem_boundary_iff (hSK hx)).mpr
      (SimplicialComplex.space_subset_of_le hSbound hx)
  let f : (T.index → ℝ × V3) → P2 := fun x => rho (H (T.inverse x))
  have hf : S.AffineOnFaces f :=
    (show S.AffineOnFaces (fun x => H (T.inverse x)) from
      fun t ht => T.star_affine p t (hSstar ht)).postcomp rho.toContinuousAffineMap
  have hfi : InjOn f S.space := by
    intro x hx y hy hxy
    change ((H (T.inverse x)).1.2, (H (T.inverse x)).2) =
      ((H (T.inverse y)).1.2, (H (T.inverse y)).2) at hxy
    have hxzero := (hfront.apply_mem_iff (hSS hx)).mpr (hSF hx)
    have hyzero := (hfront.apply_mem_iff (hSS hy)).mpr (hSF hy)
    apply T.star_injective p (SimplicialComplex.space_subset_of_le hSstar hx)
      (SimplicialComplex.space_subset_of_le hSstar hy)
    exact Prod.ext (Prod.ext (hxzero.trans hyzero.symm)
      (congrArg (fun z : P2 => z.1) hxy)) (congrArg (fun z : P2 => z.2) hxy)
  have hpB : (p : T.index → ℝ × V3) ∈ (T.marked 1).vertices :=
    (SimplicialComplex.vertex_mem_subcomplex_space_iff (T.marked_le 1) hpK).mp
      ((T.inverse_mem_boundary_iff hpKs).mp hpfront)
  obtain ⟨r, hr, hrS⟩ := (T.marked 1).exists_ball_inter_space_subset_closedStar
    (T.marked_finite 1) hpB
  have hFp : T.graph x0 = (p : T.index → ℝ × V3) := by
    change T.graph (T.inverse p) = _
    rw [T.inverse_eq ⟨p, hpKs⟩, ← T.model_eq (T.model.symm ⟨p, hpKs⟩),
      T.model.apply_symm_apply]
  have hF : Continuous (fun x : frontier R => T.graph x) :=
    T.graph_continuous.comp continuous_subtype_val
  have hN : (fun x : frontier R => T.graph x) ⁻¹' S.space ∈ 𝓝 x0 := by
    have hb : ball (p : T.index → ℝ × V3) r ∈ 𝓝 (T.graph x0) := by
      rw [hFp]
      exact ball_mem_nhds _ hr
    apply Filter.mem_of_superset (hF.continuousAt.preimage_mem_nhds hb)
    intro x hx
    exact hrS ⟨T.boundary_space.symm.subset ⟨x, x.property, rfl⟩, hx⟩
  have hpq : x0 ∈ q.source := by
    rw [hqs]
    exact hpH
  have hqint : q x0 ∈ interior (q '' ((fun x : frontier R => T.graph x) ⁻¹' S.space)) :=
    mem_interior_iff_mem_nhds.mpr (q.image_mem_nhds hpq hN)
  have himage : q '' ((fun x : frontier R => T.graph x) ⁻¹' S.space) ⊆ f '' S.space := by
    rintro _ ⟨x, hx, rfl⟩
    have hxC : (x : X) ∈ T.neighborhood := T.frontier_subset_neighborhood x.property
    have hFx : (T.model ⟨x, hxC⟩ : T.index → ℝ × V3) = T.graph x :=
      T.model_eq ⟨x, hxC⟩
    have hInv : (T.inverse (T.graph x) : X) = (x : X) := by
      rw [← hFx, T.inverse_eq (T.model ⟨x, hxC⟩), T.model.symm_apply_apply]
    refine ⟨T.graph x, hx, ?_⟩
    change rho (H (T.inverse (T.graph x))) = q x
    rw [hInv, hqval]
    rfl
  refine ⟨f, hf, hfi, ?_, fun _ => rfl⟩
  have hint := interior_mono himage hqint
  simpa only [hqval, ContinuousLinearMap.coe_toContinuousAffineMap, x0, f, S] using hint

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.OriginalFrontierEdgeCofaces
section
/-!
# Entire original boundary dual intervals at disk edges

The genuine planar chart bounds faces only in its actual boundary
star. That star retains every coface of the edge, hence its entire
dual complex is the original boundary dual.
See Hudson1969, pp.8--9,58--63 and rigidity023, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Two whole original boundary triangles, with their exhaustive
classification, come from the actual planar boundary-star image.
See rigidity023, section2. -/
theorem exists_frontier_edge_triangle_cofaces
    {s : Finset (T.index → ℝ × V3)} (hsD : s ∈ (T.marked 2).faces)
    (hsB : s ∈ (T.marked 1).faces) (hscard : s.card = 2) :
    ∃ t ∈ (T.marked 1).faces, ∃ v ∈ (T.marked 1).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      ∀ u ∈ (T.marked 1).faces, s ⊆ u → u.card = 3 → u = t ∨ u = v := by
  classical
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hsD
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).face_subset_vertices hsD hps⟩
  have hpB : (T.inverse p : X) ∈ frontier R :=
    (T.inverse_mem_boundary_iff (T.ambient.subset_space (T.marked_le 1 hsB) hps)).mpr
      ((T.marked 1).subset_space hsB hps)
  obtain ⟨f, hf, hi, hint, _⟩ := T.exists_frontier_star_plane_chart pD hpB
  have hcard : s.card = Module.finrank ℝ P2 := by simpa [Module.finrank_prod] using hscard
  simpa only [Module.finrank_prod, Module.finrank_self] using
    (T.marked 1).exists_paired_facet_of_embedded_star (T.marked_finite 1)
      hsB hcard hps f hf hi hint

open Classical in
/-- The same original boundary edge dual is an entire finite PL
interval with both original triangle centroids as its exact link.
No global dimension bound for the old boundary mark is assumed.
See rigidity023, section2. -/
theorem exists_frontier_edge_dual_interval
    {s : Finset (T.index → ℝ × V3)} (hsD : s ∈ (T.marked 2).faces)
    (hsB : s ∈ (T.marked 1).faces) (hscard : s.card = 2) :
    let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
    ∃ t ∈ (T.marked 1).faces, ∃ v ∈ (T.marked 1).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      IsFinitePLBallPair ℝ ((T.marked 1).barycentricDualBlock s).space
        {t.centroid ℝ id, v.centroid ℝ id} ∧
      (((T.marked 1).barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, v.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hsD
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).face_subset_vertices hsD hps⟩
  have hpB : (T.inverse p : X) ∈ frontier R :=
    (T.inverse_mem_boundary_iff (T.ambient.subset_space (T.marked_le 1 hsB) hps)).mpr
      ((T.marked 1).subset_space hsB hps)
  obtain ⟨f, hf, hi, _, _⟩ := T.exists_frontier_star_plane_chart pD hpB
  let S := (T.marked 1).closedStar p
  let : Fintype S.faces :=
    (SimplicialComplex.finite_closedStar_faces (T.marked_finite 1) p).fintype
  have hbound : ∀ u ∈ S.faces, u.card ≤ 2 + 1 := by
    intro u hu
    simpa only [Module.finrank_prod, Module.finrank_self] using
      hf.face_card_le_of_injOn hi hu
  have hcoface {u : Finset (T.index → ℝ × V3)}
      (hu : u ∈ (T.marked 1).faces) (hsu : s ⊆ u) : u ∈ S.faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
  have hdual : S.barycentricDualBlock s = (T.marked 1).barycentricDualBlock s :=
    (T.marked 1).barycentricDualBlock_eq_of_cofaces_in_subcomplex S
      (fun _ hu => hu.1) s (fun _ hu hsu => hcoface hu hsu)
  obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hexhaust⟩ :=
    T.exists_frontier_edge_triangle_cofaces hsD hsB hscard
  have hpair := S.isFinitePLBallPair_barycentricDualBlock_of_paired_facet
    hbound (hcoface hsB Subset.rfl) (hcoface ht hst) (hcoface hv hsv)
    hscard htc hvc hst hsv htv (fun u hu hsu huc => hexhaust u hu.1 hsu huc)
  have hlink := S.barycentricDualBlock_link_space_of_paired_facet
    hbound (hcoface hsB Subset.rfl) (hcoface ht hst) (hcoface hv hsv)
    hscard htc hvc hst hsv (fun u hu hsu huc => hexhaust u hu.1 hsu huc)
  rw [hdual] at hpair hlink
  exact ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hpair.1, hlink⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.OriginalFaceInterior
section
/-!
# Complete nonboundary face duals stay in the original region interior

The full boundary mark excludes the entire old frontier from the dual.
Its connected image under the original inverse and its actual disk
centroid then retain the whole region interior in X.
See Hudson1969, pp.58--63 and rigidity023, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- Every point of a disk face's entire ambient dual maps into the
original region interior if that face is absent from the old boundary
mark. No graph-ambient interior is used. See rigidity023, section4. -/
theorem dualBlock_mapsTo_original_interior
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hsB : s ∉ (T.marked 1).faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    MapsTo (fun x => (T.inverse x : X))
      (T.ambient.barycentricDualBlock s).space (interior R) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  let N := T.ambient.barycentricDualBlock s
  let c := s.centroid ℝ id
  have hNK : N.space ⊆ T.ambient.space :=
    (SimplicialComplex.space_subset_of_le (T.ambient.barycentricDualBlock_le s)).trans
      T.ambient.barycentricSubdivision_isSubdivision.space_eq.subset
  have hcN : c ∈ N.space := N.vertices_subset_space
    (T.ambient.faceCentroid_mem_barycentricDualBlock_vertices (T.marked_le 2 hs))
  have hspace : N.space ∩ (T.marked 1).space = ∅ := by
    calc
      N.space ∩ (T.marked 1).space = ((T.marked 1).barycentricDualBlock s).space :=
        T.ambient.barycentricDualBlock_space_inter_subcomplex (T.marked 1) (T.marked_le 1) s
      _ = ∅ := (T.marked 1).barycentricDualBlock_space_eq_empty_of_not_face
        ((T.marked 2).nonempty_of_mem_faces hs) hsB
  have hstar : N.closedStar c = N :=
    T.ambient.barycentricDualBlock_closedStar_faceCentroid (T.marked_le 2 hs)
  have hcv : StarConvex ℝ c N.space := by
    have h := N.starConvex_closedFaceStar {c} (p := c) (by
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
    simpa only [N.closedFaceStar_singleton_eq_closedStar, hstar] using h
  have hgc : ContinuousOn (fun x => (T.inverse x : X)) N.space :=
    continuous_subtype_val.comp_continuousOn (T.inverse_continuous.mono hNK)
  have hconn := (hcv.isPathConnected hcN).isConnected.isPreconnected.image
    (fun x => (T.inverse x : X)) hgc
  have hcD : c ∈ (T.marked 2).space := (T.marked 2).convexHull_subset_space hs
    (s.centroid_mem_convexHull ((T.marked 2).nonempty_of_mem_faces hs))
  obtain ⟨hcParam, hjc⟩ := T.parameter_disk_point hcD
  have hcR : (T.inverse c : X) ∈ R := hjc ▸ T.disk_in_region hcParam
  have hcint : (T.inverse c : X) ∈ interior R := by
    apply (mem_interior_iff_notMem_frontier hcR).mpr
    intro hcB
    exact hspace.subset ⟨hcN, (T.inverse_mem_boundary_iff (hNK hcN)).mp hcB⟩
  have hdisjoint : Disjoint (frontier (interior R))
      ((fun x => (T.inverse x : X)) '' N.space) := by
    apply disjoint_left.mpr
    rintro _ hxB ⟨x, hx, rfl⟩
    exact hspace.subset ⟨hx, (T.inverse_mem_boundary_iff (hNK hx)).mp
      (frontier_interior_subset hxB)⟩
  have hsub := hconn.m76_subset_of_disjoint_frontier isOpen_interior hdisjoint
    ⟨T.inverse c, ⟨c, hcN, rfl⟩, hcint⟩
  exact fun x hx => hsub ⟨x, hx, rfl⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalEdgeRegion
section
/-!
# Actual region edge disks with the entire original boundary rim

At an old-boundary edge, its original boundary dual interval and two
original tetrahedral rim witnesses cut the ambient disk by the literal
region halfspace. Nonboundary edges retain their whole dual disk.
See Hudson1969, pp.58--63 and rigidity023, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Each original disk edge has its actual region dual as a finite
PL disk with the whole link and old-boundary rim. No boundary disk,
signed witness, or region-disk certificate is supplied as a premise.
See rigidity023, section4. -/
theorem edge_region_ball (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s)
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2) :
    IsFinitePLBallPair (ℝ × ℝ) (T.dualRegion s) (T.dualRegionRim s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  let N := T.ambient.barycentricDualBlock s
  let Q := (N.link (s.centroid ℝ id)).space
  let H := T.chart (T.chart_index p)
  have hpair : IsFinitePLBallPair (ℝ × ℝ) N.space Q :=
    T.isFinitePLBallPair_edge_dualBlock hs hscard
  have hQN : Q ⊆ N.space := hpair.1
  have hNK : N.space ⊆ T.ambient.space :=
    (SimplicialComplex.space_subset_of_le (T.ambient.barycentricDualBlock_le s)).trans
      T.ambient.barycentricSubdivision_isSubdivision.space_eq.subset
  have hNvertex : N.space ⊆ (T.vertexBlock p).space :=
    SimplicialComplex.space_subset_of_le (T.ambient.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hps))
  have hNS : MapsTo (fun x => (T.inverse x : X)) N.space H.source :=
    fun _ hx => (T.vertexBlock_centered_chart p).2.2.2.1 (hNvertex hx)
  by_cases hsB : s ∈ (T.marked 1).faces
  · let L := (T.marked 1).barycentricDualBlock s
    have hpB : (T.inverse p : X) ∈ frontier R :=
      (T.inverse_mem_boundary_iff (T.ambient.subset_space (T.marked_le 2 hs) hps)).mpr
        ((T.marked 1).subset_space hsB hps)
    have hsstar : s ∈ (T.ambient.closedStar p).faces := by
      refine ⟨T.marked_le 2 hs, ?_⟩
      simpa only [Finset.insert_eq_of_mem hps] using (T.marked_le 2 hs)
    have hpH : (T.inverse p : X) ∈ H.source :=
      T.star_source p ((T.ambient.closedStar p).subset_space hsstar hps)
    have hhalf : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases T.chart_model (T.chart_index p) with ⟨hinside, _⟩ | ⟨hhalf, _⟩
      · exact False.elim (hpB.2 (hinside hpH))
      · exact hhalf
    let ell : C3 →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have hfront := H.isImage_frontier_of_affine_nonneg ell.toContinuousAffineMap hell hhalf
    obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hW, hWlink⟩ :=
      T.exists_frontier_edge_dual_interval hs hsB hscard
    have hne : t.centroid ℝ id ≠ v.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 1).faces) = ⟨v, hv⟩ :=
        (T.marked 1).faceCentroid_injective he
      exact htv (congrArg Subtype.val heq)
    have hNB : N.space ∩ (T.marked 1).space = L.space :=
      T.ambient.barycentricDualBlock_space_inter_subcomplex (T.marked 1) (T.marked_le 1) s
    have hzero : N.space ∩ {x | ell (H (T.inverse x)) = 0} = L.space := by
      calc
        N.space ∩ {x | ell (H (T.inverse x)) = 0} = N.space ∩ (T.marked 1).space := by
          ext x
          exact and_congr_right (fun hx => (hfront.apply_mem_iff (hNS hx)).trans
            (T.inverse_mem_boundary_iff (hNK hx)))
        _ = L.space := hNB
    have hlink : (L.link (s.centroid ℝ id)).space = L.space ∩ Q :=
      SimplicialComplex.link_space_eq_inter_of_closedStar_eq N L
        (T.ambient.barycentricDualBlock_mono_of_subcomplex (T.marked 1) (T.marked_le 1) s)
        (s.centroid ℝ id) ((T.marked 1).barycentricDualBlock_closedStar_faceCentroid hsB)
    have hqzero : Q ∩ {x | ell (H (T.inverse x)) = 0} =
        {t.centroid ℝ id, v.centroid ℝ id} := by
      calc
        Q ∩ {x | ell (H (T.inverse x)) = 0} = L.space ∩ Q := by
          ext x
          exact ⟨fun hx => ⟨hzero.subset ⟨hQN hx.1, hx.2⟩, hx.1⟩,
            fun hx => ⟨hx.2, (hzero.symm.subset hx.1).2⟩⟩
        _ = {t.centroid ℝ id, v.centroid ℝ id} := hlink.symm.trans hWlink
    have htz : ∀ x ∈ t, ell (H (T.inverse x)) = 0 := by
      intro x hx
      have htstar : t ∈ (T.ambient.closedStar p).faces := by
        refine ⟨T.marked_le 1 ht, ?_⟩
        simpa only [Finset.insert_eq_of_mem (hst hps)] using (T.marked_le 1 ht)
      have hxH := T.star_source p ((T.ambient.closedStar p).subset_space htstar hx)
      exact (hfront.apply_mem_iff hxH).mpr
        ((T.inverse_mem_boundary_iff (T.ambient.subset_space (T.marked_le 1 ht) hx)).mpr
          ((T.marked 1).subset_space ht hx))
    obtain ⟨u, _, w, _, _, _, _, _, huQ, hwQ, hun, hwp⟩ :=
      T.exists_edge_chart_sign_witnesses p hps hs hscard (T.marked_le 1 ht) htc hst
        ell.toContinuousAffineMap.toAffineMap hell htz
    have hgc : ContinuousOn (fun x => (T.inverse x : X)) N.space :=
      continuous_subtype_val.comp_continuousOn (T.inverse_continuous.mono hNK)
    have hcuts := hpair.signed_halves_of_zero_arc (fun x => ell (H (T.inverse x)))
      (ell.continuous.comp_continuousOn (H.continuousOn.comp hgc hNS))
      hW hne hzero hqzero ⟨u.centroid ℝ id, huQ, hun⟩ ⟨w.centroid ℝ id, hwQ, hwp⟩
    have hcarrier : N.space ∩ {x | 0 ≤ ell (H (T.inverse x))} = T.dualRegion s := by
      ext x
      exact and_congr_right (fun hx => (hhalf _ (hNS hx)).symm.trans
        (T.inverse_mem_region_iff (hNK hx)))
    have hrim : L.space ∪ (Q ∩ {x | 0 ≤ ell (H (T.inverse x))}) =
        T.dualRegionRim s := by
      change L.space ∪ (Q ∩ {x | 0 ≤ ell (H (T.inverse x))}) =
        (Q ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space)
      rw [hNB]
      have hR (x : T.index → ℝ × V3) (hx : x ∈ Q) :
          0 ≤ ell (H (T.inverse x)) ↔ x ∈ (T.marked 0).space :=
        (hhalf _ (hNS (hQN hx))).symm.trans (T.inverse_mem_region_iff (hNK (hQN hx)))
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · exact Or.inl ⟨hx.1, (hR x hx.1).mp hx.2⟩
      · rintro (hx | hx)
        · exact Or.inr ⟨hx.1, (hR x hx.1).mpr hx.2⟩
        · exact Or.inl hx
    rw [hcarrier, hrim] at hcuts
    exact hcuts.2
  · have hNint := T.dualBlock_mapsTo_original_interior hs hsB
    have hNR : N.space ⊆ (T.marked 0).space :=
      fun _ hx => (T.inverse_mem_region_iff (hNK hx)).mp (interior_subset (hNint hx))
    have hQR : Q ⊆ (T.marked 0).space := hQN.trans hNR
    have hNB : N.space ∩ (T.marked 1).space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ((T.inverse_mem_boundary_iff (hNK hx.1)).mpr hx.2).2 (hNint hx.1)
    have hcarrier : T.dualRegion s = N.space := inter_eq_left.mpr hNR
    have hrim : T.dualRegionRim s = Q := by
      change (Q ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) = Q
      rw [inter_eq_left.mpr hQR, hNB, union_empty]
    rw [hcarrier, hrim]
    exact hpair

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalEdgeNormalHalves
section
/-!
# Both complete normal halves of the original region edge disk

The whole disk contact is the exact zero arc of the original weighted
normal. Its two literal signed halves retain their complete old rim and
central arc, with actual opposite coface witnesses. See rigidity024.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The same weighted original height cuts the region edge disk
into its two literal finite PL half-disks, retaining all central and
old-frontier rim points and both actual witnesses. See rigidity024. -/
theorem exists_edge_normal_halves
    (p : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hps : (p : T.index → ℝ × V3) ∈ s) (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) :
    IsFinitePLBallPair (ℝ × ℝ) (T.dualRegion s ∩ {x | T.height p x ≤ 0})
        ((T.dualRegionRim s ∩ {x | T.height p x ≤ 0}) ∪
          (T.dualRegion s ∩ (T.marked 2).space)) ∧
      IsFinitePLBallPair (ℝ × ℝ) (T.dualRegion s ∩ {x | 0 ≤ T.height p x})
        ((T.dualRegion s ∩ (T.marked 2).space) ∪
          (T.dualRegionRim s ∩ {x | 0 ≤ T.height p x})) ∧
      ∃ t ∈ (T.marked 2).faces, ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
        s ⊆ t ∧ t.card = 3 ∧ t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
        u.centroid ℝ id ∈ T.dualRegionRim s ∧
        v.centroid ℝ id ∈ T.dualRegionRim s ∧
        T.height p (u.centroid ℝ id) < 0 ∧ 0 < T.height p (v.centroid ℝ id) := by
  have hball := T.edge_region_ball p hps hs hscard
  obtain ⟨a, z, haz, hW, hrim⟩ := T.exists_edge_zero_arc hs hscard
  have hzero : T.dualRegion s ∩ {x | T.height p x = 0} =
      T.dualRegion s ∩ (T.marked 2).space := by
    ext x
    exact and_congr_right (fun hx => T.height_eq_zero_iff_on_dualRegion p hps hx)
  have hqzero : T.dualRegionRim s ∩ {x | T.height p x = 0} = {a, z} := by
    calc
      T.dualRegionRim s ∩ {x | T.height p x = 0} =
          T.dualRegionRim s ∩ (T.marked 2).space := by
        ext x
        exact and_congr_right (fun hx =>
          T.height_eq_zero_iff_on_dualRegion p hps (hball.1 hx))
      _ = {a, z} := hrim
  obtain ⟨t, ht, hst, htc⟩ := T.exists_disk_triangle_coface hs
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huRim, hvRim, hun, hvp⟩ :=
    T.exists_edge_normal_witnesses p hps hs hscard ht htc hst
  have hcuts := hball.signed_halves_of_zero_arc (T.height p)
    (T.continuousOn_height_dualRegion p hps) hW haz hzero hqzero
    ⟨u.centroid ℝ id, huRim, hun⟩ ⟨v.centroid ℝ id, hvRim, hvp⟩
  exact ⟨hcuts.1, hcuts.2, t, ht, u, hu, v, hv, hst, htc, htu, htv,
    huc, hvc, huRim, hvRim, hun, hvp⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleApex
section
/-!
# The actual opposite vertex of a disk-triangle coface

The full disk mark and its intrinsic face dimension exclude the
opposite tetrahedron vertex from the entire disk carrier.
See Hudson1969, pp.8--9 and rigidity019, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The unique opposite vertex of an actual tetrahedral coface is
outside the complete original disk mark. See rigidity019, section3. -/
theorem exists_triangle_coface_apex
    {s t : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) (ht : t ∈ T.ambient.faces) (htcard : t.card = 4)
    (hst : s ⊆ t) :
    ∃ v, v ∉ s ∧ insert v s = t ∧ v ∉ (T.marked 2).space := by
  classical
  obtain ⟨v, hvs, hvt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hst, (show s.card + 1 = t.card by omega)⟩
  refine ⟨v, hvs, hvt, ?_⟩
  intro hvD
  have hvt' : v ∈ t := hvt ▸ Finset.mem_insert_self v s
  have hvK := T.ambient.face_subset_vertices ht hvt'
  have hv : v ∈ (T.marked 2).vertices :=
    (SimplicialComplex.vertex_mem_subcomplex_space_iff (T.marked_le 2) hvK).mp hvD
  have htD : t ∈ (T.marked 2).faces := by
    apply T.marked_full 2 t ht
    intro z hz
    rw [← hvt] at hz
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact hv
    · exact (T.marked 2).face_subset_vertices hs hzs
  have hbound := T.disk_face_card_le htD
  omega

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Topology.Mathlib.ShortSegmentNeighborhood
section
/-!
# Actual short segments in prescribed open neighborhoods

Continuity on the entire convex carrier retains a short positive
segment from its specified endpoint. This is the strict witness used
inside the original relative-region overlap in rigidity019, section3.
-/

set_option autoImplicit false

open Set
open scoped Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

/-- An actual continuous map on a convex carrier takes some strictly
positive short segment parameter into any open neighborhood of its
initial value. The second endpoint need not differ. See rigidity019. -/
theorem ContinuousOn.exists_short_segment_mem_open
    {S : Set E} {f : E → X} (hf : ContinuousOn f S) (hS : Convex ℝ S)
    {b v : E} (hb : b ∈ S) (hv : v ∈ S) {U : Set X}
    (hU : IsOpen U) (hbU : f b ∈ U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, f (AffineMap.lineMap b v r) ∈ U := by
  let c : ℝ → E := AffineMap.lineMap b v
  have hc : Continuous c := AffineMap.lineMap_continuous
  have hmap : MapsTo c (Icc 0 1) S :=
    fun _ hr => hS.segment_subset hb hv (lineMap_mem_segment ℝ b v hr)
  have hfc : ContinuousOn (f ∘ c) (Icc 0 1) := hf.comp hc.continuousOn hmap
  have hbU' : (f ∘ c) 0 ∈ U := by
    simpa only [Function.comp_apply, c, AffineMap.lineMap_apply_zero] using hbU
  have hpre : (f ∘ c) ⁻¹' U ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hfc 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hU.mem_nhds hbU')
  obtain ⟨W, hW, hzeroW, hWU⟩ := mem_nhdsWithin.mp hpre
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨r, hrW, hr⟩ := mem_closure_iff.mp hzero W hW hzeroW
  exact ⟨r, hr, hWU ⟨hrW, hr.1.le, hr.2.le⟩⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleSignWitness
section
/-!
# A strict sign witness in each original tetrahedral coface

The literal inverse sends a short whole-region edge into the actual
relative agreement neighborhood of the two fixed original charts.
The opposite vertex has nonzero height, making the witness strict.
See Brown1962 Lemma6 and rigidity019, section3.
-/

set_option autoImplicit false

open Set Metric Geometry SignType

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The actual relative original-chart overlap supplies a strict
same-sign point in every whole tetrahedron incident to the common
disk triangle. No witness is a premise. See rigidity019, section3. -/
theorem exists_triangle_coface_sign_witness
    (p q : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s)
    (ht : t ∈ T.ambient.faces) (htcard : t.card = 4) (hst : s ⊆ t) :
    ∃ x ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)),
      0 < T.height p x * T.height q x := by
  classical
  obtain ⟨v, _, hvt, hvD⟩ := T.exists_triangle_coface_apex hs hscard ht htcard hst
  have hpHull : (p : T.index → ℝ × V3) ∈ convexHull ℝ (t : Set _) :=
    subset_convexHull ℝ _ (hst hps)
  have hvHull : v ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)) :=
    subset_convexHull ℝ _ (hvt ▸ Finset.mem_insert_self v s)
  have htp : t ∈ (T.ambient.closedStar p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have htq : t ∈ (T.ambient.closedStar q).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hqs)] using ht⟩
  have hHullp := (T.ambient.closedStar p).convexHull_subset_space htp
  have hHullq := (T.ambient.closedStar q).convexHull_subset_space htq
  have htR := T.triangle_coface_mem_region hs hscard ht hst
  have hHullR := (T.marked 0).convexHull_subset_space htR
  have hpDisk := (T.marked 2).vertices_subset_space p.property
  have hpzero : T.height p p = 0 :=
    (T.height_eq_zero_iff p (hHullp hpHull) (hHullR hpHull)).mpr hpDisk
  have hvnonzero : T.height p v ≠ 0 :=
    fun h => hvD ((T.height_eq_zero_iff p (hHullp hvHull) (hHullR hvHull)).mp h)
  obtain ⟨hpParam, hjp⟩ := T.parameter_disk_point hpDisk
  let z : D := ⟨T.parameter p, hpParam⟩
  have hjz : j z = (T.inverse p : X) := hjp
  have hsource : j z ∈ (T.chart (T.chart_index p)).source ∩
      (T.chart (T.chart_index q)).source := by
    rw [hjz]
    exact ⟨T.star_source p (hHullp hpHull), T.star_source q (hHullq hpHull)⟩
  obtain ⟨V, hV, hzV, _, hsign⟩ :=
    T.overlap (T.chart_index p) (T.chart_index q) z hsource
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hzU : j z ∈ U := by
    change (⟨j z, T.disk_in_region z.property⟩ : R) ∈
      (Subtype.val : R → X) ⁻¹' U
    rwa [hUV]
  have hpU : (T.inverse p : X) ∈ U := hjz ▸ hzU
  have hg : ContinuousOn (fun x => (T.inverse x : X))
      (convexHull ℝ (t : Set (T.index → ℝ × V3))) :=
    (continuous_subtype_val.comp_continuousOn T.inverse_continuous).mono
      (T.ambient.convexHull_subset_space ht)
  obtain ⟨r, hr, hrU⟩ := hg.exists_short_segment_mem_open
    (convex_convexHull ℝ _) hpHull hvHull hU hpU
  let x := AffineMap.lineMap (p : T.index → ℝ × V3) v r
  have hxHull : x ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)) :=
    (convex_convexHull ℝ _).segment_subset hpHull hvHull
      (lineMap_mem_segment ℝ _ _ ⟨hr.1.le, hr.2.le⟩)
  have hxK := T.ambient.convexHull_subset_space ht hxHull
  have hxR : (T.inverse x : X) ∈ R :=
    (T.inverse_mem_region_iff hxK).mpr (hHullR hxHull)
  have hxV : (⟨T.inverse x, hxR⟩ : R) ∈ V := by
    rw [← hUV]
    exact hrU
  have hsignx : sign (T.height p x) = sign (T.height q x) := hsign hxV
  obtain ⟨a, ha⟩ := T.height_affine p t htp
  have hxheight : T.height p x = r * T.height p v := by
    rw [ha hxHull]
    change a.toAffineMap (AffineMap.lineMap (p : T.index → ℝ × V3) v r) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    change (1 - r) * a p + r * a v = r * T.height p v
    rw [← ha hpHull, ← ha hvHull, hpzero, mul_zero, zero_add]
  have hxnonzero : T.height p x ≠ 0 := by
    rw [hxheight]
    exact mul_ne_zero hr.1.ne' hvnonzero
  refine ⟨x, hxHull, ?_⟩
  rcases lt_or_gt_of_ne hxnonzero with hneg | hpos
  · exact mul_pos_of_neg_of_neg hneg
      (sign_eq_neg_one_iff.mp (hsignx.symm.trans (sign_neg hneg)))
  · exact mul_pos hpos (sign_eq_one_iff.mp (hsignx.symm.trans (sign_pos hpos)))

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Affine.Mathlib.SingleVertexAffineSigns
section
/-!
# Whole affine signs determined by one vertex

Two scalar affine functions zero at all but one vertex are proportional
on the entire hull. One actual strict same-sign witness makes their
proportionality positive, retaining both complete closed halves.
See Hudson1969, pp.8--9 and rigidity019, section4.
-/

set_option autoImplicit false

open Set SignType

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A strict same-sign witness for affine functions supported at a
single vertex determines their signs on the whole convex hull.
No affine independence or ambient orientation is assumed.
See rigidity019, section4. -/
theorem sign_eqOn_convexHull_of_single_vertex
    (a b : E →ᵃ[ℝ] ℝ) {s : Finset E} {v : E}
    (hzero : ∀ z ∈ s, z ≠ v → a z = 0 ∧ b z = 0)
    {w : E} (hw : w ∈ convexHull ℝ (s : Set E)) (hpos : 0 < a w * b w) :
    EqOn (fun x => sign (a x)) (fun x => sign (b x)) (convexHull ℝ (s : Set E)) := by
  have haw : a w ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').1
  have hav : a v ≠ 0 := by
    intro hv
    have ha : EqOn a (AffineMap.const ℝ E 0) (s : Set E) := by
      intro z hz
      by_cases hzv : z = v
      · simpa only [hzv, const_apply] using hv
      · exact (hzero z hz hzv).1
    exact haw (AffineMap.eqOn_affineSpan ha (convexHull_subset_affineSpan _ hw))
  let r : ℝ := b v / a v
  have heq : EqOn b (r • a) (s : Set E) := by
    intro z hz
    change b z = r * a z
    by_cases hzv : z = v
    · rw [hzv]
      exact (div_mul_cancel₀ (b v) hav).symm
    · obtain ⟨haz, hbz⟩ := hzero z hz hzv
      rw [haz, hbz, mul_zero]
  have heqHull (x : E) (hx : x ∈ convexHull ℝ (s : Set E)) : b x = r * a x := by
    change b x = (r • a) x
    exact AffineMap.eqOn_affineSpan (f := b) (g := r • a) heq
      (convexHull_subset_affineSpan _ hx)
  have hr : 0 < r := by
    have hprod : 0 < (a w * a w) * r := by
      rw [heqHull w hw] at hpos
      convert hpos using 1
      ring
    exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr haw)).mp hprod
  intro x hx
  change sign (a x) = sign (b x)
  rw [heqHull x hx, sign_mul, sign_pos hr, one_mul]

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.OriginalTriangleCofaceSigns
section
/-!
# Complete normal-sign agreement on original tetrahedral cofaces

The actual short-edge witness determines the signs of the two affine
height formulas on every point of the same whole tetrahedron.
See Hudson1969, pp.8--9 and rigidity019, sections3--4.
-/

set_option autoImplicit false

open Set Metric Geometry SignType

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Both fixed original chart labels agree on an entire tetrahedron
incident to their common disk triangle, including its whole zero
face. See rigidity019, sections3--4. -/
theorem sign_eq_on_triangle_coface
    (p q : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s)
    (ht : t ∈ T.ambient.faces) (htcard : t.card = 4) (hst : s ⊆ t) :
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (convexHull ℝ (t : Set (T.index → ℝ × V3))) := by
  classical
  obtain ⟨v, _, hvt, _⟩ := T.exists_triangle_coface_apex hs hscard ht htcard hst
  have htp : t ∈ (T.ambient.closedStar p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have htq : t ∈ (T.ambient.closedStar q).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hqs)] using ht⟩
  have hHullp := (T.ambient.closedStar p).convexHull_subset_space htp
  have hHullq := (T.ambient.closedStar q).convexHull_subset_space htq
  have hHullR := (T.marked 0).convexHull_subset_space
    (T.triangle_coface_mem_region hs hscard ht hst)
  obtain ⟨a, ha⟩ := T.height_affine p t htp
  obtain ⟨b, hb⟩ := T.height_affine q t htq
  have hzero (z : T.index → ℝ × V3) (hz : z ∈ t) (hzv : z ≠ v) :
      a.toAffineMap z = 0 ∧ b.toAffineMap z = 0 := by
    have hzs : z ∈ s := (Finset.mem_insert.mp (hvt.symm ▸ hz)).resolve_left hzv
    have hzD := (T.marked 2).subset_space hs hzs
    have hzHull : z ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)) :=
      subset_convexHull ℝ _ hz
    exact ⟨(ha hzHull).symm.trans
      ((T.height_eq_zero_iff p (hHullp hzHull) (hHullR hzHull)).mpr hzD),
      (hb hzHull).symm.trans
        ((T.height_eq_zero_iff q (hHullq hzHull) (hHullR hzHull)).mpr hzD)⟩
  obtain ⟨w, hw, hpos⟩ :=
    T.exists_triangle_coface_sign_witness p q hs hscard hps hqs ht htcard hst
  have hpos' : 0 < a.toAffineMap w * b.toAffineMap w := by
    rw [ha hw, hb hw] at hpos
    exact hpos
  have heq := a.toAffineMap.sign_eqOn_convexHull_of_single_vertex
    b.toAffineMap hzero hw hpos'
  intro x hx
  change sign (T.height p x) = sign (T.height q x)
  rw [ha hx, hb hx]
  exact heq hx

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalEdgeDualSigns
section
/-!
# Complete original edge-side agreement

The same original triangle compares the two labels at the actual
strict coface witnesses. The whole half-disk zero test then propagates
their signs across every rim and central point. See rigidity024, section4.
-/

set_option autoImplicit false

open Set Geometry SignType

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The fixed original labels agree on every point of the whole
actual edge-region disk. The two half-disks and both strict witnesses
are constructed internally. See rigidity024, sections2--4. -/
theorem sign_eq_on_edge_dualRegion
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (T.dualRegion s) := by
  obtain ⟨hn, hp, t, ht, u, hu, v, hv, hst, htc, htu, htv,
    huc, hvc, huRim, hvRim, hun, hvp⟩ := T.exists_edge_normal_halves p hps hs hscard
  have hball := T.edge_region_ball p hps hs hscard
  have huHull : u.centroid ℝ id ∈ convexHull ℝ (u : Set (T.index → ℝ × V3)) :=
    u.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hu)
  have hvHull : v.centroid ℝ id ∈ convexHull ℝ (v : Set (T.index → ℝ × V3)) :=
    v.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hv)
  have heu : sign (T.height p (u.centroid ℝ id)) =
      sign (T.height q (u.centroid ℝ id)) :=
    T.sign_eq_on_triangle_coface p q ht htc (hst hps) (hst hqs) hu huc htu huHull
  have hev : sign (T.height p (v.centroid ℝ id)) =
      sign (T.height q (v.centroid ℝ id)) :=
    T.sign_eq_on_triangle_coface p q ht htc (hst hps) (hst hqs) hv hvc htv hvHull
  have hqu : T.height q (u.centroid ℝ id) < 0 :=
    sign_eq_neg_one_iff.mp (heu.symm.trans (sign_eq_neg_one_iff.mpr hun))
  have hqv : 0 < T.height q (v.centroid ℝ id) :=
    sign_eq_one_iff.mp (hev.symm.trans (sign_eq_one_iff.mpr hvp))
  have hpos : MapsTo (T.height q)
      (T.dualRegion s ∩ {x | 0 ≤ T.height p x}) (Ici 0) := by
    apply hp.mapsTo_nonneg_of_zeros_in_boundary (T.height q)
      ((T.continuousOn_height_dualRegion q hqs).mono inter_subset_left)
    · intro x hx
      exact Or.inl ⟨hx.1.1,
        (T.height_eq_zero_iff_on_dualRegion q hqs hx.1.1).mp hx.2⟩
    · exact ⟨v.centroid ℝ id, ⟨hball.1 hvRim, hvp.le⟩, hqv⟩
  have hneg : MapsTo (T.height q)
      (T.dualRegion s ∩ {x | T.height p x ≤ 0}) (Iic 0) := by
    apply hn.mapsTo_nonpos_of_zeros_in_boundary (T.height q)
      ((T.continuousOn_height_dualRegion q hqs).mono inter_subset_left)
    · intro x hx
      exact Or.inr ⟨hx.1.1,
        (T.height_eq_zero_iff_on_dualRegion q hqs hx.1.1).mp hx.2⟩
    · exact ⟨u.centroid ℝ id, ⟨hball.1 huRim, hun.le⟩, hqu⟩
  intro x hx
  change sign (T.height p x) = sign (T.height q x)
  have hzero : T.height p x = 0 ↔ T.height q x = 0 :=
    (T.height_eq_zero_iff_on_dualRegion p hps hx).trans
      (T.height_eq_zero_iff_on_dualRegion q hqs hx).symm
  rcases lt_trichotomy (T.height p x) 0 with hlt | heq | hgt
  · have hqne : T.height q x ≠ 0 := fun h => (ne_of_lt hlt) (hzero.mpr h)
    have hqlt : T.height q x < 0 := lt_of_le_of_ne (hneg ⟨hx, hlt.le⟩) hqne
    exact (sign_eq_neg_one_iff.mpr hlt).trans (sign_eq_neg_one_iff.mpr hqlt).symm
  · rw [heq, hzero.mp heq]
  · have hqne : T.height q x ≠ 0 := fun h => (ne_of_gt hgt) (hzero.mpr h)
    have hqgt : 0 < T.height q x :=
      lt_of_le_of_ne (hpos ⟨hx, hgt.le⟩) (Ne.symm hqne)
    exact (sign_eq_one_iff.mpr hgt).trans (sign_eq_one_iff.mpr hqgt).symm

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleDualSigns
section
/-!
# Both closed halves of the whole original triangle dual interval

The containing original coface is the triangle or a tetrahedron.
The original whole-face sign comparisons therefore identify both
closed halves, including every boundary point and the zero section.
See Hudson1969, pp.8--9, 58--63 and rigidity019, section5.
-/

set_option autoImplicit false

open Set Metric Geometry SignType

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- The two selected original normal labels agree on every point
of the entire actual triangle dual block. See rigidity019, section5. -/
theorem sign_eq_on_triangle_dualBlock
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (T.ambient.barycentricDualBlock s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  change EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
    (T.ambient.barycentricDualBlock s).space
  intro x hx
  change sign (T.height p x) = sign (T.height q x)
  obtain ⟨t, ht, hst, hxt⟩ := T.ambient.exists_coface_of_mem_dualBlock hx
  have htp : t ∈ (T.ambient.closedStar p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have htq : t ∈ (T.ambient.closedStar q).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hqs)] using ht⟩
  have hcard : t.card ≤ 4 := by
    simpa [Module.finrank_prod] using
      (T.star_affine p).face_card_le_of_injOn (T.star_injective p) htp
  have hle := Finset.card_le_card hst
  by_cases htcard : t.card = 4
  · exact T.sign_eq_on_triangle_coface p q hs hscard hps hqs ht htcard hst hxt
  · have hts : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    have hxD : x ∈ (T.marked 2).space :=
      (T.marked 2).convexHull_subset_space hs (hts.symm ▸ hxt)
    have hxR := T.triangle_dualBlock_subset_region hs hscard hx
    rw [(T.height_eq_zero_iff p
      ((T.ambient.closedStar p).convexHull_subset_space htp hxt) hxR).mpr hxD,
      (T.height_eq_zero_iff q
        ((T.ambient.closedStar q).convexHull_subset_space htq hxt) hxR).mpr hxD]

open Classical in
/-- Both complete closed normal halves of a triangle dual interval
are independent of its selected original vertex label. No endpoint
or zero-section point is omitted. See rigidity019, section5. -/
theorem triangle_dualBlock_halves_eq
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ((T.ambient.barycentricDualBlock s).space ∩ {x | 0 ≤ T.height p x} =
      (T.ambient.barycentricDualBlock s).space ∩ {x | 0 ≤ T.height q x}) ∧
    ((T.ambient.barycentricDualBlock s).space ∩ {x | T.height p x ≤ 0} =
      (T.ambient.barycentricDualBlock s).space ∩ {x | T.height q x ≤ 0}) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have heq := T.sign_eq_on_triangle_dualBlock p q hs hscard hps hqs
  constructor
  · ext x
    apply and_congr_right
    intro hx
    have hsign : sign (T.height p x) = sign (T.height q x) := heq hx
    change 0 ≤ T.height p x ↔ 0 ≤ T.height q x
    rw [← sign_nonneg_iff (a := T.height p x),
      ← sign_nonneg_iff (a := T.height q x), hsign]
  · ext x
    apply and_congr_right
    intro hx
    have hsign : sign (T.height p x) = sign (T.height q x) := heq hx
    change T.height p x ≤ 0 ↔ T.height q x ≤ 0
    rw [← sign_nonpos_iff (a := T.height p x),
      ← sign_nonpos_iff (a := T.height q x), hsign]

end PoincareMT.M76.OriginalProperDiskTriangulation
end
