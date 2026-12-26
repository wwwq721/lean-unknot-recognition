-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.BasisRadialProjection
section
/-!
# Radial realizations in ambient linear-map coordinates

When the source vertices form a basis of their span, their radial
realizations correspond homeomorphically to ambient linear maps with
the same column data. Prescribed vertex values are retained. This is
the coordinate part of Cairns 1940, Lemma 5.1, p. 801, preceding the
comparison with transverse kernels; see M76 derivation 25.
-/

set_option autoImplicit false

open Set

namespace AbstractSimplicialComplex

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ambient linear maps whose basis images form a faithful radial
realization. This is a coordinate model, prior to the transverse-kernel
comparison. See Cairns p. 801 and M76 derivation 25. -/
abbrev BasisRadialProjection (A : AbstractSimplicialComplex ι) (b : Module.Basis ι ℝ E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  {Q : E →L[ℝ] F // A.IsRadialEmbedding (fun i => Q (b i))}

/-- Evaluation on the source vertex basis identifies the linear-map
model with the actual radial vertex space.
See Cairns p. 801 and M76 derivation 25. -/
noncomputable def basisRadialProjectionHomeomorph (A : AbstractSimplicialComplex ι)
    (b : Module.Basis ι ℝ E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    A.BasisRadialProjection b F ≃ₜ A.RadialEmbedding F :=
  b.evaluationContinuousLinearEquiv.toHomeomorph.subtype (fun Q => by
    change A.IsRadialEmbedding (fun i => Q (b i)) ↔
      A.IsRadialEmbedding (b.evaluationContinuousLinearEquiv Q)
    have he : b.evaluationContinuousLinearEquiv Q = fun i => Q (b i) :=
      funext (b.evaluationContinuousLinearEquiv_apply Q)
    rw [he])

/-- The linear-map model with selected column values fixed.
See Cairns p. 801 and M76 derivation 25. -/
abbrev FixedBasisRadialProjection (A : AbstractSimplicialComplex ι) (b : Module.Basis ι ℝ E)
    (s : Set ι) (w : ι → F) :=
  {Q : A.BasisRadialProjection b F // EqOn (fun i => Q.val (b i)) w s}

/-- Fixed source-basis columns correspond exactly to fixed vertex
coordinates, with both subspace topologies unchanged.
See Cairns p. 801 and M76 derivation 25. -/
noncomputable def fixedBasisRadialProjectionHomeomorph (A : AbstractSimplicialComplex ι)
    (b : Module.Basis ι ℝ E) (s : Set ι) (w : ι → F) :
    A.FixedBasisRadialProjection b s w ≃ₜ A.FixedRadialEmbedding s w :=
  (basisRadialProjectionHomeomorph A b F).subtype (fun Q => by
    change EqOn (fun i => Q.val (b i)) w s ↔
      EqOn (b.evaluationContinuousLinearEquiv Q.val) w s
    have he : b.evaluationContinuousLinearEquiv Q.val = fun i => Q.val (b i) :=
      funext (b.evaluationContinuousLinearEquiv_apply Q.val)
    rw [he])

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialRealizationCones
section
/-!
# Geometric cones of labelled radial realizations

The actual geometric complexes underlying faithful radial vertex data
have conical carriers. A linear map preserving the vertex labels gives
a homeomorphism of these cones. This connects the operator coordinates
to the stars in Cairns 1940, pp. 799, 801; see M76 derivation 26.
-/

set_option autoImplicit false

open Set Geometry

namespace AbstractSimplicialComplex

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : AbstractSimplicialComplex ι}

/-- The geometric complex certified by a faithful radial realization.
Its faces are determined uniquely by the labelled data.
See Cairns p. 801 and M76 derivation 26. -/
noncomputable def RadialEmbedding.complex (v : A.RadialEmbedding E) :
    SimplicialComplex ℝ E := v.property.2.choose

/-- The realized complex has exactly the prescribed labelled faces.
See Cairns p. 801 and M76 derivation 26. -/
theorem RadialEmbedding.complex_faces (v : A.RadialEmbedding E) :
    v.complex.faces = {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v.val '' (s : Set ι)} :=
  v.property.2.choose_spec.1

/-- Position vectors on every realized face are independent.
See Cairns p. 801 and M76 derivation 26. -/
theorem RadialEmbedding.complex_linearIndependent (v : A.RadialEmbedding E) :
    ∀ s ∈ v.complex.faces, LinearIndependent ℝ ((↑) : s → E) :=
  v.property.2.choose_spec.2.1

/-- Central projection is injective on the realized link.
See Cairns p. 801 and M76 derivation 26. -/
theorem RadialEmbedding.complex_injOn_normalize (v : A.RadialEmbedding E) :
    InjOn (NormedSpace.normalize : E → E) v.complex.space :=
  v.property.2.choose_spec.2.2

/-- Face images can equivalently be expressed as finite-set images.
See Cairns p. 801 and M76 derivation 26. -/
theorem RadialEmbedding.complex_faces_image [DecidableEq E] (v : A.RadialEmbedding E) :
    v.complex.faces = (fun s : Finset ι => s.image v.val) '' A.faces := by
  rw [v.complex_faces]
  ext t
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans he.symm)⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.coe_image⟩

/-- The realized vertices are exactly the labelled vertex range.
See Cairns p. 801 and M76 derivation 26. -/
theorem RadialEmbedding.complex_vertices (v : A.RadialEmbedding E) :
    v.complex.vertices = range v.val := by
  classical
  ext y
  change {y} ∈ v.complex.faces ↔ _
  rw [v.complex_faces_image]
  constructor
  · rintro ⟨s, _, he⟩
    dsimp only at he
    have hy : y ∈ s.image v.val := by rw [he]; simp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{i}, A.singleton_mem i, by simp⟩

/-- Finite labels give a finite geometric complex.
See Cairns pp. 799, 801 and M76 derivation 26. -/
theorem RadialEmbedding.finite_complex_faces [Finite ι] (v : A.RadialEmbedding E) :
    v.complex.faces.Finite := by
  classical
  let := Fintype.ofFinite ι
  rw [v.complex_faces_image]
  exact (Set.toFinite A.faces).image _

/-- Cone the realized radial link to the origin.
See Cairns pp. 799, 801 and M76 derivation 26. -/
noncomputable def RadialEmbedding.cone (v : A.RadialEmbedding E) : SimplicialComplex ℝ E := by
  classical
  exact v.complex.coneAtZero v.complex_linearIndependent v.complex_injOn_normalize

/-- A vertex-compatible linear map restricts to a PL homeomorphism of
the two full cones. See Cairns p. 799 and M76 derivation 26. -/
theorem RadialEmbedding.exists_cone_homeomorph_of_linearMap [Finite ι]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (v : A.RadialEmbedding E) (w : A.RadialEmbedding F)
    (Q : E →L[ℝ] F) (hQ : ∀ i, Q (v.val i) = w.val i) :
    ∃ (g : F → E) (e : v.cone.space ≃ₜ w.cone.space),
      w.cone.AffineOnFaces g ∧ (∀ x : v.cone.space, (e x : F) = Q x) ∧
      (∀ y : w.cone.space, (e.symm y : E) = g y) := by
  classical
  apply v.complex.exists_cone_homeomorph_of_linear_map w.complex v.finite_complex_faces
    v.complex_linearIndependent v.complex_injOn_normalize
    w.complex_linearIndependent w.complex_injOn_normalize Q
  · intro x hx y hy he
    rw [v.complex_vertices] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [hQ, hQ] at he
    exact congrArg v.val (w.property.1 he)
  · rw [v.complex_faces_image, w.complex_faces_image, Set.image_image]
    congr 1
    funext s
    rw [Finset.image_image]
    congr 1
    exact funext hQ |>.symm

/-- A vertex-compatible linear map is injective on the full cone.
See Cairns p. 799 and M76 derivation 26. -/
theorem RadialEmbedding.injOn_cone_of_linearMap [Finite ι]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (v : A.RadialEmbedding E) (w : A.RadialEmbedding F)
    (Q : E →L[ℝ] F) (hQ : ∀ i, Q (v.val i) = w.val i) : InjOn Q v.cone.space := by
  obtain ⟨_, e, _, he, _⟩ := v.exists_cone_homeomorph_of_linearMap w Q hQ
  intro x hx y hy hxy
  have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
    Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm))
  exact congrArg Subtype.val (e.injective hexy)

/-- A source basis is a faithful radial realization of any labelled
complex on the same index type. See Cairns p. 799 and M76 derivation 26. -/
noncomputable def basisRadialEmbedding (A : AbstractSimplicialComplex ι)
    (b : Module.Basis ι ℝ E) : A.RadialEmbedding E :=
  ⟨b, A.isRadialEmbedding_of_linearIndependent b.linearIndependent⟩

/-- A point of the operator-coordinate model is geometrically
injective on the cone of the source basis realization.
See Cairns p. 799 and M76 derivation 26. -/
theorem BasisRadialProjection.injOn_basisCone [Finite ι]
    [FiniteDimensional ℝ F] {b : Module.Basis ι ℝ E}
    (Q : A.BasisRadialProjection b F) : InjOn Q.val (A.basisRadialEmbedding b).cone.space := by
  let := b.finiteDimensional_of_finite
  exact (A.basisRadialEmbedding b).injOn_cone_of_linearMap
    ⟨fun i => Q.val (b i), Q.property⟩ Q.val (fun _ => rfl)

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialConeCarriers
section
/-!
# Labelled simplices in radial cone carriers

The cone of a radial realization is the union of its labelled bounded
cone simplices, with the empty labelled face supplying the center.
See Cairns 1940, pp. 799--800, and M76 derivation 27.
-/

set_option autoImplicit false

open Set Geometry

namespace AbstractSimplicialComplex

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : AbstractSimplicialComplex ι}

/-- The cone carrier is the union of the bounded labelled simplices
obtained by adjoining zero. The extra empty label face accounts for
the center when there are no vertices. See Cairns p. 799 and
M76 derivation 27. -/
theorem RadialEmbedding.cone_space (v : A.RadialEmbedding E) :
    v.cone.space = ⋃ s ∈ insert ∅ A.faces,
      convexHull ℝ (insert 0 (v.val '' (s : Set ι))) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
    have ht' : t.Nonempty ∧ (t.erase 0 = ∅ ∨ t.erase 0 ∈ v.complex.faces) := ht
    have hsub : (t : Set E) ⊆ insert 0 (t.erase 0 : Set E) := by
      simpa only [Finset.coe_insert] using
        (show (t : Set E) ⊆ (insert 0 (t.erase 0) : Finset E) from
          Finset.insert_erase_subset _ _)
    rcases ht'.2 with he | he
    · refine mem_iUnion₂.mpr ⟨∅, mem_insert _ _, ?_⟩
      have h := convexHull_mono hsub hxt
      simpa only [he, Finset.coe_empty, Set.image_empty] using h
    · rw [v.complex_faces] at he
      obtain ⟨s, hs, hts⟩ := he
      exact mem_iUnion₂.mpr ⟨s, mem_insert_of_mem _ hs,
        convexHull_mono (hts ▸ hsub) hxt⟩
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    rcases hs with rfl | hs
    · have hx0 : x = 0 := by simpa using hxs
      subst x
      exact SimplicialComplex.vertices_subset_space
        (SimplicialComplex.zero_mem_coneAtZero_vertices
          v.complex_linearIndependent v.complex_injOn_normalize)
    · have hface : s.image v.val ∈ v.complex.faces := by
        rw [v.complex_faces_image]
        exact mem_image_of_mem _ hs
      have hcone := SimplicialComplex.insert_zero_mem_coneAtZero_faces
        v.complex_linearIndependent v.complex_injOn_normalize hface
      apply SimplicialComplex.convexHull_subset_space hcone
      simpa only [Finset.coe_insert, Finset.coe_image] using hxs

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceLinkProjection
section
/-!
# Face links and affine projections of their closed stars

An affine map collapsing a nonempty central face sends its closed
star onto the union of the cones on the mapped link faces. The
empty link is included and gives the one-point cone. See Cairns
1940, Section 4, p. 800, and M76 derivation 37.
-/

set_option autoImplicit false

open Set AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

section Algebraic

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]

/-- The link of a face contains its disjoint faces which can be
joined to the entire central face. See Cairns p. 800 and M76 derivation 37. -/
def faceLink (K : SimplicialComplex 𝕜 E) (s : Finset E) : SimplicialComplex 𝕜 E where
  faces := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
  indep ht := K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, ?_⟩
    intro u hut hu
    exact ⟨K.down_closed ht.1 hut hu, ht.2.1.mono_right hut,
      K.down_closed ht.2.2 (Finset.union_subset_union Subset.rfl hut)
        (Finset.union_nonempty.mpr (Or.inr hu))⟩
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1

/-- A face link is a subcomplex of its closed face star.
See Cairns p. 800 and M76 derivation 37. -/
theorem faceLink_le_closedFaceStar (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    K.faceLink s ≤ K.closedFaceStar s := fun _ ht => ⟨ht.1, ht.2.2⟩

/-- The link of a face of a finite complex is finite.
See Cairns p. 800 and M76 derivation 37. -/
theorem finite_faceLink_faces {K : SimplicialComplex 𝕜 E}
    (hK : K.faces.Finite) (s : Finset E) : (K.faceLink s).faces.Finite :=
  hK.subset (fun _ ht => ht.1)

/-- A link vertex is an original vertex outside the central face.
See Cairns p. 800 and M76 derivation 37. -/
theorem faceLink_vertices_subset (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    (K.faceLink s).vertices ⊆ K.vertices \ (s : Set E) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hxs
  exact Finset.disjoint_left.mp hx.2.1 hxs (Finset.mem_singleton_self x)

/-- Removing the central vertices from any closed-star face gives
either the empty face or a face of the link.
See Cairns p. 800 and M76 derivation 37. -/
theorem sdiff_mem_faceLink_or_empty (K : SimplicialComplex 𝕜 E) (s : Finset E)
    {t : Finset E} (ht : t ∈ (K.closedFaceStar s).faces) :
    t \ s ∈ insert ∅ (K.faceLink s).faces := by
  by_cases he : t \ s = ∅
  · exact Or.inl he
  · exact Or.inr ⟨K.down_closed ht.1 Finset.sdiff_subset
      (Finset.nonempty_iff_ne_empty.mpr he),
      Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx),
      by simpa only [Finset.union_sdiff_self_eq_union] using ht.2⟩

end Algebraic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq E]

private theorem image_union_of_zero_on (f : E →ᵃ[ℝ] F) {s : Finset E}
    (hs : s.Nonempty) (hf : ∀ x ∈ s, f x = 0) (t : Finset E) :
    f '' ((s ∪ t : Finset E) : Set E) = insert 0 (f '' (t : Set E)) := by
  rw [Finset.coe_union, image_union]
  have hsimage : f '' (s : Set E) = {0} := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hf x hx
    · obtain ⟨x, hx⟩ := hs
      rintro _ rfl
      exact ⟨x, hx, hf x hx⟩
  rw [hsimage, singleton_union]

/-- An affine collapse of a nonempty central face maps its actual
closed star onto the cones on the mapped link faces. The extra empty
face supplies the cone center. See Cairns p. 800 and M76 derivation 37. -/
theorem affine_image_closedFaceStar (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (f : E →ᵃ[ℝ] F)
    (hf : ∀ x ∈ s, f x = 0) :
    f '' (K.closedFaceStar s).space =
      ⋃ t ∈ insert ∅ (K.faceLink s).faces,
        convexHull ℝ (insert 0 (f '' (t : Set E))) := by
  have hsne := K.nonempty_of_mem_faces hs
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    refine mem_iUnion₂.mpr ⟨t \ s, K.sdiff_mem_faceLink_or_empty s ht, ?_⟩
    have hsub : (t : Set E) ⊆ ((s ∪ (t \ s) : Finset E) : Set E) := by
      rw [Finset.union_sdiff_self_eq_union]
      exact Finset.subset_union_right
    have hximage : f x ∈ f '' convexHull ℝ ((s ∪ (t \ s) : Finset E) : Set E) :=
      mem_image_of_mem f (convexHull_mono hsub hxt)
    rwa [f.image_convexHull, image_union_of_zero_on f hsne hf] at hximage
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    have hst : s ∪ t ∈ (K.closedFaceStar s).faces := by
      rcases ht with rfl | ht
      · change s ∪ ∅ ∈ K.faces ∧ s ∪ (s ∪ ∅) ∈ K.faces
        simpa only [Finset.union_empty, Finset.union_self] using And.intro hs hs
      · exact ⟨ht.2.2, by simpa only [← Finset.union_assoc, Finset.union_self] using ht.2.2⟩
    rw [← image_union_of_zero_on f hsne hf, ← f.image_convexHull] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact mem_image_of_mem f (convexHull_subset_space hst hx)

/-- A radial realization of the projected actual link has a cone
carrier equal to the affine image of the original closed face star.
See Cairns p. 800 and M76 derivation 37. -/
theorem affine_image_closedFaceStar_eq_radialCone (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (f : E →ᵃ[ℝ] F)
    (hf : ∀ x ∈ s, f x = 0)
    (hr : (K.faceLink s).vertexAbstractComplex.IsRadialEmbedding
      (fun v : (K.faceLink s).vertices => f v)) :
    f '' (K.closedFaceStar s).space =
      (RadialEmbedding.cone
        (⟨_, hr⟩ : (K.faceLink s).vertexAbstractComplex.RadialEmbedding F)).space := by
  rw [K.affine_image_closedFaceStar hs f hf, AbstractSimplicialComplex.RadialEmbedding.cone_space]
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    rcases ht with rfl | ht
    · exact mem_iUnion₂.mpr ⟨∅, Or.inl rfl, by simpa only [Finset.coe_empty, image_empty] using hyt⟩
    · rw [(K.faceLink s).faces_eq_vertexAbstractComplex_images] at ht
      obtain ⟨r, hr, htr⟩ := ht
      refine mem_iUnion₂.mpr ⟨r, Or.inr hr, ?_⟩
      simpa only [htr, image_image, Function.comp_def] using hyt
  · intro hy
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.mp hy
    let t := r.map (Function.Embedding.subtype (fun x => x ∈ (K.faceLink s).vertices))
    have ht : t ∈ insert ∅ (K.faceLink s).faces := by
      rcases hr with rfl | hr
      · exact Or.inl (Finset.map_empty _)
      · exact Or.inr hr
    refine mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    simpa only [t, Finset.coe_map, Function.Embedding.coe_subtype, image_image,
      Function.comp_def] using hyr

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SmallSimplicialStars
section
/-!
# Small mesh and chart-subordinate vertex stars

Every closed vertex star lies within one mesh bound of its vertex.
The Lebesgue number of a compact carrier cover therefore makes all
stars of sufficiently small subdivisions subordinate to the cover.
See Hamilton 1976, pp. 68--69 and M76 derivation 73.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A uniform simplex diameter bound places each closed vertex
star in the corresponding closed ball. See Hamilton pp. 68--69
and M76 derivation 73. -/
theorem closedFaceStar_subset_closedBall_of_diam_le (K : SimplicialComplex ℝ E)
    {δ : ℝ} (hdiam : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ δ) (p : E) :
    (K.closedFaceStar {p}).space ⊆ closedBall p δ := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have ht : insert p s ∈ K.faces := by
    simpa only [Finset.singleton_union] using hs.2
  have hxt : x ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p s)) hxs
  have hpt : p ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self p s)
  exact (dist_le_diam_of_mem
    ((insert p s).finite_toSet.isCompact_convexHull ℝ).isBounded hxt hpt).trans
    (hdiam _ ht)

/-- Every sufficiently small subdivision of a finite carrier
has its closed vertex stars subordinate to a prescribed open
carrier cover. The subdivision itself is supplied separately.
See Hamilton pp. 68--69 and M76 derivation 73. -/
theorem exists_mesh_for_subdivision_stars (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {ι : Type*} (U : ι → Set K.space)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x : K.space, ∃ i, x ∈ U i) :
    ∃ δ > 0, ∀ L : SimplicialComplex ℝ E, L.IsSubdivision K →
      (∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤ δ) →
      ∀ p : E, {p} ∈ L.faces → ∃ i, ∀ x : K.space,
        (x : E) ∈ (L.closedFaceStar {p}).space → x ∈ U i := by
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hfinite)
  obtain ⟨r, hr, hLeb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (univ : Set K.space)) hU (by
      intro x _
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨r / 2, half_pos hr, fun L hLK hdiam p hp => ?_⟩
  have hpL : p ∈ L.space := convexHull_subset_space hp (by simp)
  have hpK : p ∈ K.space := hLK.space_eq ▸ hpL
  obtain ⟨i, hi⟩ := hLeb ⟨p, hpK⟩ (mem_univ _)
  refine ⟨i, fun x hx => hi ?_⟩
  change dist (x : E) p < r
  exact (L.closedFaceStar_subset_closedBall_of_diam_le hdiam p hx).trans_lt (half_lt_self hr)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.FineSimplicialSubdivision
section
/-!
# Finite subdivisions with arbitrarily small mesh

Iterated barycentric subdivision gives an actual finite subdivision
with any prescribed positive mesh bound. Its closed vertex stars
can consequently be made subordinate to an open carrier cover.
See Hudson 1969, p. 9, Hamilton 1976, pp. 68--69, and M76
derivations 73--74.
-/

set_option autoImplicit false

open Set Metric Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repeated barycentric subdivision retains the dimension bound
and has geometric mesh decay. See Hudson p. 9 and M76 derivation 74. -/
theorem exists_subdivision_geometric_mesh (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D) (n : ℕ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤
        ((N : ℝ) / ((N : ℝ) + 1)) ^ n * D := by
  classical
  induction n with
  | zero => exact ⟨K, hfinite, IsSubdivision.refl K, hN, by simpa using hdiam⟩
  | succ n ih =>
    obtain ⟨L, hL, hLK, hLN, hLd⟩ := ih
    let : Fintype L.faces := hL.fintype
    refine ⟨L.barycentricSubdivision, L.barycentricSubdivision_finite,
      L.barycentricSubdivision_isSubdivision.trans hLK,
      L.barycentricSubdivision_card_le hLN, ?_⟩
    intro s hs
    have h := L.barycentricSubdivision_diam_le hLN (by positivity) hLd s hs
    simpa only [pow_succ, mul_assoc, mul_left_comm] using h

/-- A finite complex has a finite subdivision with arbitrarily
small mesh and the same dimension bound. See Hudson p. 9 and
M76 derivation 74. -/
theorem exists_finite_subdivision_mesh (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤ δ := by
  let D := diam K.space
  have hD : 0 ≤ D := diam_nonneg
  have hdiam (s : Finset E) (hs : s ∈ K.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ D :=
    diam_mono (K.convexHull_subset_space hs) (K.isCompact_space_of_finite hfinite).isBounded
  let q : ℝ := (N : ℝ) / ((N : ℝ) + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlim : Tendsto (fun n : ℕ => q ^ n * D) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const D
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨L, hL, hLK, hLN, hLd⟩ := K.exists_subdivision_geometric_mesh hfinite hN hD hdiam n
  exact ⟨L, hL, hLK, hLN, fun s hs => (hLd s hs).trans hn.le⟩

/-- A finite geometric carrier has a finite subdivision whose
entire closed vertex stars fit inside members of any given open
cover. See Hamilton pp. 68--69 and M76 derivations 73--74. -/
theorem exists_finite_subdivision_stars [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hfinite : K.faces.Finite)
    {ι : Type*} (U : ι → Set K.space) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : K.space, ∃ i, x ∈ U i) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      ∀ p : E, {p} ∈ L.faces → ∃ i, ∀ x : K.space,
        (x : E) ∈ (L.closedFaceStar {p}).space → x ∈ U i := by
  classical
  obtain ⟨δ, hδ, hstars⟩ := K.exists_mesh_for_subdivision_stars hfinite U hU hcover
  let N := hfinite.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hfinite.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLd⟩ := K.exists_finite_subdivision_mesh hfinite hN hδ
  exact ⟨L, hL, hLK, hstars L hLK hLd⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FiniteFaceStarNeighborhood
section
/-!
# Actual face-star neighborhoods in finite complexes

A containing face of minimum cardinality gives an open carrier
neighborhood inside its closed star. Only the complex's intersection
law is used; global vertex independence is unnecessary. See Cairns
1940, pp. 799, 804--806 and M76 derivation 66.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Every carrier point has a smallest containing face whose
closed star contains an open carrier neighborhood of the point.
The chosen face lies in every other face containing that point.
See Cairns pp. 799, 804--806 and M76 derivations 66 and 270. -/
theorem exists_minimal_faceStar_neighborhood_of_finite (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (x : K.space) :
    ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      (∀ t ∈ K.faces, (x : E) ∈ convexHull ℝ (t : Set E) → s ⊆ t) ∧
      ∃ V : Set K.space, IsOpen V ∧ x ∈ V ∧
        Subtype.val '' V ⊆ (K.closedFaceStar s).space := by
  classical
  let T := hfinite.toFinset.filter (fun s : Finset E => (x : E) ∈ convexHull ℝ (s : Set E))
  have hT : T.Nonempty := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp x.property
    exact ⟨s, Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hs, hxs⟩⟩
  obtain ⟨s, hsT, hmin⟩ := T.exists_min_image (fun t => t.card) hT
  obtain ⟨hsK', hxs⟩ := Finset.mem_filter.mp hsT
  have hsK := hfinite.mem_toFinset.mp hsK'
  have hsub : ∀ t ∈ K.faces, (x : E) ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
    intro t ht hxt
    have hxi : (x : E) ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull hsK ht ⟨hxs, hxt⟩
    have hne : (s ∩ t).Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he] at hxi
    have hiK := K.down_closed hsK Finset.inter_subset_left hne
    have hiT : s ∩ t ∈ T :=
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hiK, hxi⟩
    have he : s ∩ t = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ hiT)
    exact he ▸ Finset.inter_subset_right
  let F := hfinite.toFinset.filter (fun t => ¬s ⊆ t)
  let D := ⋃ t ∈ F, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (F.finite_toSet.isCompact_biUnion
      (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxD : (x : E) ∉ D := by
    intro hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    obtain ⟨htK, hst⟩ := Finset.mem_filter.mp ht
    exact hst (hsub t (hfinite.mem_toFinset.mp htK) hxt)
  let V : Set K.space := Subtype.val ⁻¹' Dᶜ
  refine ⟨s, hsK, hxs, hsub, V, hD.isOpen_compl.preimage continuous_subtype_val, hxD, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp y.property
  have hst : s ⊆ t := by
    by_contra h
    exact hy (mem_iUnion₂.mpr ⟨t,
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr ht, h⟩, hyt⟩)
  exact convexHull_subset_space
    (show t ∈ (K.closedFaceStar s).faces from
      ⟨ht, by simpa only [Finset.union_eq_right.mpr hst] using ht⟩) hyt

/-- Every carrier point has a containing face whose closed star
contains an open carrier neighborhood of the point. See Cairns
pp. 799, 804--806 and M76 derivation 66. -/
theorem exists_faceStar_neighborhood_of_finite (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (x : K.space) :
    ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      ∃ V : Set K.space, IsOpen V ∧ x ∈ V ∧
        Subtype.val '' V ⊆ (K.closedFaceStar s).space := by
  obtain ⟨s, hs, hxs, _, V, hV, hxV, hVstar⟩ :=
    K.exists_minimal_faceStar_neighborhood_of_finite hfinite x
  exact ⟨s, hs, hxs, V, hV, hxV, hVstar⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.EmbeddedImageIncidence
section
/-!
# Face, star and link incidence under geometric embeddings

Carrier injectivity preserves vertex unions, disjointness and
face membership. Stars and links therefore have exactly the image
face collections. See Cairns 1940, pp. 798--800, Hudson 1969,
pp. 15--17 and M76 derivation 79.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq E] [DecidableEq F] {K : SimplicialComplex ℝ E} {f : E → F}

omit [DecidableEq E] in
/-- A finite subset of the source carrier is a face exactly when
its embedded vertex image is a face. See Cairns pp. 798--800 and
M76 derivation 79. -/
theorem AffineOnFaces.image_mem_embeddedImage_iff (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : (s : Set E) ⊆ K.space) :
    s.image f ∈ (hf.embeddedImage hinj).faces ↔ s ∈ K.faces := by
  rw [hf.embeddedImage_faces hinj]
  constructor
  · rintro ⟨t, ht, he⟩
    have hset : f '' (t : Set E) = f '' (s : Set E) := by
      simpa only [Finset.coe_image] using congrArg (fun u : Finset F => (u : Set F)) he
    have hts := (hinj.image_eq_image_iff (K.subset_space ht) hs).mp hset
    exact Finset.coe_injective hts ▸ ht
  · exact fun hs => ⟨s, hs, rfl⟩

omit [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq E] in
private theorem disjoint_images_iff (hinj : InjOn f K.space) {s t : Finset E}
    (hs : (s : Set E) ⊆ K.space) (ht : (t : Set E) ⊆ K.space) :
    Disjoint (s.image f) (t.image f) ↔ Disjoint s t := by
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp h
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩) (Finset.mem_image.mpr ⟨x, hy, rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hz
    have he := hinj (hs hx) (ht hz) (hxy.trans hzy.symm)
    exact Finset.disjoint_left.mp h hx (he.symm ▸ hz)

/-- Closed-star faces correspond exactly under an embedded image.
See Cairns pp. 799--800 and M76 derivation 79. -/
theorem AffineOnFaces.embeddedImage_closedFaceStar_faces (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.embeddedImage hinj).closedFaceStar (s.image f)).faces =
      (fun t : Finset E => t.image f) '' (K.closedFaceStar s).faces := by
  ext u
  constructor
  · rintro ⟨hu, hsu⟩
    rw [hf.embeddedImage_faces hinj] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    apply (hf.image_mem_embeddedImage_iff hinj
      (show ((s ∪ t : Finset E) : Set E) ⊆ K.space by
        simpa only [Finset.coe_union] using
          union_subset (K.subset_space hs) (K.subset_space ht))).mp
    simpa only [Finset.image_union] using hsu
  · rintro ⟨t, ⟨ht, hst⟩, rfl⟩
    refine ⟨(hf.image_mem_embeddedImage_iff hinj (K.subset_space ht)).mpr ht, ?_⟩
    simpa only [Finset.image_union] using
      (hf.image_mem_embeddedImage_iff hinj (K.subset_space hst)).mpr hst

/-- Face-link faces correspond exactly under an embedded image.
See Cairns pp. 799--800 and M76 derivation 79. -/
theorem AffineOnFaces.embeddedImage_faceLink_faces (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.embeddedImage hinj).faceLink (s.image f)).faces =
      (fun t : Finset E => t.image f) '' (K.faceLink s).faces := by
  ext u
  constructor
  · rintro ⟨hu, hd, hsu⟩
    rw [hf.embeddedImage_faces hinj] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine ⟨t, ⟨ht, (disjoint_images_iff hinj (K.subset_space hs) (K.subset_space ht)).mp hd,
      ?_⟩, rfl⟩
    apply (hf.image_mem_embeddedImage_iff hinj
      (show ((s ∪ t : Finset E) : Set E) ⊆ K.space by
        simpa only [Finset.coe_union] using
          union_subset (K.subset_space hs) (K.subset_space ht))).mp
    simpa only [Finset.image_union] using hsu
  · rintro ⟨t, ⟨ht, hd, hst⟩, rfl⟩
    refine ⟨(hf.image_mem_embeddedImage_iff hinj (K.subset_space ht)).mpr ht,
      (disjoint_images_iff hinj (K.subset_space hs) (K.subset_space ht)).mpr hd, ?_⟩
    simpa only [Finset.image_union] using
      (hf.image_mem_embeddedImage_iff hinj (K.subset_space hst)).mpr hst

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.EmbeddedSubcomplexCarriers
section
/-!
# Star and link carriers under embedded images

Exact face correspondence identifies the geometric carrier and
vertex images of every source subcomplex, in particular stars
and links. See Cairns 1940, pp. 798--800 and M76 derivation 79.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inclusion of face collections gives inclusion of geometric
carriers. See Cairns pp. 798--800 and M76 derivation 79. -/
theorem space_subset_of_le {K L : SimplicialComplex ℝ E} (hKL : K ≤ L) :
    K.space ⊆ L.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  exact L.convexHull_subset_space (hKL hs) hxs

variable [FiniteDimensional ℝ E] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- Exact image faces identify both the carrier and the vertices
of an embedded subcomplex. See Cairns pp. 798--800 and
M76 derivation 79. -/
theorem AffineOnFaces.image_subcomplex_carrier_vertices (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {K₀ : SimplicialComplex ℝ E} {L₀ : SimplicialComplex ℝ F}
    (hK₀ : K₀ ≤ K)
    (hfaces : L₀.faces = (fun s : Finset E => s.image f) '' K₀.faces) :
    L₀.space = f '' K₀.space ∧ L₀.vertices = f '' K₀.vertices := by
  have hf₀ : K₀.AffineOnFaces f := fun s hs => hf s (hK₀ hs)
  have hinj₀ : InjOn f K₀.space := hinj.mono (space_subset_of_le hK₀)
  have he : L₀ = hf₀.embeddedImage hinj₀ := by
    ext s
    rw [hfaces, hf₀.embeddedImage_faces hinj₀]
  rw [he]
  exact ⟨hf₀.embeddedImage_space hinj₀, hf₀.embeddedImage_vertices hinj₀⟩

variable [DecidableEq E]

/-- The image closed star is exactly the image of the source
closed-star carrier. See Cairns pp. 799--800 and M76 derivation 79. -/
theorem AffineOnFaces.embeddedImage_closedFaceStar_space (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.embeddedImage hinj).closedFaceStar (s.image f)).space =
      f '' (K.closedFaceStar s).space :=
  (hf.image_subcomplex_carrier_vertices hinj (K.closedFaceStar_le s)
    (hf.embeddedImage_closedFaceStar_faces hinj hs)).1

/-- Face links have exactly the images of the source carriers
and source vertex sets. See Cairns pp. 799--800 and M76 derivation 79. -/
theorem AffineOnFaces.embeddedImage_faceLink_carrier_vertices (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.embeddedImage hinj).faceLink (s.image f)).space = f '' (K.faceLink s).space ∧
      ((hf.embeddedImage hinj).faceLink (s.image f)).vertices = f '' (K.faceLink s).vertices :=
  hf.image_subcomplex_carrier_vertices hinj (fun _ ht => ht.1)
    (hf.embeddedImage_faceLink_faces hinj hs)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.RelativePolyhedralNeighborhood
section
/-!
# Finite polyhedral neighborhoods relative to a closed carrier

Subdivide relative to an open carrier neighborhood and the
complement of its center. An actual containing face star then
lies in the requested neighborhood and retains a relative open
neighborhood of the center. Finite PL formulas on such patches
assemble on the exact original carrier. See Hudson 1969,
pp. 9, 12--19 and M76 derivation 270, closed polyhedral sources.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every relative open neighborhood of a point in a finite
carrier contains a finite polyhedral neighborhood relative
to that same carrier. No ambient interior at a source boundary
point is assumed. See Hudson p. 9 and M76 derivation 270. -/
theorem exists_relative_polyhedral_neighborhood
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (x : K.space) {O : Set K.space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧
      (Subtype.val : K.space → E) ⁻¹' J.space ⊆ O := by
  classical
  let U : Bool → Set K.space := fun b => if b then O else {x}ᶜ
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact isClosed_singleton.isOpen_compl
    · exact hO
  have hcover (y : K.space) : ∃ b, y ∈ U b := by
    by_cases hy : y = x
    · refine ⟨true, ?_⟩
      change y ∈ O
      rwa [hy]
    · exact ⟨false, hy⟩
  obtain ⟨L, hL, hLK, hstars⟩ := K.exists_finite_subdivision_stars hK U hU hcover
  let H : L.space ≃ₜ K.space := Homeomorph.setCongr hLK.space_eq
  let xL : L.space := H.symm x
  obtain ⟨s, hs, hxs, V, hV, hxV, hVS⟩ :=
    L.exists_faceStar_neighborhood_of_finite hL xL
  obtain ⟨p, hps⟩ := L.nonempty_of_mem_faces hs
  have hp : {p} ∈ L.faces :=
    L.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  have hSP : (L.closedFaceStar s).space ⊆ (L.closedFaceStar {p}).space :=
    space_subset_of_le (L.closedFaceStar_antitone (Finset.singleton_subset_iff.mpr hps))
  have hxS : (x : E) ∈ (L.closedFaceStar s).space :=
    hVS (mem_image_of_mem Subtype.val hxV)
  obtain ⟨b, hb⟩ := hstars p hp
  have hbtrue : b = true := by
    cases b
    · exact False.elim ((hb x (hSP hxS)) (mem_singleton x))
    · rfl
  have hSO : (Subtype.val : K.space → E) ⁻¹' (L.closedFaceStar s).space ⊆ O := by
    intro y hy
    have h := hb y (hSP hy)
    simpa only [hbtrue, U, if_true] using h
  refine ⟨L.closedFaceStar s, H '' V, finite_closedFaceStar_faces hL s,
    ?_, H.isOpenMap V hV, ⟨xL, hxV, H.apply_symm_apply x⟩, ?_, hSO⟩
  · intro y hy
    exact hLK.space_eq.subset (space_subset_of_le (L.closedFaceStar_le s) hy)
  · rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hVS (mem_image_of_mem Subtype.val hz)

/-- Finite affine patches containing relative open
neighborhoods assemble to a finite PL map on the exact
original carrier. Source patches need not be ambient open.
See Hudson pp. 12--19 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_of_relative_local
    [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F}
    (hf : ∀ x : K.space, ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧ J.AffineOnFaces f) :
    FinitePiecewiseAffineOn f K.space := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.isCompact_space_of_finite hK)
  choose J V hJ hV hxV hVJ hfJ using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  apply Geometry.finitePiecewiseAffineOn_of_finite_cover K hK
    (fun x : t => J x) (fun x => hJ x) (fun x => hfJ x)
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : K.space)))
  exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hVJ y (mem_image_of_mem Subtype.val hxy)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLCoordinates
section
/-!
# Affine coordinate changes for finite PL maps

Affine coordinate changes transport the exact finite domain
triangulation. This permits coning about arbitrary interior
points. See Hudson 1969, pp. 15--19 and M76 derivations 119--120.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {s : Set E}

/-- Affine postcomposition preserves finite PL formulas on
the same domain. See Hudson p. 15 and M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.postcomp (hf : FinitePiecewiseAffineOn f s)
    (a : F →ᴬ[ℝ] G) : FinitePiecewiseAffineOn (a ∘ f) s := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  exact ⟨K, hK, rfl, hfaces.postcomp a⟩

/-- Affine changes of source coordinates transport the domain
triangulation and preserve finite PL regularity.
See Hudson pp. 15--19 and M76 derivation 120. -/
theorem FinitePiecewiseAffineOn.precomp_affineEquiv [FiniteDimensional ℝ E]
    (hf : FinitePiecewiseAffineOn f s) (a : G ≃ᴬ[ℝ] E) :
    FinitePiecewiseAffineOn (f ∘ a) (a.symm '' s) := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  have hA := K.affineOnFaces_affine a.symm.toContinuousAffineMap
  let L := hA.embeddedImage a.symm.injective.injOn
  have hL : L.space = a.symm '' K.space := hA.embeddedImage_space _
  have ha : FinitePiecewiseAffineOn a (a.symm '' K.space) :=
    ⟨L, hA.embeddedImage_finite _ hK, hL, L.affineOnFaces_affine a.toContinuousAffineMap⟩
  exact hfaces.finitePiecewiseAffineOn hK |>.comp ha (by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx)

end Geometry

namespace Homeomorph

/-- Affine changes of both ambient coordinates preserve finite
PL homeomorphisms, with the exact transported source and target.
See Hudson pp. 15--19 and M76 derivation 120. -/
theorem IsFinitePL.affine_conjugate {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {s : Set E} {t : Set F} {e : s ≃ₜ t} (he : e.IsFinitePL)
    (a : E ≃ᴬ[ℝ] E') (b : F ≃ᴬ[ℝ] F') :
    ((a.toHomeomorph.image s).symm.trans (e.trans (b.toHomeomorph.image t))).IsFinitePL := by
  obtain ⟨f, hf, he⟩ := he
  refine ⟨b ∘ (f ∘ a.symm), (hf.precomp_affineEquiv a.symm).postcomp b.toContinuousAffineMap, ?_⟩
  intro x
  change b (e ((a.toHomeomorph.image s).symm x)) = b (f (a.symm x))
  rw [he]
  rfl

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralPLInCharts
section
/-!
# PL maps from closed polyhedral sources into actual charts

The source neighborhoods are taken in the original carrier
topology. Their finite polyhedral patches retain complete
coordinate formulas and original chart-domain bounds. Local
PL functions on the target compose with these maps, and the
retained affine projections of a graph model transfer finite
PL maps back to the actual atlas. See Hudson 1969, pp. 15--19,
Hatcher's 3-manifold notes, Theorem 3.1, p. 45 and derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace M]

/-- Local finite polyhedral source patches give actual PL
coordinate formulas in a specified target atlas. All source
neighborhoods use the relative topology of the original set,
which may include boundary points and need not be open.
See Hudson pp. 15--19 and M76 derivation 270. -/
structure PolyhedralPLInCharts (e : ι → OpenPartialHomeomorph M F)
    (f : E → M) (S : Set E) : Prop where
  continuousOn : ContinuousOn f S
  coordinates : ∀ x : S,
    ∃ (i : ι) (J : SimplicialComplex ℝ E) (V : Set S),
      J.faces.Finite ∧ J.space ⊆ S ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧ MapsTo f J.space (e i).source ∧
      FinitePiecewiseAffineOn ((e i) ∘ f) J.space

/-- A function locally PL in all target charts composes with
a chartwise PL map from a finite closed source polyhedron.
The result has one finite PL formula on the complete original
source carrier. See Hudson pp. 15--19 and derivation 270. -/
theorem PolyhedralPLInCharts.finitePiecewiseAffineOn_comp
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : ι → OpenPartialHomeomorph M F} {f : E → M}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : PolyhedralPLInCharts e f K.space) {g : M → G}
    (hg : ∀ i, LocallyPiecewiseAffineOn (g ∘ (e i).symm) (e i).target) :
    FinitePiecewiseAffineOn (g ∘ f) K.space := by
  apply K.finitePiecewiseAffineOn_of_relative_local hK
  intro x
  obtain ⟨i, J, V, _, _, hV, hxV, hVJ, hfJ, hcoords⟩ := hf.coordinates x
  have hcomp : FinitePiecewiseAffineOn ((g ∘ (e i).symm) ∘ ((e i) ∘ f)) J.space :=
    (hg i).comp_finitePiecewiseAffineOn hcoords (fun y hy => (e i).mapsTo (hfJ hy))
  have hgf : FinitePiecewiseAffineOn (g ∘ f) J.space := hcomp.congr (by
    intro y hy
    exact congrArg g ((e i).left_inv (hfJ hy)))
  obtain ⟨L, hL, hLs, hgfL⟩ := hgf
  refine ⟨L, V, hL, hV, hxV, ?_, hgfL⟩
  intro y hy
  exact hLs.symm.subset (hVJ hy)

/-- Original atlas coordinates recovered by fixed ambient
affine projections make a transported finite PL map chartwise
PL on its entire closed source. Only the retained projection
identities on actual open target neighborhoods are used.
See Hamilton 1976, p. 69, Hudson pp. 15--19 and derivation 270. -/
theorem polyhedralPLInCharts_of_affine_projections
    [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph M F) (Fmap : M → G) (C : Set M)
    (hcharts : ∀ y ∈ C, ∃ (i : ι) (W : Set M) (a : G →ᴬ[ℝ] F),
      IsOpen W ∧ y ∈ W ∧ W ⊆ (e i).source ∧ EqOn (a ∘ Fmap) (e i) W)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → M} {g : E → G} (hf : ContinuousOn f K.space)
    (hfC : MapsTo f K.space C) (hg : FinitePiecewiseAffineOn g K.space)
    (hFg : EqOn (Fmap ∘ f) g K.space) : PolyhedralPLInCharts e f K.space := by
  refine ⟨hf, ?_⟩
  intro x
  obtain ⟨i, W, a, hW, hxW, hWe, hproj⟩ := hcharts (f x) (hfC x.property)
  let O : Set K.space := (fun y => f y) ⁻¹' W
  have hO : IsOpen O := hW.preimage
    (hf.comp_continuous continuous_subtype_val (fun y => y.property))
  obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO hxW
  have hJW (y : E) (hy : y ∈ J.space) : f y ∈ W :=
    hJO (show (⟨y, hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
  refine ⟨i, J, V, hJ, hJK, hV, hxV, hVJ, fun y hy => hWe (hJW y hy), ?_⟩
  apply ((hg.postcomp a).restrict J hJ hJK).congr
  intro y hy
  change a (g y) = e i (f y)
  rw [← hFg (hJK hy)]
  exact hproj (hJW y hy)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PiecewiseAffineGroupoid
section
/-!+# The piecewise-affine coordinate groupoid

Open partial homeomorphisms with local finite simplicial formulas
in both directions form a restriction-closed structure groupoid.
This gives the coordinate meaning of Hamilton's PL structures.
See Hamilton 1976, pp. 64, 68--69, Hudson 1969, pp. 15--19 and
M76 derivation 80.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Local piecewise-affine maps satisfy the composition and
locality axioms of a pregroupoid. See Hamilton pp. 64, 68--69
and M76 derivation 80. -/
def piecewiseAffinePregroupoid : Pregroupoid E where
  property := LocallyPiecewiseAffineOn
  comp hf hg _ _ _ := hg.comp hf
  id_mem := locallyPiecewiseAffineOn_affine (ContinuousAffineMap.id ℝ E) isOpen_univ
  locality _ hf := LocallyPiecewiseAffineOn.locality fun x hx => by
    obtain ⟨V, _, hxV, hV⟩ := hf x hx
    exact ⟨V, hxV, hV⟩
  congr _ hgf hf := hf.congr (fun x hx => (hgf x hx).symm)

/-- PL coordinate changes have local finite simplicial formulas
for both the forward and inverse maps. See Hamilton pp. 64,
68--69, Hudson pp. 15--19 and M76 derivation 80. -/
def piecewiseAffineGroupoid : StructureGroupoid E :=
  (piecewiseAffinePregroupoid E).groupoid

/-- Membership exposes both directions of the PL coordinate
condition. See Hamilton p. 64 and M76 derivation 80. -/
theorem mem_piecewiseAffineGroupoid_iff (e : OpenPartialHomeomorph E E) :
    e ∈ piecewiseAffineGroupoid E ↔
      LocallyPiecewiseAffineOn e e.source ∧ LocallyPiecewiseAffineOn e.symm e.target :=
  Iff.rfl

/-- Restricting a PL coordinate change to an open source keeps
it PL. See Hamilton pp. 68--69 and M76 derivation 80. -/
instance piecewiseAffineGroupoid_closedUnderRestriction :
    ClosedUnderRestriction (piecewiseAffineGroupoid E) where
  closedUnderRestriction := by
    intro e he s _
    change LocallyPiecewiseAffineOn e e.source ∧
      LocallyPiecewiseAffineOn e.symm e.target at he
    exact ⟨he.1.mono (e.restr s).open_source (fun _ hx => hx.1),
      he.2.mono (e.restr s).open_target (fun _ hx => hx.1)⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.RadialBallQuotient
section
/-!
# The closed ball as a quotient of radial sphere coordinates

The radial map from the unit interval times the unit sphere onto
the closed unit ball collapses only the radius-zero fiber. For a
proper normed space it is a quotient map. This is the elementary
cone construction used for Cairns' core extension, p. 804; see M76
derivation 43.
-/

set_option autoImplicit false

open Set Metric unitInterval

namespace NormedSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial sphere coordinates on the closed unit ball, with
radius in the unit interval. See Cairns p. 804 and M76 derivation 43. -/
noncomputable def unitSphereRadialMap : C(I × sphere (0 : E) 1, closedBall (0 : E) 1) := by
  refine ⟨fun z => ⟨(z.1 : ℝ) • (z.2 : E), ?_⟩, ?_⟩
  · rename_i z
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg z.1.property.1,
      norm_eq_of_mem_sphere z.2, mul_one]
    exact z.1.property.2
  · fun_prop

/-- The norm of a radial point is its nonnegative radius.
See Cairns p. 804 and M76 derivation 43. -/
theorem norm_unitSphereRadialMap (z : I × sphere (0 : E) 1) :
    ‖(unitSphereRadialMap E z : E)‖ = (z.1 : ℝ) := by
  change ‖(z.1 : ℝ) • (z.2 : E)‖ = (z.1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg z.1.property.1, norm_eq_of_mem_sphere z.2, mul_one]

/-- Radial coordinates identify only equal positive-radius points
and the entire radius-zero fiber.
See Cairns p. 804 and M76 derivation 43. -/
theorem unitSphereRadialMap_eq_iff (z w : I × sphere (0 : E) 1) :
    unitSphereRadialMap E z = unitSphereRadialMap E w ↔
      z.1 = w.1 ∧ (z.1 = 0 ∨ z.2 = w.2) := by
  constructor
  · intro h
    have ht : z.1 = w.1 := Subtype.ext (by
      simpa only [norm_unitSphereRadialMap] using
        congrArg (fun x : closedBall (0 : E) 1 => ‖(x : E)‖) h)
    refine ⟨ht, ?_⟩
    by_cases hz : z.1 = 0
    · exact Or.inl hz
    · apply Or.inr
      apply Subtype.ext
      have htz : (z.1 : ℝ) ≠ 0 := fun h => hz (Subtype.ext h)
      apply smul_right_injective E htz
      have hv := congrArg Subtype.val h
      change (z.1 : ℝ) • (z.2 : E) = (w.1 : ℝ) • (w.2 : E) at hv
      rwa [← ht] at hv
  · rintro ⟨ht, hz | hu⟩
    · apply Subtype.ext
      change (z.1 : ℝ) • (z.2 : E) = (w.1 : ℝ) • (w.2 : E)
      rw [← ht, hz]
      simp
    · exact congrArg (unitSphereRadialMap E) (Prod.ext ht hu)

variable [Nontrivial E]

/-- Every point of the closed unit ball has radial sphere
coordinates, choosing any sphere point over the origin.
See Cairns p. 804 and M76 derivation 43. -/
theorem surjective_unitSphereRadialMap : Function.Surjective (unitSphereRadialMap E) := by
  intro x
  by_cases hx : (x : E) = 0
  · obtain ⟨u, hu⟩ := (sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
    refine ⟨(0, ⟨u, hu⟩), Subtype.ext ?_⟩
    change (0 : ℝ) • u = (x : E)
    rw [zero_smul, hx]
  · have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let t : I := ⟨‖(x : E)‖, norm_nonneg _, by
      simpa only [mem_closedBall, dist_zero_right] using x.property⟩
    let u : sphere (0 : E) 1 := ⟨‖(x : E)‖⁻¹ • (x : E), by
      rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    refine ⟨(t, u), Subtype.ext ?_⟩
    change ‖(x : E)‖ • (‖(x : E)‖⁻¹ • (x : E)) = (x : E)
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

variable [ProperSpace E]

/-- Compact radial sphere coordinates make the closed ball a
quotient of the interval times the sphere.
See Cairns p. 804 and M76 derivation 43. -/
theorem isQuotientMap_unitSphereRadialMap : Topology.IsQuotientMap (unitSphereRadialMap E) :=
  Topology.IsQuotientMap.of_surjective_continuous (surjective_unitSphereRadialMap E)
    (unitSphereRadialMap E).continuous

end NormedSpace
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.RadialSphereExtension
section
/-!
# Radial extensions of sphere maps and homeomorphisms

A sphere map descends through radial quotient coordinates to a
norm-preserving closed-ball map. Inverse sphere maps descend to
inverse ball maps. See Hamilton 1976, pp. 66--68 and M76 derivation 115.
-/

set_option autoImplicit false

open Set Metric unitInterval NormedSpace

namespace ContinuousMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def sphereRadialCoordinates (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    C(I × sphere (0 : E) 1, closedBall (0 : F) 1) :=
  (unitSphereRadialMap F).comp ((ContinuousMap.id I).prodMap f)

private theorem sphereRadialCoordinates_factors
    (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    Function.FactorsThrough (sphereRadialCoordinates f) (unitSphereRadialMap E) := by
  intro z w hzw
  obtain ⟨ht, hz | hu⟩ := (unitSphereRadialMap_eq_iff E z w).mp hzw
  · apply (unitSphereRadialMap_eq_iff F (z.1, f z.2) (w.1, f w.2)).mpr
    exact ⟨ht, Or.inl hz⟩
  · apply (unitSphereRadialMap_eq_iff F (z.1, f z.2) (w.1, f w.2)).mpr
    exact ⟨ht, Or.inr (congrArg f hu)⟩

variable [ProperSpace E] [Nontrivial E]

/-- Radially extend a continuous map of unit spheres over the
closed unit balls by descending the radial quotient. See M76
derivation 115 and Hamilton pp. 66--68. -/
noncomputable def radialClosedBallMap (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    C(closedBall (0 : E) 1, closedBall (0 : F) 1) :=
  (isQuotientMap_unitSphereRadialMap E).lift (sphereRadialCoordinates f)
    (sphereRadialCoordinates_factors f)

/-- Radial extension keeps the radius and applies the given
map to the sphere coordinate. See M76 derivation 115. -/
theorem radialClosedBallMap_apply_radial (f : C(sphere (0 : E) 1, sphere (0 : F) 1))
    (z : I × sphere (0 : E) 1) :
    f.radialClosedBallMap (unitSphereRadialMap E z) = unitSphereRadialMap F (z.1, f z.2) := by
  exact congrArg (fun g : C(I × sphere (0 : E) 1, closedBall (0 : F) 1) => g z)
    ((isQuotientMap_unitSphereRadialMap E).lift_comp (sphereRadialCoordinates f)
      (sphereRadialCoordinates_factors f))

/-- Radial extension preserves the norm everywhere in the
closed ball, including the origin. See M76 derivation 115. -/
theorem norm_radialClosedBallMap (f : C(sphere (0 : E) 1, sphere (0 : F) 1))
    (x : closedBall (0 : E) 1) : ‖(f.radialClosedBallMap x : F)‖ = ‖(x : E)‖ := by
  obtain ⟨z, rfl⟩ := surjective_unitSphereRadialMap E x
  rw [radialClosedBallMap_apply_radial, norm_unitSphereRadialMap, norm_unitSphereRadialMap]

/-- The closed-ball extension agrees exactly with the original
map on the included unit sphere. See M76 derivation 115. -/
theorem radialClosedBallMap_apply_sphere (f : C(sphere (0 : E) 1, sphere (0 : F) 1))
    (x : sphere (0 : E) 1) :
    f.radialClosedBallMap ⟨x, sphere_subset_closedBall x.property⟩ =
      ⟨f x, sphere_subset_closedBall (f x).property⟩ := by
  have hx : unitSphereRadialMap E (1, x) = ⟨x, sphere_subset_closedBall x.property⟩ :=
    Subtype.ext (one_smul ℝ (x : E))
  rw [← hx, radialClosedBallMap_apply_radial]
  exact Subtype.ext (one_smul ℝ (f x : F))

end ContinuousMap

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [Nontrivial F]

/-- A homeomorphism of unit spheres extends radially to a
homeomorphism of closed unit balls. See Hamilton pp. 66--68
and M76 derivation 115. -/
noncomputable def radialClosedBallExtension (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1 where
  toFun := (e : C(sphere (0 : E) 1, sphere (0 : F) 1)).radialClosedBallMap
  invFun := (e.symm : C(sphere (0 : F) 1, sphere (0 : E) 1)).radialClosedBallMap
  left_inv x := by
    obtain ⟨z, rfl⟩ := surjective_unitSphereRadialMap E x
    simp only [ContinuousMap.radialClosedBallMap_apply_radial]
    change unitSphereRadialMap E (z.1, e.symm (e z.2)) = unitSphereRadialMap E (z.1, z.2)
    rw [e.symm_apply_apply]
  right_inv y := by
    obtain ⟨z, rfl⟩ := surjective_unitSphereRadialMap F y
    simp only [ContinuousMap.radialClosedBallMap_apply_radial]
    change unitSphereRadialMap F (z.1, e (e.symm z.2)) = unitSphereRadialMap F (z.1, z.2)
    rw [e.apply_symm_apply]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- The radial homeomorphism extends the prescribed boundary
homeomorphism exactly. See M76 derivation 115. -/
theorem radialClosedBallExtension_apply_sphere
    (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : sphere (0 : E) 1) :
    e.radialClosedBallExtension ⟨x, sphere_subset_closedBall x.property⟩ =
      ⟨e x, sphere_subset_closedBall (e x).property⟩ :=
  ContinuousMap.radialClosedBallMap_apply_sphere _ x

/-- The radial homeomorphism preserves each point's distance
from the center. See M76 derivation 115. -/
theorem norm_radialClosedBallExtension
    (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : closedBall (0 : E) 1) :
    ‖(e.radialClosedBallExtension x : F)‖ = ‖(x : E)‖ :=
  ContinuousMap.norm_radialClosedBallMap _ x

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BallModelBoundaryExtension
section
/-!
# Extending boundary maps through compatible ball models

Given ball and sphere models with commuting boundary inclusions,
any homeomorphism of the boundaries extends across the carriers.
This normalizes the recursive disk fillings of Erickson pp. 8--10;
see the Alexander construction in Hamilton pp. 66--68 and M76
derivation 115.
-/

set_option autoImplicit false

open Set Metric

namespace Homeomorph

/-- Ball models with compatible sphere restrictions extend every
prescribed boundary homeomorphism. The boundary inclusions are
explicit and agreement is exact. See M76 derivation 115. -/
theorem exists_extension_of_unitBall_models
    {E F X Y A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [Nontrivial F]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B]
    (iA : A → X) (iB : B → Y)
    (hX : X ≃ₜ closedBall (0 : E) 1) (hY : Y ≃ₜ closedBall (0 : F) 1)
    (hA : A ≃ₜ sphere (0 : E) 1) (hB : B ≃ₜ sphere (0 : F) 1)
    (hXA : ∀ a, hX (iA a) = ⟨hA a, sphere_subset_closedBall (hA a).property⟩)
    (hYB : ∀ b, hY (iB b) = ⟨hB b, sphere_subset_closedBall (hB b).property⟩)
    (e : A ≃ₜ B) : ∃ f : X ≃ₜ Y, ∀ a, f (iA a) = iB (e a) := by
  let es := hA.symm.trans (e.trans hB)
  let f := hX.trans (es.radialClosedBallExtension.trans hY.symm)
  refine ⟨f, ?_⟩
  intro a
  apply hY.injective
  change hY (hY.symm (es.radialClosedBallExtension (hX (iA a)))) = hY (iB (e a))
  rw [hY.apply_symm_apply, hXA, hYB, radialClosedBallExtension_apply_sphere]
  apply Subtype.ext
  change (hB (e (hA.symm (hA a))) : F) = (hB (e a) : F)
  rw [hA.symm_apply_apply]

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexBoundaryExtension
section
/-!
# Prescribed boundary homeomorphisms of convex bodies extend

Gauge-rescaling models identify both a compact convex body and its
frontier with the unit ball and sphere. Radial extension conjugated
through these models retains the prescribed boundary map exactly.
See Hamilton pp. 66--68, Erickson pp. 8--10 and M76 derivation 115.
-/

set_option autoImplicit false

open Set Metric

/-- A compact convex body with nonempty interior has compatible
closed-ball and sphere models, respecting its boundary inclusion.
See M76 derivation 115. -/
theorem IsCompact.exists_compatible_unitBall_models {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : IsCompact s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty) :
    ∃ (h : s ≃ₜ closedBall (0 : E) 1) (hb : frontier s ≃ₜ sphere (0 : E) 1),
      ∀ x : frontier s, h ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨hb x, sphere_subset_closedBall (hb x).property⟩ := by
  obtain ⟨e, _, he, hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcv hne hs.isBounded
  rw [hs.isClosed.closure_eq] at he
  let h := (e.image s).trans (Homeomorph.setCongr he)
  let hb := (e.image (frontier s)).trans (Homeomorph.setCongr hfront)
  refine ⟨h, hb, ?_⟩
  intro x
  apply Subtype.ext
  rfl

/-- Any homeomorphism of the frontiers of two compact convex
bodies with nonempty interiors extends over the bodies. Properness
is used for radial quotient coordinates. See M76 derivation 115. -/
theorem Homeomorph.exists_convex_body_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [Nontrivial F]
    {s : Set E} {t : Set F} (hs : IsCompact s) (ht : IsCompact t)
    (hscv : Convex ℝ s) (htcv : Convex ℝ t)
    (hsne : (interior s).Nonempty) (htne : (interior t).Nonempty)
    (e : frontier s ≃ₜ frontier t) :
    ∃ f : s ≃ₜ t, ∀ x : frontier s,
      f ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨e x, ht.isClosed.frontier_subset (e x).property⟩ := by
  obtain ⟨hX, hA, hXA⟩ := hs.exists_compatible_unitBall_models hscv hsne
  obtain ⟨hY, hB, hYB⟩ := ht.exists_compatible_unitBall_models htcv htne
  exact Homeomorph.exists_extension_of_unitBall_models
    (fun x => ⟨x, hs.isClosed.frontier_subset x.property⟩)
    (fun y => ⟨y, ht.isClosed.frontier_subset y.property⟩) hX hY hA hB hXA hYB e
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.UnitBallPairs
section
/-!
# Ball models retaining an explicit boundary subset

Ball pairs record exact sphere membership, allow restriction to
their boundaries and extend prescribed boundary homeomorphisms.
This packages the diagonal-gluing invariant for polygon disks in
Erickson pp. 8--10. See M76 derivation 118 and Hamilton pp. 66--68.
-/

set_option autoImplicit false

open Set Metric

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {s b : Set X} {t c : Set Y}

/-- Restrict a carrier homeomorphism to two corresponding
subsets, retaining their ambient subspace topologies.
See M76 derivation 118. -/
def restrictSubsets (e : s ≃ₜ t) (hb : b ⊆ s) (hc : c ⊆ t)
    (he : ∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ c) : b ≃ₜ c where
  toFun x := ⟨e ⟨x, hb x.property⟩, (he ⟨x, hb x.property⟩).mp x.property⟩
  invFun y := ⟨e.symm ⟨y, hc y.property⟩,
    (he (e.symm ⟨y, hc y.property⟩)).mpr (by simp)⟩
  left_inv x := Subtype.ext (congrArg (fun z : s => (z : X)) (e.symm_apply_apply _))
  right_inv y := Subtype.ext (congrArg (fun z : t => (z : Y)) (e.apply_symm_apply _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Agreement with a surjective boundary map forces exact
boundary membership under an injective carrier map.
See M76 derivation 118. -/
theorem mem_subset_iff_of_extension (e : s ≃ₜ t) (eb : b ≃ₜ c)
    (hb : b ⊆ s) (hc : c ⊆ t)
    (he : ∀ x : b, e ⟨x, hb x.property⟩ = ⟨eb x, hc (eb x).property⟩)
    (x : s) : (x : X) ∈ b ↔ (e x : Y) ∈ c := by
  constructor
  · intro hx
    have h := congrArg (fun z : t => (z : Y)) (he ⟨x, hx⟩)
    exact h.symm ▸ (eb ⟨x, hx⟩).property
  · intro hx
    let y : b := eb.symm ⟨e x, hx⟩
    have hy : e ⟨y, hb y.property⟩ = e x := by
      rw [he]
      apply Subtype.ext
      exact congrArg (fun z : c => (z : Y)) (eb.apply_symm_apply ⟨e x, hx⟩)
    have hv := congrArg (fun z : s => (z : X)) (e.injective hy)
    exact hv ▸ y.property

end Homeomorph

namespace Set

variable (E : Type*) [NormedAddCommGroup E]
  {X : Type*} [TopologicalSpace X]

/-- A subset pair is modeled on a closed unit ball together
with its unit sphere. The explicit boundary is contained in
the carrier and corresponds to the sphere in both directions.
See M76 derivation 118. -/
def IsUnitBallPair (s b : Set X) : Prop :=
  b ⊆ s ∧ ∃ e : s ≃ₜ closedBall (0 : E) 1,
    ∀ x : s, (x : X) ∈ b ↔ (e x : E) ∈ sphere (0 : E) 1

variable {E}

/-- A homeomorphism identifying explicit boundaries transports
a ball-pair model. See M76 derivation 118. -/
theorem IsUnitBallPair.of_homeomorph {Y : Type*} [TopologicalSpace Y]
    {s b : Set X} {t c : Set Y} (ht : IsUnitBallPair E t c)
    (hb : b ⊆ s) (H : s ≃ₜ t)
    (hH : ∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ c) : IsUnitBallPair E s b := by
  obtain ⟨_, e, he⟩ := ht
  exact ⟨hb, H.trans e, fun x => (hH x).trans (he (H x))⟩

/-- Compact convex bodies with nonempty interior have ball
models identifying their exact ambient frontiers.
See M76 derivation 118. -/
theorem isUnitBallPair_of_compact_convex [NormedSpace ℝ E] {s : Set E}
    (hs : IsCompact s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty) :
    IsUnitBallPair E s (frontier s) := by
  obtain ⟨e, eb, he⟩ := hs.exists_compatible_unitBall_models hcv hne
  exact ⟨hs.isClosed.frontier_subset, e, fun x =>
    e.mem_subset_iff_of_extension eb hs.isClosed.frontier_subset sphere_subset_closedBall he x⟩

/-- Every boundary homeomorphism between ball pairs extends
over their carriers. The exact boundary restriction and the
two-way membership invariant are retained. See derivation 118. -/
theorem IsUnitBallPair.exists_extension [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [Nontrivial F]
    [TopologicalSpace Y] {s b : Set X} {t c : Set Y}
    (hs : IsUnitBallPair E s b) (ht : IsUnitBallPair F t c) (eb : b ≃ₜ c) :
    ∃ e : s ≃ₜ t,
      (∀ x : b, e ⟨x, hs.1 x.property⟩ = ⟨eb x, ht.1 (eb x).property⟩) ∧
      (∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ c) := by
  obtain ⟨hb, hX, hXb⟩ := hs
  obtain ⟨hc, hY, hYc⟩ := ht
  let hA := hX.restrictSubsets hb sphere_subset_closedBall hXb
  let hB := hY.restrictSubsets hc sphere_subset_closedBall hYc
  obtain ⟨e, he⟩ := Homeomorph.exists_extension_of_unitBall_models
    (fun x : b => (⟨x, hb x.property⟩ : s))
    (fun y : c => (⟨y, hc y.property⟩ : t)) hX hY hA hB
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) eb
  exact ⟨e, he, e.mem_subset_iff_of_extension eb hb hc he⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonGeometricInputs
section
/-!
# Concrete geometric inputs to Hamilton's lower handles

These definitions retain actual charts, boundary sets, sphere and ball
maps, and the compact-set quantifiers in the end condition. They assert
no existence theorem and no reduction to overlap straightening. Brown's
conclusion is deliberately topological; Wall's conclusion is a marked
PL compact core with one new sphere. See Hamilton 1976, pp. 64--67 and
M76 derivations 318--320.
-/

set_option autoImplicit false

universe u v

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- A closed domain in an actual compatible ambient PL atlas, with
compatible full halfspace charts along its whole ambient frontier.
The slope-one witness excludes a degenerate affine halfspace.
See Hamilton Lemma 2 and M76 derivation 320. -/
structure PLDomain (e : ι → OpenPartialHomeomorph X V3) (R : Set X) : Prop where
  cover : ∀ x : X, ∃ i, x ∈ (e i).source
  compatible : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3
  closed : IsClosed R
  halfspace : ∀ x ∈ frontier R,
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : OpenPartialHomeomorph X V3),
      ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)

/-- An actual embedded PL sphere in the specified ambient chart family.
The complete cube-sphere parametrisation agrees with the map carrying
the local finite polyhedral coordinate certificates. See derivation 320. -/
structure ChartwisePLSphere (e : ι → OpenPartialHomeomorph X V3) (S : Set X) where
  parametrization : sphere (0 : V3) 1 ≃ₜ S
  map : V3 → X
  map_eq : ∀ x : sphere (0 : V3) 1, map x = (parametrization x : X)
  piecewiseAffine : PolyhedralPLInCharts e map (sphere (0 : V3) 1)

/-- A PL parametrised ball with its exact specified boundary. The
homeomorphism and chartwise finite PL map have identical values on the
whole closed cube, and boundary membership is retained both ways.
See Hamilton pp. 66--67 and M76 derivation 320. -/
structure ChartwisePLBall (e : ι → OpenPartialHomeomorph X V3) (D S : Set X) where
  boundary_subset : S ⊆ D
  parametrization : closedBall (0 : V3) 1 ≃ₜ D
  map : V3 → X
  map_eq : ∀ x : closedBall (0 : V3) 1, map x = (parametrization x : X)
  piecewiseAffine : PolyhedralPLInCharts e map (closedBall (0 : V3) 1)
  boundary_eq : ∀ x : closedBall (0 : V3) 1,
    (parametrization x : X) ∈ S ↔ (x : V3) ∈ sphere (0 : V3) 1

/-- Topological local flatness of an actual sphere in standard R^3.
The flattening charts are topological pair charts; they have no PL
regularity assumption. See Brown's input in Hamilton p. 66 and
M76 derivation 320. -/
structure LocallyFlatTopologicalSphere (S : Set V3) where
  parametrization : sphere (0 : V3) 1 ≃ₜ S
  flatten : ∀ x ∈ S, ∃ B : OpenPartialHomeomorph V3 V3,
    x ∈ B.source ∧ ∀ y ∈ B.source, y ∈ S ↔ B y 0 = 0

/-- Brown's geometric sphere-ball input in standard R^3. Its ball-pair
conclusion is topological, with the full original sphere as boundary;
it makes no claim of PL regularity of the ball map. See Hamilton p. 66
and M76 derivation 320. -/
def HasBrownLocallyFlatSphereBalls : Prop :=
  ∀ S : Set V3, Nonempty (LocallyFlatTopologicalSphere S) →
    ∃ D : Set V3, IsCompact D ∧ frontier D = S ∧ IsUnitBallPair V3 D S

/-- A cofinal compact-neighborhood formulation of one simply connected
end. Loops outside the larger compact set contract outside the original
one; the larger compact complement is connected and nonempty. No
complement is assumed itself simply connected. See Hamilton Lemma 2
and the concrete end discussion in M76 derivations 318 and 320. -/
def HasOneSimplyConnectedEnd (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ C : Set Y, IsCompact C →
    ∃ D : Set Y, IsCompact D ∧ C ⊆ interior D ∧ IsConnected Dᶜ ∧
      ∀ (x : Y) (p : Path x x), (∀ t, p t ∉ D) →
        ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ C

/-- Wall's compact-core input for connected domains of this actual
ambient PL atlas. The old boundary is the ambient frontier of R.
The new sphere is disjoint from it; only that sphere is the relative
frontier of K in R. The original compact set and complete old boundary
remain in the relative interior. This is an input, not an existence
proof. See Hamilton Lemma 2 and M76 derivations 318--320. -/
def HasWallCompactCore [T2Space X] [ParacompactSpace X]
    (e : ι → OpenPartialHomeomorph X V3) : Prop :=
  ∀ R : Set X, PLDomain e R → IsConnected R → IsCompact (frontier R) →
    HasOneSimplyConnectedEnd R →
      ∀ A : Set X, IsCompact A → A ⊆ R →
        ∃ K S : Set X, IsCompact K ∧ K ⊆ R ∧ PLDomain e K ∧
          S ⊆ interior R ∧ Nonempty (ChartwisePLSphere e S) ∧
          Disjoint (frontier R) S ∧ frontier K = frontier R ∪ S ∧
          (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
            interior ((Subtype.val : R → X) ⁻¹' K) ∧
          frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' S

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.SquareRimLoop
section
/-!
# The literal once-around loop of the closed square's entire rim

Four straight edges, in their original coordinates, define the fixed
loop used by the marked-boundary PL loop theorem. See Dehn derivation
020 and Hatcher, Notes on Basic 3-Manifold Topology, pp. 45--48.
-/

set_option autoImplicit false

open Set Metric
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- The four literal corners in cyclic order. See Dehn derivation 020. -/
def squareRimVertex (i : Fin 4) : Q :=
  ⟨![![-1, -1], ![1, -1], ![1, 1], ![-1, 1]] i, by
    apply mem_sphere_zero_iff_norm.mpr
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro j
      fin_cases i <;> fin_cases j <;> norm_num
    · have h := norm_le_pi_norm
        (![![-1, -1], ![1, -1], ![1, 1], ![-1, 1]] i : V2) 0
      fin_cases i <;> simpa using h⟩

/-- The fixed original rim basepoint is the corner (-1,-1).
See Dehn derivation 020. -/
def squareRimBase : Q := squareRimVertex 0

private theorem segment_mem_squareRim (a b : Q) (k : Fin 2)
    (hfixed : a.val k = b.val k) (hunit : ‖a.val k‖ = 1)
    (t : unitInterval) : Path.segment a.val b.val t ∈ Q := by
  have hsegment : Path.segment a.val b.val t ∈ segment ℝ a.val b.val := by
    rw [← Path.range_segment]
    exact mem_range_self t
  have hball := (convex_closedBall (0 : V2) 1).segment_subset
    (sphere_subset_closedBall a.property) (sphere_subset_closedBall b.property) hsegment
  have hle : ‖Path.segment a.val b.val t‖ ≤ 1 := mem_closedBall_zero_iff.mp hball
  have hcoordinate : Path.segment a.val b.val t k = a.val k := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfixed]
    ring
  have hge := norm_le_pi_norm (Path.segment a.val b.val t) k
  rw [hcoordinate, hunit] at hge
  exact mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)

private noncomputable def squareRimSegment (a b : Q) (k : Fin 2)
    (hfixed : a.val k = b.val k) (hunit : ‖a.val k‖ = 1) : Path a b where
  toFun t := ⟨Path.segment a.val b.val t, segment_mem_squareRim a b k hfixed hunit t⟩
  continuous_toFun := (Path.segment a.val b.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a.val b.val).source
  target' := Subtype.ext (Path.segment a.val b.val).target

/-- Each actual edge joins successive literal corners and stays on
the whole unit-square rim. See Dehn derivation 020. -/
noncomputable def squareRimEdge (i : Fin 4) :
    Path (squareRimVertex i) (squareRimVertex (i + 1)) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact squareRimSegment _ _ 1 (by rfl) (by norm_num [squareRimVertex])
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact squareRimSegment _ _ 0 (by rfl) (by norm_num [squareRimVertex])
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact squareRimSegment _ _ 1 (by rfl) (by change ‖(1 : ℝ)‖ = 1; norm_num)
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) i
        exact squareRimSegment _ _ 0 (by rfl) (by change ‖(-1 : ℝ)‖ = 1; norm_num)

/-- The balanced concatenation traverses the four original edges
once, in order, on the four quarter intervals. See Dehn derivation 020. -/
noncomputable def squareRimLoop : Path squareRimBase squareRimBase :=
  ((squareRimEdge 0).trans (squareRimEdge 1)).trans
    ((squareRimEdge 2).trans (squareRimEdge 3))

end PoincareMT.M76.Dehn
end
