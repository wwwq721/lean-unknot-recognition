-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Polygon.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.OrderClosed
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineLevelSubcomplex
section
/-!
# Zero-level subcomplexes

Faces in an affine zero set form a subcomplex. For an aligned
complex, its carrier is exactly the intersection with that
level. See Alexander 1924, p. 6, Hudson 1969, pp. 12--14 and
M76 derivation 91.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subcomplex of faces lying in an affine zero set.
See Hudson pp. 12--14 and M76 derivation 91. -/
def affineZeroSubcomplex (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) :
    SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∀ x ∈ s, A x = 0}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun x hx => hs.2 x (hts hx)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- The zero-level subcomplex is finite whenever the parent
complex is finite. See M76 derivation 91. -/
theorem affineZeroSubcomplex_finite (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) :
    (K.affineZeroSubcomplex A).faces.Finite := hK.subset (fun _ hs => hs.1)

/-- An aligned complex meets its affine zero level precisely
in the carrier of the zero-level faces. See Alexander p. 6,
Hudson pp. 12--14 and M76 derivation 91. -/
theorem affineZeroSubcomplex_space (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hA : K.RespectsAffineHyperplane A) :
    (K.affineZeroSubcomplex A).space = K.space ∩ {x | A x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine ⟨mem_space_iff.mpr ⟨s, hs.1, hxs⟩, ?_⟩
    exact (AffineMap.eqOn_affineSpan
      (f := A) (g := AffineMap.const ℝ E 0) (fun v hv => hs.2 v hv))
      (convexHull_subset_affineSpan _ hxs)
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    let t := s.filter (fun v => A v = 0)
    have hxt : x ∈ convexHull ℝ (t : Set E) := by
      have ht : (t : Set E) = (s : Set E) ∩ {v | A v = 0} := by
        ext v
        simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      rw [ht]
      rcases hA s hs with hneg | hpos
      · have h := s.mem_convexHull_zero_vertices (-A)
          (fun v hv => neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv))) hxs
          (by change -A x = 0; rw [hAx, neg_zero])
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using h
      · exact s.mem_convexHull_zero_vertices A
          (fun v hv => hpos v (subset_convexHull ℝ _ hv)) hxs hAx
    have htne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    exact mem_space_iff.mpr ⟨t,
      ⟨K.down_closed hs (Finset.filter_subset _ _) htne,
        fun v hv => (Finset.mem_filter.mp hv).2⟩, hxt⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FullSubcomplexAffineCutDeformation
section
/-!

# The same full-subcomplex deformation preserves an affine cut

An aligned affine halfspace and its complete zero face are
actual subcomplex carriers. The existing deformation preserves
both for every intermediate positive level and every time.
The scalar and the homotopy are unchanged. See Hatcher,
Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

open scoped Classical in
/-- A full-subcomplex mass scalar has complete positive
superlevel deformations preserving both an aligned affine
nonnegative region and its entire zero set, with the exact
scalar evolution at every time. All scalar
choices precede the later level. See Hatcher Theorem 3.1,
pp. 45--46 and M76 derivation 270. -/
theorem exists_full_subcomplex_affine_cut_deformation_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces)
    (ell : E →ᵃ[ℝ] ℝ) (halign : K.RespectsAffineHyperplane ell) :
    ∃ w : E → ℝ, K.AffineOnFaces w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
          (∀ x : N, H (0, x) = (x : E)) ∧
          (∀ x : N, H (1, x) ∈ L.space) ∧
          (∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E)) ∧
          (∀ (t : I) (x : N), 0 ≤ ell x → 0 ≤ ell (H (t, x))) ∧
          (∀ (t : I) (x : N), ell x = 0 → ell (H (t, x)) = 0) ∧
          ∀ (t : I) (x : N), w (H (t, x)) =
            (1 - (t : ℝ)) * w x + (t : ℝ) := by
  classical
  have hneg : K.RespectsAffineHyperplane (-ell) := by
    intro s hs
    rcases halign s hs with h | h
    · right
      intro x hx
      exact neg_nonneg.mpr (h x hx)
    · left
      intro x hx
      exact neg_nonpos.mpr (h x hx)
  let B := K.affineHalfspaceSubcomplex {-ell}
  let Z := K.affineZeroSubcomplex ell
  have hBK : B ≤ K := fun _ hs => hs.1
  have hZK : Z ≤ K := fun _ hs => hs.1
  have hBs : B.space = K.space ∩ {x | 0 ≤ ell x} := by
    change (K.affineHalfspaceSubcomplex {-ell}).space = _
    rw [K.affineHalfspaceSubcomplex_space {-ell}
      (by intro a ha; simpa only [Finset.mem_singleton.mp ha] using hneg)]
    simp only [Finset.mem_singleton, forall_eq, AffineMap.coe_neg, Pi.neg_apply, neg_nonpos]
  have hZs : Z.space = K.space ∩ {x | ell x = 0} :=
    K.affineZeroSubcomplex_space ell halign
  obtain ⟨w, hw, hwv, hwL, hdeform⟩ :=
    K.exists_full_subcomplex_superlevel_deformation_preserving_subcomplexes_mass L hK hLK hfull
  refine ⟨w, hw, hwv, hwL, ?_⟩
  intro c hc hc1
  obtain ⟨_, _, _, _, _, _, H, hHN, hH0, hH1, hfix, hpreserve, hmass⟩ := hdeform c hc hc1
  refine ⟨H, hHN, hH0, hH1, hfix, ?_, ?_, hmass⟩
  · intro t x hx
    have hxB : (x : E) ∈ B.space := hBs.symm ▸ ⟨x.property.1, hx⟩
    have hHB := hpreserve B hBK t x hxB
    rw [hBs] at hHB
    exact hHB.2
  · intro t x hx
    have hxZ : (x : E) ∈ Z.space := hZs.symm ▸ ⟨x.property.1, hx⟩
    have hHZ := hpreserve Z hZK t x hxZ
    rw [hZs] at hHZ
    exact hHZ.2

open scoped Classical in
/-- The full-subcomplex deformation preserves the same
aligned affine cut and complete zero set. This is the
original interface without the additional mass identity.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_full_subcomplex_affine_cut_deformation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces)
    (ell : E →ᵃ[ℝ] ℝ) (halign : K.RespectsAffineHyperplane ell) :
    ∃ w : E → ℝ, K.AffineOnFaces w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
          (∀ x : N, H (0, x) = (x : E)) ∧
          (∀ x : N, H (1, x) ∈ L.space) ∧
          (∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E)) ∧
          (∀ (t : I) (x : N), 0 ≤ ell x → 0 ≤ ell (H (t, x))) ∧
          ∀ (t : I) (x : N), ell x = 0 → ell (H (t, x)) = 0 := by
  obtain ⟨w, hw, hwv, hwL, hdeform⟩ :=
    K.exists_full_subcomplex_affine_cut_deformation_mass L hK hLK hfull ell halign
  refine ⟨w, hw, hwv, hwL, ?_⟩
  intro c hc hc1
  obtain ⟨H, hHN, hH0, hH1, hfix, hpos, hzero, _⟩ := hdeform c hc hc1
  exact ⟨H, hHN, hH0, hH1, hfix, hpos, hzero⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.LocallyFinitePolyhedralPatches
section
/-!+# Finite local patches in geometric complexes

A neighborhood meeting only finitely many closed faces supplies
a finite subcomplex around a carrier-interior point. Face-affine
maps on such complexes satisfy the local PL coordinate property.
See Hudson 1969, pp. 3--5, 15--19, Hamilton 1976, pp. 68--69
and M76 derivation 83.
-/

set_option autoImplicit false

open Set Topology

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A carrier-interior point with only finitely many incident
faces in a neighborhood has a finite subcomplex neighborhood.
See Hudson pp. 3--5, Hamilton pp. 68--69 and M76 derivation 83. -/
theorem exists_finite_subcomplex_neighborhood (K : SimplicialComplex ℝ E)
    {x : E} (hx : x ∈ interior K.space)
    (hlocal : ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L ≤ K ∧ x ∈ interior L.space := by
  obtain ⟨U, hxU, hfinite⟩ := hlocal
  let A : Set (Finset E) :=
    Subtype.val '' {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}
  have hA : A.Finite := hfinite.image _
  have hAK : A ⊆ K.faces := by
    rintro _ ⟨s, _, rfl⟩
    exact s.property
  have hind (s : Finset E) (hs : s ∈ A) := K.indep (hAK hs)
  have hinter (s : Finset E) (hs : s ∈ A) (t : Finset E) (ht : t ∈ A) :=
    K.inter_subset_convexHull (hAK hs) (hAK ht)
  let L := ofGenerators A hind hinter
  have hLK : L ≤ K := by
    rintro s ⟨hs, t, ht, hst⟩
    exact K.down_closed (hAK ht) hst hs
  refine ⟨L, finite_ofGenerators_faces hA hind hinter, hLK, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hx) hxU)
  rintro y ⟨hyK, hyU⟩
  obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hyK
  have hsA : s ∈ A := ⟨⟨s, hs⟩, ⟨y, hys, hyU⟩, rfl⟩
  exact L.convexHull_subset_space
    ⟨K.nonempty_of_mem_faces hs, s, hsA, Finset.Subset.refl s⟩ hys

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {f : E → F}

/-- Local finiteness at carrier-interior points is enough for
a face-affine map to be locally PL on that interior. Accumulation
outside the carrier is allowed. See Hudson pp. 15--19 and
M76 derivation 83. -/
theorem AffineOnFaces.locallyPiecewiseAffineOn_of_local_faces
    (hf : K.AffineOnFaces f)
    (hlocal : ∀ x ∈ interior K.space, ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    LocallyPiecewiseAffineOn f (interior K.space) := by
  intro x hx
  obtain ⟨L, hL, hLK, hxL⟩ := K.exists_finite_subcomplex_neighborhood hx (hlocal x hx)
  have hfL : L.AffineOnFaces f := fun s hs => hf s (hLK hs)
  obtain ⟨R, hR, hxR, hRK, hfR⟩ := hfL.exists_finite_neighborhood hL
    isCompact_singleton isOpen_interior (singleton_subset_iff.mpr ⟨hxL, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRK hy).2, hfR⟩

/-- Affine formulas on an ambient locally finite complex give
the standard local PL map property on its carrier interior.
See Hudson pp. 15--19 and M76 derivation 83. -/
theorem AffineOnFaces.locallyPiecewiseAffineOn_of_locallyFinite
    (hf : K.AffineOnFaces f)
    (hlocal : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E))) :
    LocallyPiecewiseAffineOn f (interior K.space) :=
  hf.locallyPiecewiseAffineOn_of_local_faces fun x _ => hlocal x

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.FinitePLNeighborhoodExtension
section
/-!

# Extending finite PL maps to actual open neighborhoods

Compose a finite PL map with an actual finite polyhedral
neighborhood retraction. The result agrees on the entire
original carrier and is locally PL on an ambient open
neighborhood. See Hudson 1969, pp. 15--19, Hatcher,
Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every finite PL map extends, with exactly its original
values, to a locally PL map on an actual ambient open
neighborhood of its complete carrier. The original carrier
may have empty ambient interior. See Hudson pp. 15--19 and
M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.exists_locallyPiecewiseAffine_extension
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S) :
    ∃ (g : E → F) (U : Set E), IsOpen U ∧ S ⊆ U ∧
      LocallyPiecewiseAffineOn g U ∧ EqOn g f S := by
  classical
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  obtain ⟨N, r, hN, hKN, _, hr, hrK, hrfix⟩ :=
    K.exists_finitePL_neighborhood_retraction hK isOpen_univ (subset_univ _)
  let g := f ∘ r
  have hg : FinitePiecewiseAffineOn g N.space :=
    (hfK.finitePiecewiseAffineOn hK).comp (hr.finitePiecewiseAffineOn hN) hrK
  obtain ⟨R, hR, hRN, hgR⟩ := hg
  let : Fintype R.faces := hR.fintype
  have hlocal : LocallyPiecewiseAffineOn g (interior R.space) :=
    hgR.locallyPiecewiseAffineOn_of_locallyFinite
      (locallyFinite_of_finite (fun s : R.faces => convexHull ℝ (s.val : Set E)))
  refine ⟨g, interior R.space, isOpen_interior, ?_, hlocal, ?_⟩
  · rwa [hRN]
  · intro x hx
    change f (r x) = f x
    rw [hrfix hx]
    rfl

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.SupportedPolyhedralPLPullback
section
/-!

# Supported finite-polyhedron formulas in original PL charts

A finite PL formula pulled back from graph coordinates,
supported in a compact subset of the modeled region's
interior, extends by zero continuously and locally PL in
every original chart. See Hamilton 1976, p. 69, Hudson 1969,
pp. 15--19, Hatcher, Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E G F ι : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite PL formula on actual graph coordinates extends
by zero on the original space when its pullback support is
compactly contained in the modeled region. Values on that
entire region and PL regularity in all original charts are
retained. Chart completeness and injectivity of the graph
map are unnecessary. See Hamilton p. 69 and derivation 270. -/
theorem exists_compactly_supported_PL_pullback
    (e : ι → OpenPartialHomeomorph M E)
    {g : M → G} (hg : Continuous g)
    (hgPL : ∀ i, LocallyPiecewiseAffineOn (g ∘ (e i).symm) (e i).target)
    (K : SimplicialComplex ℝ G) {C : Set M} (hC : IsCompact C)
    (hgK : MapsTo g C K.space)
    {f : G → F} (hf : FinitePiecewiseAffineOn f K.space)
    {P : Set G} (hP : IsClosed P)
    (hfzero : ∀ y ∈ K.space, y ∉ P → f y = 0)
    (hinside : ∀ x ∈ C, g x ∈ P → x ∈ interior C) :
    ∃ (z : M → F) (Q : Set M), IsCompact Q ∧ Q ⊆ interior C ∧
      Continuous z ∧ EqOn z (f ∘ g) C ∧ (∀ x, x ∉ Q → z x = 0) ∧
      ∀ i, LocallyPiecewiseAffineOn (z ∘ (e i).symm) (e i).target := by
  classical
  let Q : Set M := C ∩ g ⁻¹' P
  have hQ : IsCompact Q := hC.inter_right (hP.preimage hg)
  have hQC : Q ⊆ interior C := fun x hx => hinside x hx.1 hx.2
  let z : M → F := C.indicator (f ∘ g)
  have hzon (x : M) (hx : x ∈ C) : z x = f (g x) := indicator_of_mem hx _
  have hzoff (x : M) (hx : x ∉ Q) : z x = 0 := by
    by_cases hxC : x ∈ C
    · rw [hzon x hxC]
      exact hfzero (g x) (hgK hxC) (fun hxP => hx ⟨hxC, hxP⟩)
    · exact indicator_of_notMem hxC _
  have hz : Continuous z := by
    apply continuous_indicator
    · intro x hx
      have hxC : x ∈ C := hC.isClosed.closure_subset hx.1
      exact hfzero (g x) (hgK hxC) (fun hxP => hx.2 (hinside x hxC hxP))
    · rw [hC.isClosed.closure_eq]
      exact hf.continuousOn.comp hg.continuousOn hgK
  obtain ⟨a, V, hV, hKV, ha, haf⟩ := hf.exists_locallyPiecewiseAffine_extension
  refine ⟨z, Q, hQ, hQC, hz, fun x hx => hzon x hx, hzoff, ?_⟩
  intro i
  let U : Set E := (e i).target ∩ (e i).symm ⁻¹' interior C
  have hU : IsOpen U := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target isOpen_interior
  have hUin : U ⊆ (e i).target ∩ (g ∘ (e i).symm) ⁻¹' V :=
    fun y hy => ⟨hy.1, hKV (hgK (interior_subset hy.2))⟩
  have hzU : LocallyPiecewiseAffineOn (z ∘ (e i).symm) U := by
    apply ((ha.comp (hgPL i)).mono hU hUin).congr
    intro y hy
    change a (g ((e i).symm y)) = z ((e i).symm y)
    rw [hzon _ (interior_subset hy.2)]
    exact haf (hgK (interior_subset hy.2))
  let W : Set E := (e i).target ∩ (e i).symm ⁻¹' Qᶜ
  have hW : IsOpen W := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target hQ.isClosed.isOpen_compl
  have hzW : LocallyPiecewiseAffineOn (z ∘ (e i).symm) W := by
    apply (locallyPiecewiseAffineOn_affine (ContinuousAffineMap.const ℝ E (0 : F)) hW).congr
    intro y hy
    exact (hzoff ((e i).symm y) hy.2).symm
  apply LocallyPiecewiseAffineOn.locality
  intro y hy
  by_cases hyC : (e i).symm y ∈ interior C
  · exact ⟨U, ⟨hy, hyC⟩, hzU.mono ((e i).open_target.inter hU) inter_subset_right⟩
  · exact ⟨W, ⟨hy, fun hyQ => hyC (hQC hyQ)⟩,
      hzW.mono ((e i).open_target.inter hW) inter_subset_right⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.CompactPLCutDeformationFamily
section
/-!

# Original-model deformations retaining the complete affine cut

One supported original scalar is fixed before any intermediate
positive level. Every such superlevel strongly deforms onto the
unchanged image, preserving the actual model's affine halfspace
and zero set throughout. This supplies the deformation before
relative boundary regularity selects its level. See Hatcher,
Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace OpenPartialHomeomorph

/-- One supported original PL scalar gives all intermediate
positive compact superlevels their complete strong deformation
onto the exact original image. The same homotopies preserve
the model's aligned affine halfspace and entire zero set,
and retain the exact original scalar evolution.
No regular level or boundary charts are chosen. See Hatcher
Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_compact_PL_cut_deformation_family_mass
    {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (e : ι → OpenPartialHomeomorph M E)
    {C A : Set M} (hC : IsCompact C) (hACint : A ⊆ interior C)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Continuous F)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (halign : K.RespectsAffineHyperplane ell) :
    ∃ (z : M → ℝ) (Q : Set M), IsCompact Q ∧ Q ⊆ interior C ∧
      Continuous z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, LocallyPiecewiseAffineOn (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ A, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set M := {x | c ≤ z x}
        IsCompact N ∧ A ⊆ interior N ∧ N ⊆ interior C ∧
          ∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
            (∀ x : N, T (0, x) = (x : M)) ∧
            (∀ x : N, T (1, x) ∈ A) ∧
            (∀ (t : I) (x : N), (x : M) ∈ A → T (t, x) = (x : M)) ∧
            (∀ (t : I) (x : N), 0 ≤ ell (F x) → 0 ≤ ell (F (T (t, x)))) ∧
            (∀ (t : I) (x : N), ell (F x) = 0 → ell (F (T (t, x))) = 0) ∧
            ∀ (t : I) (x : N), z (T (t, x)) =
              (1 - (t : ℝ)) * z x + (t : ℝ) := by
  classical
  have hAC : A ⊆ C := hACint.trans interior_subset
  have hFK : MapsTo F C K.space := by
    intro x hx
    rw [← hHF ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hFinj : InjOn F C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  have hFH (y : K.space) : F (H.symm y) = (y : G) :=
    (hHF (H.symm y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
  have hJpre (x : M) (hx : x ∈ C) : F x ∈ J.space ↔ x ∈ A := by
    constructor
    · intro hxJ
      rw [hJA] at hxJ
      obtain ⟨a, ha, hax⟩ := hxJ
      exact hFinj (hAC ha) hx hax ▸ ha
    · intro hxA
      rw [hJA]
      exact mem_image_of_mem F hxA
  have hJK : J.space ⊆ K.space := by
    intro y hy
    rw [hJA] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hFK (hAC hx)
  let O : Set K.space := {y | (H.symm y : M) ∈ interior C}
  have hO : IsOpen O := isOpen_interior.preimage
    (continuous_subtype_val.comp H.symm.continuous)
  have hJO (y : K.space) (hy : (y : G) ∈ J.space) : y ∈ O := by
    apply hACint
    apply (hJpre _ (H.symm y).property).mp
    rwa [hFH]
  obtain ⟨R, L, P, hR, hRK, hLR, hLJ, hfull, hP, _, hPO, hfaces⟩ :=
    K.exists_full_subcomplex_confined_neighborhood J hK hJ hJK hO hJO
  obtain ⟨w, hw, hwv, hwL, hdeform⟩ :=
    R.exists_full_subcomplex_affine_cut_deformation_mass L hR hLR hfull ell
      (hRK.respectsAffineHyperplane halign)
  have hwzero (y : G) (hy : y ∈ R.space) (hyP : y ∉ P) : w y = 0 := by
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.mp hy
    have hvnot (v : G) (hv : v ∈ s) : v ∉ L.vertices := by
      intro hvL
      have hvJ : v ∈ J.space := hLJ ▸ L.vertices_subset_space hvL
      exact hyP (hfaces s hs ⟨v, subset_convexHull ℝ _ hv, hvJ⟩ hys)
    have hvalues : w '' (s : Set G) ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨v, hv, rfl⟩
      change w v = 0
      have hvR : v ∈ R.vertices := R.down_closed hs
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      rw [hwv v hvR, if_neg (hvnot v hv)]
    simpa using hw.mapsTo_convexHull hs hvalues hys
  have hFR : MapsTo F C R.space := fun x hx => hRK.space_eq.symm ▸ hFK hx
  have hPinside (x : M) (hx : x ∈ C) (hxP : F x ∈ P) : x ∈ interior C := by
    obtain ⟨y, hyO, hyF⟩ := hPO hxP
    have he : (H.symm y : M) = x :=
      hFinj (H.symm y).property hx ((hFH y).trans hyF)
    have hyint : (H.symm y : M) ∈ interior C := hyO
    exact he ▸ hyint
  obtain ⟨z, Q, hQ, hQC, hz, hzC, hzoff, hzPL⟩ :=
    exists_compactly_supported_PL_pullback e hF hFPL R hC hFR
      (hw.finitePiecewiseAffineOn hR) hP.isClosed hwzero hPinside
  have hzA (x : M) (hx : x ∈ A) : z x = 1 :=
    (hzC (hAC hx)).trans (hwL _ (hLJ.symm ▸ (hJpre x (hAC hx)).mpr hx))
  refine ⟨z, Q, hQ, hQC, hz, hzoff, hzPL, hzA, ?_⟩
  intro c hc hc1
  let N : Set M := {x | c ≤ z x}
  have hNQ : N ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hcx : c ≤ z x := hx
    rw [hzoff x hxQ] at hcx
    exact (not_le_of_gt hc) hcx
  have hN : IsCompact N := hQ.of_isClosed_subset (isClosed_le continuous_const hz) hNQ
  have hNC : N ⊆ interior C := hNQ.trans hQC
  have hAN : A ⊆ interior N := by
    intro x hx
    apply interior_maximal (show {y | c < z y} ⊆ N from
      fun y hy => (show c < z y from hy).le) (isOpen_lt continuous_const hz)
    change c < z x
    rw [hzA x hx]
    exact hc1
  let S : Set G := {y | y ∈ R.space ∧ c ≤ w y}
  obtain ⟨D, hDS, hD0, hD1, hDfix, hDpos, hDzero, hDmass⟩ := hdeform c hc hc1
  have hxC (x : N) : (x : M) ∈ C := interior_subset (hNC x.property)
  let j : N → S := fun x => ⟨F x, hFR (hxC x), by
    have hzx : z x = w (F x) := hzC (hxC x)
    rw [← hzx]
    exact x.property⟩
  have hj : Continuous j := (hF.comp continuous_subtype_val).subtype_mk _
  let inv : S → M := fun y => H.symm ⟨y, hRK.space_eq ▸ y.property.1⟩
  have hinvC (y : S) : inv y ∈ C := (H.symm ⟨y, hRK.space_eq ▸ y.property.1⟩).property
  have hFinv (y : S) : F (inv y) = (y : G) := hFH ⟨y, hRK.space_eq ▸ y.property.1⟩
  have hinvc : Continuous inv := continuous_subtype_val.comp
    (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hinvN (y : S) : inv y ∈ N := by
    change c ≤ z (inv y)
    rw [hzC (hinvC y)]
    change c ≤ w (F (inv y))
    rw [hFinv]
    exact y.property.2
  have hinvj (x : N) : inv (j x) = x := hFinj (hinvC (j x)) (hxC x) (hFinv (j x))
  have hinvA (y : S) (hy : (y : G) ∈ L.space) : inv y ∈ A := by
    apply (hJpre _ (hinvC y)).mp
    rw [hFinv]
    exact hLJ ▸ hy
  let d : I × N → S := fun p => ⟨D (p.1, j p.2), hDS (p.1, j p.2)⟩
  have hd : Continuous d := (D.continuous.comp
    (continuous_fst.prodMk (hj.comp continuous_snd))).subtype_mk _
  let T : C(I × N, M) := ⟨inv ∘ d, hinvc.comp hd⟩
  have hT0 (x : N) : T (0, x) = (x : M) := by
    have he : d (0, x) = j x := Subtype.ext (hD0 (j x))
    change inv (d (0, x)) = x
    rw [he]
    exact hinvj x
  have hTfix (t : I) (x : N) (hx : (x : M) ∈ A) : T (t, x) = (x : M) := by
    have hFxL : F x ∈ L.space := hLJ.symm ▸ (hJpre x (hxC x)).mpr hx
    have he : d (t, x) = j x := Subtype.ext (hDfix t (j x) hFxL)
    change inv (d (t, x)) = x
    rw [he]
    exact hinvj x
  refine ⟨hN, hAN, hNC, T, fun p => hinvN (d p), hT0,
    fun x => hinvA (d (1, x)) (hD1 (j x)), hTfix, ?_, ?_, ?_⟩
  · intro t x hx
    change 0 ≤ ell (F (inv (d (t, x))))
    rw [hFinv]
    exact hDpos t (j x) hx
  · intro t x hx
    change ell (F (inv (d (t, x)))) = 0
    rw [hFinv]
    exact hDzero t (j x) hx
  · intro t x
    change z (inv (d (t, x))) = (1 - (t : ℝ)) * z x + (t : ℝ)
    rw [hzC (hinvC (d (t, x))), Function.comp_apply, hFinv]
    change w (D (t, j x)) = (1 - (t : ℝ)) * z x + (t : ℝ)
    rw [hDmass]
    change (1 - (t : ℝ)) * w (F x) + (t : ℝ) = _
    exact congrArg (fun a => (1 - (t : ℝ)) * a + (t : ℝ)) (hzC (hxC x)).symm

/-- The original compact-superlevel family retains the
whole aligned affine cut throughout each strong deformation.
This preserves the earlier interface of the actual model.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_compact_PL_cut_deformation_family
    {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (e : ι → OpenPartialHomeomorph M E)
    {C A : Set M} (hC : IsCompact C) (hACint : A ⊆ interior C)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Continuous F)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (halign : K.RespectsAffineHyperplane ell) :
    ∃ (z : M → ℝ) (Q : Set M), IsCompact Q ∧ Q ⊆ interior C ∧
      Continuous z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, LocallyPiecewiseAffineOn (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ A, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set M := {x | c ≤ z x}
        IsCompact N ∧ A ⊆ interior N ∧ N ⊆ interior C ∧
          ∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
            (∀ x : N, T (0, x) = (x : M)) ∧
            (∀ x : N, T (1, x) ∈ A) ∧
            (∀ (t : I) (x : N), (x : M) ∈ A → T (t, x) = (x : M)) ∧
            (∀ (t : I) (x : N), 0 ≤ ell (F x) → 0 ≤ ell (F (T (t, x)))) ∧
            ∀ (t : I) (x : N), ell (F x) = 0 → ell (F (T (t, x))) = 0 := by
  obtain ⟨z, Q, hQ, hQC, hz, hzoff, hzPL, hzA, hlevel⟩ :=
    exists_compact_PL_cut_deformation_family_mass e hC hACint K J hK hJ H F hF
      hFPL hHF hJA ell halign
  refine ⟨z, Q, hQ, hQC, hz, hzoff, hzPL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hN, hAN, hNC, T, hTN, hT0, hT1, hfix, hpos, hzero, _⟩ := hlevel c hc hc1
  exact ⟨hN, hAN, hNC, T, hTN, hT0, hT1, hfix, hpos, hzero⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.OpenSuperlevelDeformation
section
/-!

# The same mass deformation on the actual open superlevel

An exact affine scalar evolution keeps the strict superlevel
invariant. Restricting the original compact-superlevel homotopy
therefore gives a strong deformation on the open ambient stage,
with its entire endpoint range and every original time value
retained. See Hatcher, Theorem 3.1, pp. 45--46 and the open
ambient stage refinement in M76 derivation 270.
-/

set_option autoImplicit false

open Set unitInterval

namespace ContinuousMap

/-- The actual affine-mass homotopy restricts to the strict
superlevel as a strong deformation with exact endpoint range.
Its pointwise formula retains any additional cut invariants
of the same original homotopy. See Hatcher Theorem 3.1,
pp. 45--46 and M76 derivation 270. -/
theorem exists_homotopyRel_open_superlevel
    {M : Type*} [TopologicalSpace M] {z : M → ℝ} (hz : Continuous z)
    {c : ℝ} (hc : c < 1) {A : Set M} (hzA : ∀ x ∈ A, z x = 1)
    (T : C(I × {x : M | c ≤ z x}, M))
    (hT0 : ∀ x : {x : M | c ≤ z x}, T (0, x) = (x : M))
    (hT1 : ∀ x : {x : M | c ≤ z x}, T (1, x) ∈ A)
    (hfix : ∀ (t : I) (x : {x : M | c ≤ z x}),
      (x : M) ∈ A → T (t, x) = (x : M))
    (hmass : ∀ (t : I) (x : {x : M | c ≤ z x}),
      z (T (t, x)) = (1 - (t : ℝ)) * z x + (t : ℝ)) :
    let O : Set M := {x | c < z x}
    IsOpen O ∧ A ⊆ O ∧
      ∃ (r : C(O, O)) (H : (ContinuousMap.id O).HomotopyRel r {x | (x : M) ∈ A}),
        (∀ (t : I) (x : O), (H (t, x) : M) =
          T (t, ⟨x, (show c < z x from x.property).le⟩)) ∧
        range r = {x | (x : M) ∈ A} := by
  let P : Set M := {x | c ≤ z x}
  let O : Set M := {x | c < z x}
  let j : O → P := fun x => ⟨x, (show c < z x from x.property).le⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hTO (t : I) (x : O) : T (t, j x) ∈ O := by
    change c < z (T (t, j x))
    rw [hmass]
    have hstrict := (convex_Ioi (𝕜 := ℝ) c) x.property hc
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    simpa only [smul_eq_mul, mul_one, mem_Ioi, j] using hstrict
  let L : I × O → O := fun p => ⟨T (p.1, j p.2), hTO p.1 p.2⟩
  have hL : Continuous L := (T.continuous.comp
    (continuous_fst.prodMk (hj.comp continuous_snd))).subtype_mk _
  let r : C(O, O) :=
    ⟨fun x => L (1, x), hL.comp (continuous_const.prodMk continuous_id)⟩
  let H : (ContinuousMap.id O).HomotopyRel r {x | (x : M) ∈ A} :=
    { toContinuousMap := ⟨L, hL⟩
      map_zero_left := fun x => Subtype.ext (hT0 (j x))
      map_one_left := fun _ => rfl
      prop' := fun t x hx => Subtype.ext (hfix t (j x) hx) }
  refine ⟨isOpen_lt continuous_const hz, ?_, r, H, fun _ _ => rfl, ?_⟩
  · intro x hx
    change c < z x
    rw [hzA x hx]
    exact hc
  · change Subtype.val '' range r = A
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact hT1 (j y)
    · intro hx
      have hxO : x ∈ O := by
        change c < z x
        rw [hzA x hx]
        exact hc
      exact ⟨⟨x, hxO⟩, ⟨⟨x, hxO⟩, H.eq_fst 1 hx⟩, rfl⟩

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.OpenPLCutDeformationFamily
section
/-!

# Open PL deformation stages with their original affine cuts

The same supported scalar has compact closed superlevels and
open strict superlevels. The actual mass homotopy gives the
latter a strong deformation onto the unchanged image, still
preserving the literal affine halfspace and its whole zero
set. These open stages allow ambient covering charts. See
Hatcher, Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace OpenPartialHomeomorph

/-- One supported original PL scalar supplies actual open
tower neighborhoods and the compact closed superlevels
containing them. The whole original affine cut is retained
throughout each open-stage strong deformation. This does
not construct a cover or a terminal boundary component.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_open_PL_cut_deformation_family
    {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (e : ι → OpenPartialHomeomorph M E)
    {C A : Set M} (hC : IsCompact C) (hACint : A ⊆ interior C)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Continuous F)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (halign : K.RespectsAffineHyperplane ell) :
    ∃ (z : M → ℝ) (Q : Set M), IsCompact Q ∧ Q ⊆ interior C ∧
      Continuous z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, LocallyPiecewiseAffineOn (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ A, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let P : Set M := {x | c ≤ z x}
        let O : Set M := {x | c < z x}
        IsCompact P ∧ IsOpen O ∧ A ⊆ O ∧ O ⊆ P ∧ P ⊆ interior C ∧
          ∃ (r : C(O, O)) (T : (ContinuousMap.id O).HomotopyRel r {x | (x : M) ∈ A}),
            range r = {x | (x : M) ∈ A} ∧
            (∀ (t : I) (x : O), 0 ≤ ell (F x) → 0 ≤ ell (F (T (t, x)))) ∧
            (∀ (t : I) (x : O), ell (F x) = 0 → ell (F (T (t, x))) = 0) ∧
            ∀ (t : I) (x : O), z (T (t, x)) =
              (1 - (t : ℝ)) * z x + (t : ℝ) := by
  obtain ⟨z, Q, hQ, hQC, hz, hzoff, hzPL, hzA, hlevel⟩ :=
    exists_compact_PL_cut_deformation_family_mass e hC hACint K J hK hJ H F hF
      hFPL hHF hJA ell halign
  refine ⟨z, Q, hQ, hQC, hz, hzoff, hzPL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hP, _, hPC, T, _, hT0, hT1, hfix, hpos, hzero, hmass⟩ := hlevel c hc hc1
  obtain ⟨hO, hAO, r, L, hLT, hr⟩ :=
    ContinuousMap.exists_homotopyRel_open_superlevel hz hc1 hzA T hT0 hT1 hfix hmass
  refine ⟨hP, hO, hAO, fun x hx => (show c < z x from hx).le,
    hPC, r, L, hr, ?_, ?_, ?_⟩
  · intro t x hx
    rw [hLT]
    exact hpos t ⟨x, (show c < z x from x.property).le⟩ hx
  · intro t x hx
    rw [hLT]
    exact hzero t ⟨x, (show c < z x from x.property).le⟩ hx
  · intro t x
    rw [hLT]
    exact hmass t ⟨x, (show c < z x from x.property).le⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLImageTriangulation
section
/-!

# Exact finite images of possibly singular PL maps

Caratheodory reduces arbitrary finite vertex hulls to finitely
many independent simplex hulls. Their exact finite union gives
a triangulation of every finite PL image, retaining original
face containment and dimension bounds even for collapsed or
overlapping images. See Hudson 1969, pp. 12--19, Hatcher's
3-manifold notes, Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A finite union of hulls of arbitrary finite vertex sets
has an exact finite triangulation, subordinate to the original
hulls. The vertex sets may be dependent or empty.
See Hudson pp. 12--19 and M76 derivation 270. -/
theorem exists_finite_triangulation_iUnion_finiteHull
    {ι : Type*} [Finite ι] (T : ι → Finset F) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧
      J.space = ⋃ i, convexHull ℝ (T i : Set F) ∧
      ∀ s ∈ J.faces, ∃ i, convexHull ℝ (s : Set F) ⊆ convexHull ℝ (T i : Set F) := by
  classical
  let B : ι → Set (Finset F) := fun i =>
    {t | t ⊆ T i ∧ AffineIndependent ℝ ((↑) : t → F)}
  have hB (i : ι) : (B i).Finite := (T i).powerset.finite_toSet.subset
    (fun t ht => Finset.mem_powerset.mpr ht.1)
  let : ∀ i, Finite (B i) := fun i => (hB i).to_subtype
  obtain ⟨J, hJ, hJs, hfaces⟩ := exists_finite_triangulation_iUnion_convexHull
    (fun p : Σ i, B i => p.2.val) (fun p => p.2.property.2)
  refine ⟨J, hJ, hJs.trans ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.1,
        convexHull_mono (Finset.coe_subset.mpr p.2.property.1) hxp⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [convexHull_eq_union] at hxi
      simp only [mem_iUnion] at hxi
      obtain ⟨t, ht, hind, hxt⟩ := hxi
      exact mem_iUnion.mpr ⟨⟨i, ⟨t, Finset.coe_subset.mp ht, hind⟩⟩, hxt⟩
  · intro s hs
    obtain ⟨p, hsp⟩ := hfaces s hs
    exact ⟨p.1, hsp.trans (convexHull_mono (Finset.coe_subset.mpr p.2.property.1))⟩

/-- The actual image of a finite face-affine map has a finite
triangulation even when faces collapse or overlap. Every
target face lies in the image of an original source face and
has no larger cardinality. See Hatcher Theorem 3.1, pp. 45--46,
Hudson pp. 15--19 and M76 derivation 270. -/
theorem AffineOnFaces.exists_finite_triangulation_image
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.AffineOnFaces f)
    (hK : K.faces.Finite) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧ J.space = f '' K.space ∧
      ∀ t ∈ J.faces, ∃ s ∈ K.faces,
        convexHull ℝ (t : Set F) ⊆ f '' convexHull ℝ (s : Set E) ∧ t.card ≤ s.card := by
  classical
  let : Finite K.faces := hK.to_subtype
  obtain ⟨J, hJ, hJs, hfaces⟩ := exists_finite_triangulation_iUnion_finiteHull
    (fun s : K.faces => s.val.image f)
  have him (s : K.faces) :
      convexHull ℝ (s.val.image f : Set F) = f '' convexHull ℝ (s.val : Set E) := by
    rw [Finset.coe_image]
    exact (hf.image_convexHull s.property).symm
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [hJs]
    ext y
    constructor
    · intro hy
      obtain ⟨s, hys⟩ := mem_iUnion.mp hy
      rw [him s] at hys
      obtain ⟨x, hx, rfl⟩ := hys
      exact mem_image_of_mem f (K.convexHull_subset_space s.property hx)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      apply mem_iUnion.mpr
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [him]
      exact mem_image_of_mem f hxs
  · intro t ht
    obtain ⟨s, hts⟩ := hfaces t ht
    have hspan : (t : Set F) ⊆ affineSpan ℝ (s.val.image f : Set F) :=
      (subset_convexHull ℝ _).trans (hts.trans (convexHull_subset_affineSpan _))
    have hcard : t.card ≤ s.val.card :=
      ((J.indep ht).card_le_card_of_subset_affineSpan hspan).trans Finset.card_image_le
    exact ⟨s.val, s.property, (him s) ▸ hts, hcard⟩

end Geometry.SimplicialComplex

namespace Geometry

/-- Every finite PL map has an actual finite polyhedral image,
without an injectivity premise. See Hudson pp. 15--19 and
M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.exists_finite_triangulation_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧ J.space = f '' S := by
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  obtain ⟨J, hJ, hJs, _⟩ := hfK.exists_finite_triangulation_image hK
  exact ⟨J, hJ, hJs⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralImageOpenDeformation
section
/-!
# Open deformation neighborhoods of actual polyhedral images

The original source map supplies its finite image model internally.
One supported scalar gives open ambient stages strongly deforming onto
that literal image, preserving the original cut. This implements the
open-stage form of Hatcher's tower, Theorem 3.1, pp. 45--46;
see Hamilton 1976, p. 66 and M76 derivations 270 and 315.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace OpenPartialHomeomorph

/-- A possibly singular finite polyhedral image has actual open strong
deformation neighborhoods, with compact containing superlevels inside
the prescribed open set. All model choices are internal, and the same
homotopy retains the original cutting scalar's nonnegative and zero
sets. See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 315. -/
theorem exists_polyhedral_image_open_cut_deformation
    {M E D ι : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    {f : D → M} (hf : PolyhedralPLInCharts e f S.space)
    {W : Set M} (hW : IsOpen W) (hfW : MapsTo f S.space W)
    {r : M → ℝ} (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) :
    ∃ (z : M → ℝ) (Q : Set M), IsCompact Q ∧ Q ⊆ W ∧
      Continuous z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, LocallyPiecewiseAffineOn (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ f '' S.space, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let P : Set M := {x | c ≤ z x}
        let O : Set M := {x | c < z x}
        IsCompact P ∧ IsOpen O ∧ f '' S.space ⊆ O ∧ O ⊆ P ∧ P ⊆ W ∧
          ∃ (a : C(O, O))
            (H : (ContinuousMap.id O).HomotopyRel a {x : O | (x : M) ∈ f '' S.space}),
            range a = {x : O | (x : M) ∈ f '' S.space} ∧
            (∀ (t : I) (x : O), 0 ≤ r x → 0 ≤ r (H (t, x))) ∧
            (∀ (t : I) (x : O), r x = 0 → r (H (t, x)) = 0) ∧
            ∀ (t : I) (x : O), z (H (t, x)) =
              (1 - (t : ℝ)) * z x + (t : ℝ) := by
  classical
  let A : Set M := f '' S.space
  have hA : IsCompact A :=
    (S.isCompact_space_of_finite hS).image_of_continuousOn hf.continuousOn
  have hAW : A ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  obtain ⟨s, G, C, K, B, hC, hAC, hCW, hK, hG, hGPL, hGr, _, hBG, _⟩ :=
    exists_compact_PL_scalar_neighborhood_model e hcompat hcover hr hrPL hA hW hAW
  let ell : ((s → ℝ × E) × ℝ) →ᵃ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (s → ℝ × E) ℝ).toContinuousAffineMap.toAffineMap
  have hellG (x : M) : ell (G x) = r x := hGr x
  let n := hK.toFinset.sup Finset.card
  have hn (b : Finset ((s → ℝ × E) × ℝ)) (hb : b ∈ K.faces) : b.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hb)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, hLell⟩ := K.exists_subdivision_respectsAffineHyperplane hK hn ell
  let B' : C ≃ₜ L.space := B.trans (Homeomorph.setCongr hLK.space_eq.symm)
  have hBG' (x : C) : (B' x : (s → ℝ × E) × ℝ) = G x := hBG x
  have hGf : FinitePiecewiseAffineOn (G ∘ f) S.space :=
    hf.finitePiecewiseAffineOn_comp S hS hGPL
  obtain ⟨J, hJ, hJs⟩ := hGf.exists_finite_triangulation_image
  have hJA : J.space = G '' A := hJs.trans (image_image G f S.space).symm
  obtain ⟨z, Q, hQ, hQC, hz, hzoff, hzPL, hzA, hlevel⟩ :=
    exists_open_PL_cut_deformation_family e hC hAC L J hL hJ B' G hG hGPL
      hBG' hJA ell hLell
  refine ⟨z, Q, hQ, hQC.trans (interior_subset.trans hCW), hz, hzoff, hzPL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hP, hO, hAO, hOP, hPC, a, H, ha, hpos, hzero, hmass⟩ := hlevel c hc hc1
  have harange : range a = {x : {y : M | c < z y} | (x : M) ∈ A} := by
    change Subtype.val '' range a = A at ha
    ext x
    constructor
    · intro hx
      exact ha.subset (mem_image_of_mem Subtype.val hx)
    · intro hx
      obtain ⟨y, hy, hyx⟩ := ha.superset hx
      exact (Subtype.ext hyx : y = x) ▸ hy
  refine ⟨hP, hO, hAO, hOP, hPC.trans (interior_subset.trans hCW),
    a, H, harange, ?_, ?_, hmass⟩
  · intro t x hx
    simpa only [hellG] using hpos t x (by simpa only [hellG] using hx)
  · intro t x hx
    simpa only [hellG] using hzero t x (by simpa only [hellG] using hx)

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.OpenSubtypePLAtlas
section
/-!
# Original polyhedral maps in actual open subspaces

The literal open-subtype inclusion pulls back a compatible PL atlas and
the original closed-source map. Exact image and inverse chart identities
retain the same deformation and cut scalar in the next tower stage.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 315.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

/-- Restrict the actual source image to an open target subspace, retaining
the complete original source and both chart formulas. The image equality
is in the open subtype, so relative homotopies can be transported exactly.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 315. -/
theorem PolyhedralPLInCharts.exists_open_restriction
    {D E M ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M E}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    {f : D → M} (hf : PolyhedralPLInCharts e f S.space)
    (v0 : S.space) {O : Set M} (hO : IsOpen O) (hfO : MapsTo f S.space O) :
    ∃ (d : ι × O → OpenPartialHomeomorph O E) (g : D → O),
      (∀ x, ∃ k, x ∈ (d k).source) ∧
      (∀ k l, (d k).symm.trans (d l) ∈ piecewiseAffineGroupoid E) ∧
      (∀ k, (d k).target ⊆ (e k.1).target) ∧
      (∀ k, (d k : O → E) = (e k.1) ∘ Subtype.val) ∧
      (∀ k, EqOn (Subtype.val ∘ (d k).symm) (e k.1).symm (d k).target) ∧
      PolyhedralPLInCharts d g S.space ∧
      EqOn (Subtype.val ∘ g) f S.space ∧
      g '' S.space = {x : O | (x : M) ∈ f '' S.space} := by
  classical
  obtain ⟨d, hdcover, hdcenter, _, hdtarget, hdval, hdinv, hdcompat⟩ :=
    hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph.exists_piecewiseAffine_coordinate_cover_over
      e hcover hcompat
  let g : D → O := fun x => if hx : x ∈ S.space then ⟨f x, hfO hx⟩
    else ⟨f v0, hfO v0.property⟩
  have hgf : EqOn (Subtype.val ∘ g) f S.space := by
    intro x hx
    simp only [Function.comp_apply, g, dif_pos hx]
  have hgc : ContinuousOn g S.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun x : S.space => (g x : M)) :=
      hf.continuousOn.domRestrict.congr (fun x => (hgf x.property).symm)
    exact hc.subtype_mk (fun x => (g x).property)
  have hg : PolyhedralPLInCharts d g S.space := hf.lift d
    (fun i x => (hdcenter i x).mpr) (fun k x _ => congrFun (hdval k) x) S hS hgc hgf
  refine ⟨d, g, hdcover, hdcompat, hdtarget, hdval, hdinv, hg, hgf, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hgf hy).symm⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, Subtype.ext ((hgf hy).trans hyx)⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Isotopy.HomotopyConnectedRange
section
/-!
# Connectedness of deformation neighborhoods

A homotopy from the identity to a map with path-connected range makes
its whole domain path connected. This supplies connected open stages in
Hatcher's tower, Theorem 3.1, pp. 45--46; see M76 derivation 315.
-/

set_option autoImplicit false

open Set

namespace ContinuousMap.Homotopy

/-- Paths along the homotopy and inside its endpoint range connect any
two points of the original domain. See Hatcher Theorem 3.1, pp. 45--46
and M76 derivation 315. -/
theorem pathConnectedSpace_of_range
    {X : Type*} [TopologicalSpace X] {r : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy r) (hr : IsPathConnected (range r)) :
    PathConnectedSpace X := by
  obtain ⟨x, hx⟩ := hr.nonempty
  refine ⟨⟨x⟩, fun a b => ?_⟩
  exact (show Joined a (r a) from ⟨H.evalAt a⟩).trans
    ((hr.joinedIn (r a) (mem_range_self a) (r b) (mem_range_self b)).joined.trans
      (show Joined b (r b) from ⟨H.evalAt b⟩).symm)

end ContinuousMap.Homotopy
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalPLStage
section
/-!
# Actual PL stages over the original manifold

The projection is an actual local homeomorphism into the fixed compact
graph model. Every chart retains its full original coordinate formulas,
so the original region and whole boundary pull back literally. The first
stage is constructed from the original finite PL image below.
See Hatcher's 3-manifold notes, pp. 45--46, and Dehn derivation 009.
-/

set_option autoImplicit false

universe u v w z

open Set Topology Geometry unitInterval

namespace Geometry.OriginalPLTower

variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]

/-- A constructed open stage retains an actual projection to the
original manifold and both directions of its chart identities. The
region is the literal inverse image of the original region, rather
than a separate chosen subset. See Dehn derivation 009. -/
structure Stage (e : ι → OpenPartialHomeomorph M E)
    (S : SimplicialComplex ℝ U) (f : U → M) (r : M → ℝ) (C : Set M) where
  Carrier : Type w
  [topology : TopologicalSpace Carrier]
  [t2 : T2Space Carrier]
  [locallyCompact : LocallyCompactSpace Carrier]
  [pathConnected : PathConnectedSpace Carrier]
  Index : Type (max w z)
  charts : Index → OpenPartialHomeomorph Carrier E
  cover : ∀ x, ∃ k, x ∈ (charts k).source
  compatible : ∀ k l, (charts k).symm.trans (charts l) ∈ piecewiseAffineGroupoid E
  projection : C(Carrier, M)
  projectionLocal : IsLocalHomeomorph projection
  projection_mem : ∀ x, projection x ∈ C
  chartIndex : Index → ι
  chart_target : ∀ k, (charts k).target ⊆ (e (chartIndex k)).target
  chart_forward : ∀ k, (charts k : Carrier → E) = e (chartIndex k) ∘ projection
  chart_inverse : ∀ k,
    EqOn (projection ∘ (charts k).symm) (e (chartIndex k)).symm (charts k).target
  sourceMap : U → Carrier
  sourcePL : PolyhedralPLInCharts charts sourceMap S.space
  source_eq : ∀ x ∈ S.space, projection (sourceMap x) = f x
  endpoint : C(Carrier, Carrier)
  deformation : (ContinuousMap.id Carrier).HomotopyRel endpoint (sourceMap '' S.space)
  endpoint_range : range endpoint = sourceMap '' S.space
  nonneg_preserved : ∀ (t : I) (x : Carrier),
    0 ≤ r (projection x) → 0 ≤ r (projection (deformation (t, x)))
  zero_preserved : ∀ (t : I) (x : Carrier),
    r (projection x) = 0 → r (projection (deformation (t, x))) = 0

attribute [instance] Stage.topology Stage.t2 Stage.locallyCompact Stage.pathConnected

variable {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The unchanged complete source map as an actual continuous map.
See Hatcher pp. 45--46 and Dehn derivation 009. -/
def Stage.source (s : Stage e S f r C) : C(S.space, s.Carrier) :=
  ⟨fun x => s.sourceMap x, s.sourcePL.continuousOn.domRestrict⟩

theorem Stage.range_source (s : Stage e S f r C) :
    range s.source = s.sourceMap '' S.space :=
  range_domRestrict s.sourceMap S.space

/-- The retained inverse formulas also give the entire original chart
source inclusion. See Dehn derivations 008--009. -/
theorem Stage.chart_source (s : Stage e S f r C) (k : s.Index) :
    MapsTo s.projection (s.charts k).source (e (s.chartIndex k)).source := by
  intro x hx
  have hz := (s.charts k).map_source hx
  have hi := s.chart_inverse k hz
  have he := (e (s.chartIndex k)).map_target (s.chart_target k hz)
  change s.projection ((s.charts k).symm (s.charts k x)) =
    (e (s.chartIndex k)).symm (s.charts k x) at hi
  rw [(s.charts k).left_inv hx] at hi
  exact hi.symm ▸ he

/-- The fixed original scalar remains PL in the actual stage charts.
See Dehn derivation 009. -/
theorem Stage.cutPL (s : Stage e S f r C)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) :
    ∀ k, LocallyPiecewiseAffineOn
      ((r ∘ s.projection) ∘ (s.charts k).symm) (s.charts k).target := by
  intro k
  apply ((hrPL (s.chartIndex k)).mono (s.charts k).open_target
    (s.chart_target k)).congr
  intro y hy
  exact congrArg r (s.chart_inverse k hy).symm

/-- The actual graph projection is locally injective because its
entire range stays in the original injective compact model.
See Hatcher pp. 45--46 and Dehn derivation 009. -/
theorem Stage.graph_local (s : Stage e S f r C) {G : Type*}
    (q : M → G) (hq : InjOn q C) : IsLocallyInjective (q ∘ s.projection) := by
  intro x
  obtain ⟨V, hV, hx, hinj⟩ := s.projectionLocal.isLocallyInjective x
  refine ⟨V, hV, hx, ?_⟩
  intro y hy z hz he
  exact hinj hy hz (hq (s.projection_mem y) (s.projection_mem z) he)

/-- Openness retains the entire original frontier as a literal
inverse image in the actual stage topology. See Dehn derivation 008. -/
theorem Stage.frontier_region (s : Stage e S f r C) (R : Set M) :
    frontier (s.projection ⁻¹' R) = s.projection ⁻¹' frontier R :=
  (s.projectionLocal.isOpenMap.preimage_frontier_eq_frontier_preimage
    s.projection.continuous R).symm

/-- The original halfspace charts are constructed in every actual
stage from its retained inverse coordinates. See Dehn derivation 009. -/
theorem Stage.halfspace_boundary (s : Stage e S f r C) {R : Set M}
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∀ x ∈ frontier (s.projection ⁻¹' R),
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph s.Carrier E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y) :=
  s.projectionLocal.halfspace_boundary_preimage e s.charts s.chartIndex
    s.chart_target s.chart_inverse hboundary

/-- Construct the first actual open stage inside the original compact
graph model. Its projection is the original open-subtype inclusion.
See Hatcher pp. 45--46 and Dehn derivation 009. -/
theorem exists_initial_stage [T2Space M] [LocallyCompactSpace M]
    [FiniteDimensional ℝ U] [PathConnectedSpace S.space]
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hS : S.faces.Finite) (hf : PolyhedralPLInCharts e f S.space)
    (v0 : S.space) (hAC : f '' S.space ⊆ interior C)
    (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) :
    ∃ s : Stage e S f r C, IsOpenEmbedding s.projection := by
  obtain ⟨z, _, _, _, _, _, _, _, hlevel⟩ :=
    OpenPartialHomeomorph.exists_polyhedral_image_open_cut_deformation e hcompat hcover
      S hS hf isOpen_interior (fun x hx => hAC (mem_image_of_mem f hx)) hr hrPL
  obtain ⟨_, hO, hAO, hOP, hPC, a, H, ha, hpos, hzero, _⟩ :=
    hlevel (1 / 2) (by norm_num) (by norm_num)
  let O : Set M := {x | (1 : ℝ) / 2 < z x}
  have hA : IsPathConnected (f '' S.space) := by
    simpa only [range_domRestrict] using isPathConnected_range hf.continuousOn.domRestrict
  have hpath : PathConnectedSpace O := by
    apply H.toHomotopy.pathConnectedSpace_of_range
    rw [ha]
    exact hA.preimage_coe hAO
  let : LocallyCompactSpace O := hO.locallyCompactSpace
  let : PathConnectedSpace O := hpath
  obtain ⟨d, g, hdcover, hdcompat, hdtarget, hdval, hdinv, hg, hgf, himage⟩ :=
    hf.exists_open_restriction hcover hcompat S hS v0 hO
      (fun x hx => hAO (mem_image_of_mem f hx))
  let j : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let H' : (ContinuousMap.id O).HomotopyRel a (g '' S.space) :=
    { H.toHomotopy with prop' := fun t _ hx => H.eq_fst t (himage.subset hx) }
  let s : Stage e S f r C :=
    { Carrier := O
      Index := ι × O
      charts := d
      cover := hdcover
      compatible := hdcompat
      projection := j
      projectionLocal := hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      projection_mem := fun x => interior_subset (hPC (hOP x.property))
      chartIndex := Prod.fst
      chart_target := hdtarget
      chart_forward := hdval
      chart_inverse := hdinv
      sourceMap := g
      sourcePL := hg
      source_eq := fun _ hx => hgf hx
      endpoint := a
      deformation := H'
      endpoint_range := ha.trans himage.symm
      nonneg_preserved := hpos
      zero_preserved := hzero }
  exact ⟨s, hO.isOpenEmbedding_subtypeVal⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.OriginalRimFrontier
section
/-!
# Actual source rim points remain on the terminal frontier

The original local-homeomorphism projection retains the whole frontier.
A closed smaller region containing the source cannot make one of those
points interior. See Dehn derivation 010.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

variable {U E M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Every actual original rim point stays on the entire frontier of
the same closed relative neighborhood. No boundary nonemptiness is
asserted without such a point. See Dehn derivation 010. -/
theorem Stage.source_mem_frontier_of_original_rim (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R) :
    st.sourceMap u ∈ frontier N := by
  have hx : st.sourceMap u ∈ frontier (st.projection ⁻¹' R) := by
    rw [st.frontier_region]
    change st.projection (st.sourceMap u) ∈ frontier R
    rw [st.source_eq u hu]
    exact hfu
  rw [hN.frontier_eq]
  exact ⟨hDN (mem_image_of_mem st.sourceMap hu),
    fun hint => hx.2 (interior_mono hNR hint)⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralPLInverseChart
section
/-!
# Inverse coordinates of a chartwise finite PL embedding

An actual continuous inverse in a compatible chart is locally PL. At
each point, invert the finite PL image of one complete relative source
patch and compose on its actual open inverse neighborhood. This is the
inverse sphere-coordinate calculation for the Brown cap atlas. See
Hudson 1969, pp.15--19, Hamilton 1976, p.66 and M76 derivation346.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G X ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace X]

/-- The continuous inverse of an actual chartwise PL embedding is
locally PL after a locally PL chart-coordinate map. Every finite
inverse is used only on the image of its original relative patch.
See Hamilton p.66 and derivation346. -/
theorem PolyhedralPLInCharts.locallyPiecewiseAffineOn_inverse_comp
    {e : ι → OpenPartialHomeomorph X F} {f : E → X} {S : Set E}
    (hf : PolyhedralPLInCharts e f S) (hinj : InjOn f S)
    (c : OpenPartialHomeomorph X F)
    (hcompat : ∀ i, c.symm.trans (e i) ∈ piecewiseAffineGroupoid F)
    {g : G → F} {q : G → E} {U : Set G}
    (hg : LocallyPiecewiseAffineOn g U) (hq : ContinuousOn q U)
    (hqS : MapsTo q U S) (hgt : MapsTo g U c.target)
    (heq : ∀ y ∈ U, f (q y) = c.symm (g y)) :
    LocallyPiecewiseAffineOn q U := by
  intro x hx
  obtain ⟨i, J, O, hJ, hJS, hO, hxO, hOJ, hfJ, hcoords⟩ :=
    hf.coordinates ⟨q x, hqS hx⟩
  let qS : U → S := fun y => ⟨q y, hqS y.property⟩
  have hqSc : Continuous qS := hq.domRestrict.subtype_mk _
  let V : Set G := (Subtype.val : U → G) '' (qS ⁻¹' O)
  have hV : IsOpen V := hg.isOpen.isOpenMap_subtype_val _ (hO.preimage hqSc)
  have hxV : x ∈ V := ⟨⟨x, hx⟩, hxO, rfl⟩
  have hVU : V ⊆ U := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hqJ : MapsTo q V J.space := by
    rintro y ⟨z, hz, rfl⟩
    exact hOJ ⟨qS z, hz, rfl⟩
  have hfinj : InjOn ((e i) ∘ f) J.space := by
    intro y hy z hz h
    exact hinj (hJS hy) (hJS hz) ((e i).injOn (hfJ hy) (hfJ hz) h)
  obtain ⟨b, hb, hbval⟩ := hcoords.exists_homeomorph_image hfinj
  obtain ⟨r, hr, hrval⟩ := hb.symm
  have hrleft (y : E) (hy : y ∈ J.space) : r (e i (f y)) = y := by
    have h := hrval (b ⟨y, hy⟩)
    rw [b.symm_apply_apply] at h
    simpa only [hbval, Function.comp_apply] using h.symm
  have hchange := ((mem_piecewiseAffineGroupoid_iff F (c.symm.trans (e i))).mp
    (hcompat i)).1
  have hsub : V ⊆ U ∩ g ⁻¹' (c.symm.trans (e i)).source := by
    intro y hy
    refine ⟨hVU hy, hgt (hVU hy), ?_⟩
    change c.symm (g y) ∈ (e i).source
    rw [← heq y (hVU hy)]
    exact hfJ (hqJ hy)
  have hlocal := (hchange.comp hg).mono hV hsub
  obtain ⟨K, hK, hxK, hKV, hmap⟩ := hlocal x hxV
  have hmap_image : MapsTo ((c.symm.trans (e i)) ∘ g) K.space
      (((e i) ∘ f) '' J.space) := by
    intro y hy
    refine ⟨q y, hqJ (hKV hy), ?_⟩
    change e i (f (q y)) = e i (c.symm (g y))
    rw [heq y (hVU (hKV hy))]
  have hqK := hr.comp (hmap.finitePiecewiseAffineOn hK) hmap_image
  have hqK' : FinitePiecewiseAffineOn q K.space := hqK.congr (by
    intro y hy
    change r (e i (c.symm (g y))) = q y
    rw [← heq y (hVU (hKV hy))]
    exact hrleft (q y) (hqJ (hKV hy)))
  obtain ⟨R, hR, hRs, hqR⟩ := hqK'
  exact ⟨R, hR, hRs.symm ▸ hxK, hRs.subset.trans (hKV.trans hVU), hqR⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polyhedra.Mathlib.PolyhedralPLInverse
section
/-!
# Finite coordinates of a continuous lift through a PL embedding

Invert each actual complete finite image patch and compose the
original compatible chart formulas. Relative neighborhoods retain
lower-dimensional and boundary source points. See Hudson 1969,
pp. 15--19 and rigidity derivation 004.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G X ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace X]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Restrict a chartwise polyhedral PL map to an actual finite
carrier inside its original source. Every new complete patch
retains the old chart formula. See rigidity derivation 004. -/
theorem PolyhedralPLInCharts.restrict_finite
    {e : ι → OpenPartialHomeomorph X F} {f : E → X} {S : Set E}
    (hf : PolyhedralPLInCharts e f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKS : K.space ⊆ S) :
    PolyhedralPLInCharts e f K.space := by
  refine ⟨hf.continuousOn.mono hKS, ?_⟩
  intro x
  obtain ⟨i, J, V, _, hJS, hV, hxV, hVJ, hfJ, hcoords⟩ :=
    hf.coordinates ⟨x, hKS x.property⟩
  let q : K.space → S := fun y => ⟨y, hKS y.property⟩
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNV⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x (hV.preimage hq) hxV
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hVJ ⟨q ⟨y, hNK hy⟩,
      hNV (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy), rfl⟩
  exact ⟨i, N, W, hN, hNK, hW, hxW, hWN,
    fun y hy => hfJ (hNJ hy), hcoords.restrict N hN hNJ⟩

/-- A continuous lift through an actual injective chartwise PL
map has finite PL coordinates whenever its composite does. The
inverse is used only on its exact finite image, including the
whole carrier boundary. See rigidity derivation 004. -/
theorem PolyhedralPLInCharts.finitePiecewiseAffineOn_lift
    {e : ι → OpenPartialHomeomorph X F}
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {f : E → X} {S : Set E} (hf : PolyhedralPLInCharts e f S)
    (hinj : InjOn f S) (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    {q : G → E} (hq : ContinuousOn q K.space) (hqS : MapsTo q K.space S)
    (hfq : PolyhedralPLInCharts e (f ∘ q) K.space) :
    FinitePiecewiseAffineOn q K.space := by
  apply K.finitePiecewiseAffineOn_of_relative_local hK
  intro x
  obtain ⟨i, J, V, _, hJS, hV, hqxV, hVJ, hfJ, hcoords⟩ :=
    hf.coordinates ⟨q x, hqS x.property⟩
  obtain ⟨j, L, W, _, hLK, hW, hxW, hWL, hfqL, hcomposite⟩ := hfq.coordinates x
  let qS : K.space → S := fun y => ⟨q y, hqS y.property⟩
  have hqSc : Continuous qS := hq.domRestrict.subtype_mk _
  let O : Set K.space := W ∩ qS ⁻¹' V
  have hO : IsOpen O := hW.inter (hV.preimage hqSc)
  obtain ⟨N, W', hN, hNK, hW', hxW', hW'N, hNO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO ⟨hxW, hqxV⟩
  have hNL : N.space ⊆ L.space := by
    intro y hy
    exact hWL ⟨⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1, rfl⟩
  have hqJ : MapsTo q N.space J.space := by
    intro y hy
    exact hVJ ⟨qS ⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2, rfl⟩
  have hfi : InjOn ((e i) ∘ f) J.space := by
    intro y hy z hz heq
    exact hinj (hJS hy) (hJS hz) ((e i).injOn (hfJ hy) (hfJ hz) heq)
  obtain ⟨b, hb, hbval⟩ := hcoords.exists_homeomorph_image hfi
  obtain ⟨r, hr, hrval⟩ := hb.symm
  have hrleft (y : E) (hy : y ∈ J.space) : r (e i (f y)) = y := by
    have h := hrval (b ⟨y, hy⟩)
    rw [b.symm_apply_apply] at h
    simpa only [hbval, Function.comp_apply] using h.symm
  have hjleft (y : G) (hy : y ∈ N.space) :
      (e j).symm (e j (f (q y))) = f (q y) := by
    simpa only [Function.comp_apply] using (e j).left_inv (hfqL (hNL hy))
  have hchange := ((mem_piecewiseAffineGroupoid_iff F _).mp (hcompat j i)).1
  have hchanged := hchange.comp_finitePiecewiseAffineOn
    (hcomposite.restrict N hN hNL) (by
      intro y hy
      change e j (f (q y)) ∈ (e j).target ∧
        (e j).symm (e j (f (q y))) ∈ (e i).source
      refine ⟨(e j).map_source (hfqL (hNL hy)), ?_⟩
      rw [hjleft y hy]
      exact hfJ (hqJ hy))
  have hactual : FinitePiecewiseAffineOn (fun y => e i (f (q y))) N.space :=
    hchanged.congr (by
      intro y hy
      change e i ((e j).symm (e j (f (q y)))) = e i (f (q y))
      rw [hjleft y hy])
  have hmap : MapsTo (fun y => e i (f (q y))) N.space (((e i) ∘ f) '' J.space) := by
    intro y hy
    exact ⟨q y, hqJ hy, rfl⟩
  have hqN : FinitePiecewiseAffineOn q N.space :=
    (hr.comp hactual hmap).congr (fun y hy => hrleft (q y) (hqJ hy))
  obtain ⟨R, hR, hRN, hqR⟩ := hqN
  exact ⟨R, W', hR, hW', hxW', fun y hy => hRN.symm.subset (hW'N hy), hqR⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalStageRimModel
section
/-!
# The original whole marked rim in the actual terminal model

The same source lift and original graph coordinates produce the
finite PL rim formula. Its complete image lies on the original
terminal frontier. The literal inverse homeomorphism constructs
the continuous map of that image back into the original mark,
retaining every original rim value exactly.
See Hatcher pp. 45--46 and Dehn derivation 024, section 1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {G M ι : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual terminal source and its unchanged graph model give
the entire finite PL rim in the original boundary. The marked-space
map is constructed from the actual inverse and agrees with the
original rim at every point. See Dehn024, section 1. -/
theorem Stage.exists_original_marked_rim_model (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (Fmark : Set M) (hFmark : Fmark ⊆ frontier R) (gamma : C(Q, Fmark))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (F : st.Carrier → G)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (J : N ≃ₜ K.space)
    (hJF : ∀ x : N, (J x : G) = F x) (hAs : A.space = F '' frontier N) :
    FinitePiecewiseAffineOn (F ∘ st.sourceMap) Q ∧
      (F ∘ st.sourceMap) '' Q ⊆ A.space ∧
      ∃ j : C((F ∘ st.sourceMap) '' Q, Fmark),
        ∀ x : Q, j ⟨F (st.sourceMap x),
          mem_image_of_mem (F ∘ st.sourceMap) x.property⟩ = gamma x := by
  obtain ⟨_, _, _, _, _, _, hmodel, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨B, hB, hBD, _⟩, _⟩ := hmodel
  let T := B.frontierSubcomplex D
  have hT : T.faces.Finite := B.frontierSubcomplex_finite _ hB
  have hTQ : T.space = Q := by
    rw [B.frontierSubcomplex_space isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBD,
      frontier_closedBall _ one_ne_zero]
  have hQS : Q ⊆ S.space := fun _ hx => hSD.symm.subset (sphere_subset_closedBall hx)
  have hsourceQ := st.sourcePL.restrict_finite T hT (hTQ.subset.trans hQS)
  have hPL : FinitePiecewiseAffineOn (F ∘ st.sourceMap) Q := by
    simpa only [hTQ] using hsourceQ.finitePiecewiseAffineOn_comp T hT hFPL
  have hsourceN (x : Q) : st.sourceMap x ∈ N :=
    hDN (mem_image_of_mem st.sourceMap (hQS x.property))
  have hsourceFront (x : Q) : st.sourceMap x ∈ frontier N :=
    st.source_mem_frontier_of_original_rim hN hDN hNR (hQS x.property)
      ((hpair x).symm ▸ hFmark (gamma x).property)
  have himageA : (F ∘ st.sourceMap) '' Q ⊆ A.space := by
    rw [hAs]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem F (hsourceFront ⟨x, hx⟩)
  have himageK : (F ∘ st.sourceMap) '' Q ⊆ K.space := by
    rintro _ ⟨x, hx, rfl⟩
    change F (st.sourceMap x) ∈ K.space
    rw [← hJF ⟨st.sourceMap x, hsourceN ⟨x, hx⟩⟩]
    exact (J ⟨st.sourceMap x, hsourceN ⟨x, hx⟩⟩).property
  let inc : C((F ∘ st.sourceMap) '' Q, K.space) :=
    ⟨fun z => ⟨z, himageK z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let back : C((F ∘ st.sourceMap) '' Q, N) :=
    ⟨fun z => J.symm (inc z), J.symm.continuous.comp inc.continuous⟩
  have hback (x : Q) : back ⟨F (st.sourceMap x),
      mem_image_of_mem (F ∘ st.sourceMap) x.property⟩ =
        ⟨st.sourceMap x, hsourceN x⟩ := by
    apply J.injective
    change J (J.symm (inc _)) = _
    rw [J.apply_symm_apply]
    apply Subtype.ext
    exact (hJF ⟨st.sourceMap x, hsourceN x⟩).symm
  have hmark (z : (F ∘ st.sourceMap) '' Q) : st.projection (back z) ∈ Fmark := by
    obtain ⟨x, hx, heq⟩ := z.property
    have hz : z = ⟨F (st.sourceMap x),
        mem_image_of_mem (F ∘ st.sourceMap) hx⟩ := Subtype.ext heq.symm
    rw [hz, hback ⟨x, hx⟩]
    change st.projection (st.sourceMap x) ∈ Fmark
    rw [st.source_eq x (hQS hx), hpair ⟨x, hx⟩]
    exact (gamma ⟨x, hx⟩).property
  let j : C((F ∘ st.sourceMap) '' Q, Fmark) :=
    ⟨fun z => ⟨st.projection (back z), hmark z⟩,
      (st.projection.continuous.comp
        (continuous_subtype_val.comp back.continuous)).subtype_mk _⟩
  refine ⟨hPL, himageA, j, ?_⟩
  intro x
  apply Subtype.ext
  change st.projection (back _) = (gamma x : M)
  rw [hback x]
  exact (st.source_eq x (hQS x.property)).trans (hpair x)

end Geometry.OriginalPLTower
end

-- PoincareLib.Geometry.RicciFlow.Surgery.Comparison.Topology.RootedSeparation
section
/-!
# A connected closed root and its outward regions

The topological branch argument for Morgan--Tian Proposition 15.12 and
Remark 15.13, p. 365. These lemmas are stated for general topological
spaces. They are applied to the actual retained root and its finite
family of collared separating boundary spheres.
-/

set_option autoImplicit false

open Set Topology

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- A connected closed root cannot enter an open region if it avoids that
region near its entire frontier and has a point outside it. This is the
closed-root step of Remark 15.13, Morgan--Tian p. 365. -/
theorem IsPreconnected.disjoint_of_frontier_neighborhood
    {A V U : Set X} (hA : IsPreconnected A) (hAc : IsClosed A)
    (hV : IsOpen V) (hU : IsOpen U) (hfront : frontier V ⊆ U)
    (havoid : Disjoint (A ∩ V) U) (hout : (A \ V).Nonempty) :
    Disjoint A V := by
  have hclosed : IsClosed (A ∩ V) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxA : x ∈ A := hAc.closure_subset (closure_mono inter_subset_left hx)
    have hxcl : x ∈ closure V := closure_mono inter_subset_right hx
    have hxUc : x ∈ Uᶜ :=
      closure_minimal (Set.disjoint_left.mp havoid) hU.isClosed_compl hx
    refine ⟨hxA, ?_⟩
    by_contra hxV
    exact hxUc (hfront ⟨hxcl, by simpa only [hV.interior_eq] using hxV⟩)
  have hcover : A ⊆ (A ∩ V) ∪ Vᶜ := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl ⟨hx, hxV⟩
    · exact Or.inr hxV
  have hdisj : Disjoint (A ∩ V) Vᶜ :=
    disjoint_compl_right.mono_left inter_subset_right
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hAc).mp hA
    (A ∩ V) Vᶜ hclosed hV.isClosed_compl hcover hdisj with hin | houtside
  · obtain ⟨x, hxA, hxV⟩ := hout
    exact (hxV (hin hxA).2).elim
  · exact Set.disjoint_left.mpr (fun _ hxA hxV => houtside hxA hxV)

/-- A preconnected set that avoids the frontier of an open set and meets
that set lies in it. This identifies overlapping outward regions in the
proof of Remark 15.13, Morgan--Tian p. 365. -/
theorem IsPreconnected.subset_of_disjoint_frontier
    {A V : Set X} (hA : IsPreconnected A) (hV : IsOpen V)
    (hfront : Disjoint A (frontier V)) (hmeet : (A ∩ V).Nonempty) : A ⊆ V := by
  have hcover : A ⊆ closure V ∪ Vᶜ := by
    intro x _
    by_cases hx : x ∈ V
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  have hdisj : A ∩ (closure V ∩ Vᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxA, hxcl, hxV⟩
    exact Set.disjoint_left.mp hfront hxA
      ⟨hxcl, by simpa only [hV.interior_eq, mem_compl_iff] using hxV⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hA
    (closure V) Vᶜ isClosed_closure hV.isClosed_compl hcover hdisj with hin | hout
  · intro x hx
    by_contra hxV
    exact Set.disjoint_left.mp hfront hx
      ⟨hin hx, by simpa only [hV.interior_eq] using hxV⟩
  · obtain ⟨x, hxA, hxV⟩ := hmeet
    exact (hout hxA hxV).elim

/-- Distinct connected outward regions are disjoint when their nonempty
frontiers are disjoint subsets of a root avoided by every region.
This is the unique-branch step of Remark 15.13, Morgan--Tian p. 365. -/
theorem pairwise_disjoint_of_frontier_subset_root
    {ι : Type v} {A : Set X} (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hconn : ∀ i, IsPreconnected (V i))
    (hroot : ∀ i, Disjoint (V i) A)
    (hfront : ∀ i, frontier (V i) ⊆ A)
    (hne : ∀ i, (frontier (V i)).Nonempty)
    (hdisj : Pairwise (fun i j => Disjoint (frontier (V i)) (frontier (V j)))) :
    Pairwise (fun i j => Disjoint (V i) (V j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hijsub : V i ⊆ V j :=
    (hconn i).subset_of_disjoint_frontier (hV j)
      ((hroot i).mono_right (hfront j)) ⟨x, hxi, hxj⟩
  have hjisub : V j ⊆ V i :=
    (hconn j).subset_of_disjoint_frontier (hV i)
      ((hroot j).mono_right (hfront i)) ⟨x, hxj, hxi⟩
  have heq := subset_antisymm hijsub hjisub
  obtain ⟨z, hz⟩ := hne i
  exact Set.disjoint_left.mp (hdisj hij) hz (heq ▸ hz)

/-- Finitely many outward regions cover the complement of a closed root
when their frontiers belong to it and their collars cover its boundary.
This is the open-and-closed argument in Proposition 15.12 and Remark
15.13, Morgan--Tian p. 365, including the empty boundary family. -/
theorem root_union_outward_eq_univ [PreconnectedSpace X]
    {ι : Type v} [Finite ι] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty)
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hfront : ∀ i, frontier (V i) ⊆ A)
    (hcollar : ∀ x ∈ frontier A, ∃ i, A ∪ V i ∈ 𝓝 x) :
    A ∪ ⋃ i, V i = univ := by
  let B := A ∪ ⋃ i, V i
  have hclosed : IsClosed B := by
    have heq : B = A ∪ ⋃ i, closure (V i) := by
      apply subset_antisymm
      · exact union_subset_union_right _ (iUnion_mono (fun _ => subset_closure))
      · rintro x (hx | hx)
        · exact Or.inl hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          rw [closure_eq_self_union_frontier] at hi
          exact hi.elim (fun hv => Or.inr (mem_iUnion.mpr ⟨i, hv⟩))
            (fun hf => Or.inl (hfront i hf))
    rw [heq]
    exact hA.union (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  have hopen : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x (hx | hx)
    · by_cases hi : x ∈ interior A
      · exact Filter.mem_of_superset (isOpen_interior.mem_nhds hi)
          (fun _ hz => Or.inl (interior_subset hz))
      · have hf : x ∈ frontier A := ⟨subset_closure hx, hi⟩
        obtain ⟨i, hni⟩ := hcollar x hf
        exact Filter.mem_of_superset hni
          (union_subset_union_right _ (subset_iUnion V i))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Filter.mem_of_superset ((hV i).mem_nhds hi)
        (fun _ hz => Or.inr (mem_iUnion.mpr ⟨i, hz⟩))
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ (hne.mono subset_union_left)
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.FiniteGenericHeight
section
/-!
# Linear heights separating finite vertex sets

A finite family of nonzero differences admits a functional that does
not vanish on any member. Thus finite geometric vertex sets allow
distinct heights, and polygons have a strictly highest vertex.
See Alexander 1924, p. 6, Mount's Polygon Triangulation notes,
pp. 3--4, and M76 derivation 94.
-/

set_option autoImplicit false

open Set

/-- A finite subset of a vector space over an infinite field is
separated by one scalar-valued linear map. Empty and singleton sets
are included. See Alexander p. 6 and M76 derivation 94. -/
theorem Set.Finite.exists_linearMap_injOn {K E : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E] {s : Set E} (hs : s.Finite) :
    ∃ L : E →ₗ[K] K, InjOn L s := by
  let : Finite s := hs.to_subtype
  let I := {p : s × s // p.1 ≠ p.2}
  let d : I → E := fun p => p.val.1.val - p.val.2.val
  have hd : ∀ p, d p ≠ 0 := fun p => sub_ne_zero.mpr
    (fun h => p.property (Subtype.ext h))
  obtain ⟨L, hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) d hd
  refine ⟨L, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  let p : I := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩
  have hp := hL p
  exact hp (by change L (x - y) = 0; rw [map_sub, hxy, sub_self])

/-- In finite-dimensional real normed spaces the separating height can
be chosen as a continuous linear functional. See Alexander p. 6 and
M76 derivation 94. -/
theorem Set.Finite.exists_continuousLinearMap_injOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : s.Finite) : ∃ L : E →L[ℝ] ℝ, InjOn L s := by
  obtain ⟨L, hL⟩ := hs.exists_linearMap_injOn (K := ℝ)
  exact ⟨⟨L, L.continuous_of_finiteDimensional⟩, hL⟩

/-- A polygon with distinct vertices has a linear height with a unique
highest vertex. The same height separates all vertex levels. See
Alexander p. 6, Mount pp. 3--4, and M76 derivation 94. -/
theorem Polygon.exists_strict_max_height {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hinj : Function.Injective P) :
    ∃ (L : E →ₗ[ℝ] ℝ) (i : Fin (n + 3)),
      Function.Injective (fun j => L (P j)) ∧ ∀ j, j ≠ i → L (P j) < L (P i) := by
  obtain ⟨L, hL⟩ := (finite_range P).exists_linearMap_injOn (K := ℝ)
  have hi : Function.Injective (fun j => L (P j)) :=
    fun i j hij => hinj (hL (mem_range_self i) (mem_range_self j) hij)
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => L (P j))
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 3))).Nonempty)
  exact ⟨L, i, hi, fun j hji => lt_of_le_of_ne (hmax j (Finset.mem_univ _))
    (fun h => hji (hi h))⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialPolygon
section
/-!
# Polygons as one-dimensional geometric complexes

The simplicial intersection condition on a polygon's edge segments
produces a finite geometric complex with exactly the polygon boundary
as its carrier. Collinear successive edges are allowed. See Alexander
1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The two endpoints of a polygon edge, as a finite vertex set.
See Alexander p. 6 and M76 derivation 93. -/
noncomputable def edgeVertices (P : Polygon E n) (i : Fin n) : Finset E := by
  classical
  exact {P i, P (finRotate n i)}

/-- The polygon edge is the convex hull of its endpoint vertices.
See Alexander p. 6 and M76 derivation 93. -/
theorem edgeSet_eq_convexHull (P : Polygon E n) (i : Fin n) :
    P.edgeSet ℝ i = convexHull ℝ (P.edgeVertices i : Set E) := by
  simp only [edgeSet, edgeVertices, Finset.coe_pair, convexHull_pair,
    affineSegment_eq_segment]

/-- Polygon edges satisfy the geometric simplicial intersection law.
This condition alone does not assert distinct vertices. See Alexander
p. 6 and M76 derivation 93. -/
def HasSimplicialEdges (P : Polygon E n) : Prop :=
  ∀ i j, P.edgeSet ℝ i ∩ P.edgeSet ℝ j ⊆
    convexHull ℝ ((P.edgeVertices i : Set E) ∩ P.edgeVertices j)

private theorem independent_edgeVertices (P : Polygon E n) (i : Fin n) :
    AffineIndependent ℝ ((↑) : P.edgeVertices i → E) := by
  classical
  change AffineIndependent ℝ ((↑) : ↥(P.edgeVertices i : Set E) → E)
  rw [show (P.edgeVertices i : Set E) = {P i, P (finRotate n i)} by
    simp only [edgeVertices, Finset.coe_pair]]
  by_cases h : P i = P (finRotate n i)
  · rw [h, Set.pair_eq_singleton]
    exact affineIndependent_of_subsingleton ℝ _
  · have h' := (affineIndependent_of_ne ℝ h).range
    rw [Matrix.range_cons_cons_empty] at h'
    exact h'

private theorem edge_generators_inter (P : Polygon E n) (hP : P.HasSimplicialEdges) :
    ∀ s ∈ range P.edgeVertices, ∀ t ∈ range P.edgeVertices,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  simpa only [← P.edgeSet_eq_convexHull] using hP i j

/-- The finite geometric complex generated by compatible polygon edges.
See Alexander p. 6 and M76 derivation 93. -/
noncomputable def simplicialComplex (P : Polygon E n) (hP : P.HasSimplicialEdges) :
    SimplicialComplex ℝ E :=
  SimplicialComplex.ofGenerators (range P.edgeVertices)
    (by rintro _ ⟨i, rfl⟩; exact independent_edgeVertices P i)
    (edge_generators_inter P hP)

/-- Polygon-complex faces are precisely nonempty subsets of edge pairs.
See Alexander p. 6 and M76 derivation 93. -/
theorem mem_simplicialComplex_faces (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (s : Finset E) :
    s ∈ (P.simplicialComplex hP).faces ↔ s.Nonempty ∧ ∃ i, s ⊆ P.edgeVertices i := by
  change (s.Nonempty ∧ ∃ t ∈ range P.edgeVertices, s ⊆ t) ↔ _
  constructor
  · rintro ⟨hs, _, ⟨i, rfl⟩, hsi⟩
    exact ⟨hs, i, hsi⟩
  · rintro ⟨hs, i, hsi⟩
    exact ⟨hs, _, mem_range_self i, hsi⟩

/-- Every polygon edge is a face of its geometric complex.
See Alexander p. 6 and M76 derivation 93. -/
theorem edgeVertices_mem_faces (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (i : Fin n) : P.edgeVertices i ∈ (P.simplicialComplex hP).faces := by
  classical
  exact (P.mem_simplicialComplex_faces hP _).mpr
    ⟨Finset.insert_nonempty _ _, i, Finset.Subset.refl _⟩

/-- A polygon complex has finitely many faces, including for zero vertices.
See Alexander p. 6 and M76 derivation 93. -/
theorem finite_simplicialComplex_faces (P : Polygon E n) (hP : P.HasSimplicialEdges) :
    (P.simplicialComplex hP).faces.Finite :=
  SimplicialComplex.finite_ofGenerators_faces (finite_range _) _ _

/-- The polygon complex has exactly the prescribed geometric boundary.
See Alexander p. 6 and M76 derivation 93. -/
theorem simplicialComplex_space (P : Polygon E n) (hP : P.HasSimplicialEdges) :
    (P.simplicialComplex hP).space = P.boundary ℝ := by
  rw [simplicialComplex, SimplicialComplex.space_ofGenerators, Polygon.boundary]
  rw [Set.biUnion_range]
  simp only [← P.edgeSet_eq_convexHull]

/-- The actual vertices of the complex are exactly the polygon vertices.
No injectivity is needed for this range identity. See Alexander p. 6 and
M76 derivation 93. -/
theorem simplicialComplex_vertices (P : Polygon E n) (hP : P.HasSimplicialEdges) :
    (P.simplicialComplex hP).vertices = range P := by
  ext x
  change ({x} : Finset E) ∈ (P.simplicialComplex hP).faces ↔ _
  rw [P.mem_simplicialComplex_faces]
  simp only [Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff,
    edgeVertices, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact mem_range_self _
    · exact mem_range_self _
  · rintro ⟨i, rfl⟩
    exact ⟨i, Or.inl rfl⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonExtremeVertex
section
/-!
# Nondegenerate triangles at extreme polygon vertices

Two segments meeting only at their common strict height maximum
cannot be collinear. This gives a nondegenerate adjacent triangle
at a highest vertex of any simple simplicial polygon. See Mount,
Polygon Triangulation, pp. 3--4, Erickson, Simple Polygons,
Section 1.4, and M76 derivation 94.
-/

set_option autoImplicit false

open Set

/-- Two segments meeting only at a shared strict height maximum
span a nondegenerate triangle. This is the local extreme-vertex
step of polygon diagonal constructions; see M76 derivation 94. -/
theorem affineIndependent_of_strict_height_peak {V E : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
    (L : E →ᵃ[ℝ] ℝ) {a b c : E} (hab : L a < L b) (hcb : L c < L b)
    (hinter : affineSegment ℝ a b ∩ affineSegment ℝ b c ⊆ {b}) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hb := h.map L
    rcases le_total (L a) (L c) with hac | hca
    · exact (not_le_of_gt hcb) ((wbtw_iff_of_le hac).mp hb).2
    · exact (not_le_of_gt hab) ((wbtw_iff_of_le hca).mp hb.symm).2
  · have hcb' : c = b := hinter ⟨h.symm, right_mem_affineSegment ℝ b c⟩
    exact (ne_of_lt hcb) (congrArg L hcb')
  · have hab' : a = b := hinter ⟨left_mem_affineSegment ℝ a b, h.symm⟩
    exact (ne_of_lt hab) (congrArg L hab')

namespace Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

private theorem rotate_ne_self (i : Fin (n + 3)) : finRotate (n + 3) i ≠ i := by
  rw [finRotate_apply]
  intro h
  have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
    (show i + 1 = i + 0 by simpa only [add_zero] using h)
  have hval := congrArg Fin.val h1
  change 1 % (n + 3) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  exact Nat.one_ne_zero hval

private theorem rotate_twice_ne_self (i : Fin (n + 3)) :
    finRotate (n + 3) (finRotate (n + 3) i) ≠ i := by
  simp only [finRotate_apply, add_assoc]
  intro h
  have h2 : (1 : Fin (n + 3)) + 1 = 0 := add_left_cancel
    (show i + (1 + 1) = i + 0 by simpa only [add_zero] using h)
  have hval := congrArg Fin.val h2
  change (1 % (n + 3) + 1 % (n + 3)) % (n + 3) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at hval
  norm_num only [Nat.reduceAdd] at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Consecutive edges of a simple simplicial polygon meet exactly
at their shared vertex, including a polygon with three vertices.
See M76 derivation 94. -/
theorem adjacent_edgeSet_inter (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 3)) :
    P.edgeSet ℝ i ∩ P.edgeSet ℝ (finRotate (n + 3) i) = {P (finRotate (n + 3) i)} := by
  have h20 := hinj.ne (rotate_twice_ne_self i)
  have hvertices : (P.edgeVertices i : Set E) ∩
      P.edgeVertices (finRotate (n + 3) i) = {P (finRotate (n + 3) i)} := by
    ext x
    simp only [edgeVertices, Finset.coe_pair, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h | h⟩
      · exact h
      · exact (h20 h.symm).elim
      · rfl
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  apply Subset.antisymm
  · simpa only [hvertices, convexHull_singleton] using hP i (finRotate (n + 3) i)
  · rintro x rfl
    exact ⟨right_mem_affineSegment ℝ _ _, left_mem_affineSegment ℝ _ _⟩

/-- The adjacent triple at any strict height maximum of a simple
simplicial polygon is affinely independent. Collinear successive
vertices elsewhere are allowed. See M76 derivation 94. -/
theorem affineIndependent_at_strict_height_max (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (L : E →ᵃ[ℝ] ℝ) (i : Fin (n + 3))
    (hmax : ∀ j, j ≠ i → L (P j) < L (P i)) :
    AffineIndependent ℝ
      ![P ((finRotate (n + 3)).symm i), P i, P (finRotate (n + 3) i)] := by
  have hprev : (finRotate (n + 3)).symm i ≠ i := by
    intro h
    exact rotate_ne_self i (by simpa only [Equiv.apply_symm_apply] using
      (congrArg (finRotate (n + 3)) h).symm)
  apply affineIndependent_of_strict_height_peak L (hmax _ hprev)
    (hmax _ (rotate_ne_self i))
  simpa only [edgeSet, Equiv.apply_symm_apply] using
    (P.adjacent_edgeSet_inter hP hinj ((finRotate (n + 3)).symm i)).subset

/-- A simple simplicial polygon has separating linear vertex heights
and an affinely independent adjacent triple at its highest vertex.
See Mount pp. 3--4 and M76 derivation 94. -/
theorem exists_nondegenerate_strict_max (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ (L : E →ₗ[ℝ] ℝ) (i : Fin (n + 3)),
      Function.Injective (fun j => L (P j)) ∧
      (∀ j, j ≠ i → L (P j) < L (P i)) ∧
      AffineIndependent ℝ
        ![P ((finRotate (n + 3)).symm i), P i, P (finRotate (n + 3) i)] := by
  obtain ⟨L, i, hL, hi⟩ := P.exists_strict_max_height hinj
  exact ⟨L, i, hL, hi, P.affineIndependent_at_strict_height_max hP hinj L.toAffineMap i hi⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.PlanarSegmentHeight
section
/-!
# Nonvertical planar segments as height graphs

The affine line through two points with distinct first coordinates
is the graph of a continuous height function. Its segment is exactly
the portion over the unordered closed endpoint interval. This is the
coordinate calculation in Erickson, Simple Polygons, Section 1.3,
pp. 5--6; see M76 derivation 95.
-/

set_option autoImplicit false

open Set AffineMap

namespace PlanarSegment

/-- Height on the affine line through two planar points. Correctness
as a graph requires distinct first coordinates. See Erickson pp. 5--6
and M76 derivation 95. -/
noncomputable def height (a b : ℝ × ℝ) (x : ℝ) : ℝ :=
  lineMap a.2 b.2 ((x - a.1) / (b.1 - a.1))

/-- The total height formula is continuous, including when the
endpoint first coordinates coincide. See M76 derivation 95. -/
theorem continuous_height (a b : ℝ × ℝ) : Continuous (height a b) := by
  unfold height
  simp only [lineMap_apply_module', smul_eq_mul]
  fun_prop

/-- The height graph passes through its first endpoint.
See M76 derivation 95. -/
theorem height_left (a b : ℝ × ℝ) : height a b a.1 = a.2 := by
  simp [height]

/-- The height graph passes through its second endpoint when the
edge is nonvertical. See M76 derivation 95. -/
theorem height_right {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) :
    height a b b.1 = b.2 := by
  simp [height, sub_ne_zero.mpr hab.symm]

private theorem horizontal_parameter {a b x : ℝ} (hab : a ≠ b) :
    lineMap a b ((x - a) / (b - a)) = x := by
  rw [lineMap_apply_module']
  simp only [smul_eq_mul]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
  ring

private theorem recover_parameter {a b t : ℝ} (hab : a ≠ b) :
    (lineMap a b t - a) / (b - a) = t := by
  rw [lineMap_apply_module']
  simp only [smul_eq_mul, add_sub_cancel_right]
  exact mul_div_cancel_right₀ t (sub_ne_zero.mpr hab.symm)

/-- The height graph is the original affine line parameterization
with first coordinate as parameter. See M76 derivation 95. -/
theorem graph_eq_lineMap {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) (x : ℝ) :
    (x, height a b x) = lineMap a b ((x - a.1) / (b.1 - a.1)) := by
  apply Prod.ext
  · exact (horizontal_parameter hab).symm
  · exact (snd_lineMap _ _ _).symm

/-- Segment membership is precisely the height equation over the
closed horizontal endpoint interval. See Erickson pp. 5--6 and
M76 derivation 95. -/
theorem mem_segment_iff {a b q : ℝ × ℝ} (hab : a.1 ≠ b.1) :
    q ∈ segment ℝ a b ↔ q.1 ∈ uIcc a.1 b.1 ∧ q.2 = height a b q.1 := by
  constructor
  · intro hq
    rw [segment_eq_image_lineMap] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    constructor
    · rw [fst_lineMap, ← segment_eq_uIcc, segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    · rw [snd_lineMap, height, fst_lineMap, recover_parameter hab]
  · rintro ⟨hq, hheight⟩
    have ht : (q.1 - a.1) / (b.1 - a.1) ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hab with hab | hba
      · rw [uIcc_of_le hab.le] at hq
        exact ⟨div_nonneg (sub_nonneg.mpr hq.1) (sub_pos.mpr hab).le,
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hq.2 _)⟩
      · rw [uIcc_of_ge hba.le] at hq
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hq.2) (sub_neg.mpr hba).le,
          (div_le_one_of_neg (sub_neg.mpr hba)).mpr (sub_le_sub_right hq.1 _)⟩
    rw [segment_eq_image_lineMap]
    refine ⟨_, ht, ?_⟩
    rw [← graph_eq_lineMap hab, ← hheight]

end PlanarSegment
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.PlanarCrossingContribution
section
/-!
# Signed ray contributions of nonvertical segments

Endpoint step differences implement half-open horizontal spans.
Off a segment, its contribution has a locally fixed vertical
coefficient, even on the extended edge line. See Erickson,
Simple Polygons, pp. 4--6 and M76 derivation 95.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace PlanarSegment

/-- The integer step at a vertical line, including the line on
its right side. See Erickson pp. 5--6 and M76 derivation 95. -/
noncomputable def horizontalStep (a : ℝ) (q : ℝ × ℝ) : ℤ :=
  if a ≤ q.1 then 1 else 0

/-- Indicator that the extended segment line lies above the query.
It is used only with a nonvertical edge. See M76 derivation 95. -/
noncomputable def aboveLine (a b q : ℝ × ℝ) : ℤ :=
  if q.2 < height a b q.1 then 1 else 0

/-- Signed contribution of an oriented nonvertical segment to the
upward ray crossing count. See Erickson pp. 5--6 and M76 derivation 95. -/
noncomputable def crossingContribution (a b q : ℝ × ℝ) : ℤ :=
  (horizontalStep a.1 q - horizontalStep b.1 q) * aboveLine a b q

/-- A vertical endpoint step is locally constant away from its line.
See M76 derivation 95. -/
theorem eventuallyEq_horizontalStep {a : ℝ} {q : ℝ × ℝ} (h : q.1 ≠ a) :
    ∀ᶠ z in 𝓝 q, horizontalStep a z = horizontalStep a q := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with z hz
    simp [horizontalStep, not_le_of_gt h, not_le_of_gt hz]
  · filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with z hz
    simp [horizontalStep, h.le, hz.le]

/-- The vertical coefficient is locally constant away from the
extended edge line. See M76 derivation 95. -/
theorem eventuallyEq_aboveLine {a b q : ℝ × ℝ} (h : q.2 ≠ height a b q.1) :
    ∀ᶠ z in 𝓝 q, aboveLine a b z = aboveLine a b q := by
  have hc := ((continuous_height a b).comp continuous_fst).continuousAt (x := q)
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [continuous_snd.continuousAt.eventually_lt hc h] with z hz
    change z.2 < height a b z.1 at hz
    simp [aboveLine, h, hz]
  · filter_upwards [hc.eventually_lt continuous_snd.continuousAt h] with z hz
    change height a b z.1 < z.2 at hz
    simp [aboveLine, not_lt_of_ge h.le, not_lt_of_ge hz.le]

/-- Off the segment, the ray contribution agrees near the query
with the endpoint step difference times its fixed vertical
coefficient. No false continuity claim is made about that coefficient
on the extended line. See Erickson pp. 4--6 and M76 derivation 95. -/
theorem eventually_crossingContribution {a b q : ℝ × ℝ}
    (hab : a.1 ≠ b.1) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ z in 𝓝 q, crossingContribution a b z =
      (horizontalStep a.1 z - horizontalStep b.1 z) * aboveLine a b q := by
  by_cases heq : q.2 = height a b q.1
  · have hx : q.1 ∉ uIcc a.1 b.1 :=
      fun h => hq ((mem_segment_iff hab).mpr ⟨h, heq⟩)
    have hout : q.1 < min a.1 b.1 ∨ max a.1 b.1 < q.1 := by
      simpa only [uIcc, mem_Icc, not_and_or, not_le] using hx
    rcases hout with h | h
    · filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with z hz
      have ha := hz.trans_le (min_le_left _ _)
      have hb := hz.trans_le (min_le_right _ _)
      simp [crossingContribution, horizontalStep, not_le_of_gt ha, not_le_of_gt hb]
    · filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with z hz
      have ha := (le_max_left _ _).trans hz.le
      have hb := (le_max_right _ _).trans hz.le
      simp [crossingContribution, horizontalStep, ha, hb]
  · filter_upwards [eventuallyEq_aboveLine heq] with z hz
    simp only [crossingContribution, hz]

end PlanarSegment
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.PolygonCrossingIndex
section
/-!
# Locally constant signed polygon crossing index

Finite summation by parts cancels the endpoint jumps in the ray
count. This proves local constancy on the complement without any
simplicity assumption. See Erickson, Simple Polygons, Section 1.2,
pp. 2--4 and M76 derivation 95.
-/

set_option autoImplicit false

open Set Filter PlanarSegment
open scoped Topology BigOperators

namespace Polygon

variable {n : ℕ}

/-- No polygon edge is vertical. This is weaker than distinct
first coordinates for all vertices. See M76 derivation 95. -/
def HasNonverticalEdges (P : Polygon (ℝ × ℝ) n) : Prop :=
  ∀ i, (P i).1 ≠ (P (finRotate n i)).1

/-- The signed count of crossings with an upward ray, using a
half-open horizontal interval for each edge. See Erickson pp. 4--6
and M76 derivation 95. -/
noncomputable def crossingIndex (P : Polygon (ℝ × ℝ) n) (q : ℝ × ℝ) : ℤ :=
  ∑ i, crossingContribution (P i) (P (finRotate n i)) q

private theorem sum_by_parts {I : Type*} [Fintype I] (r : Equiv.Perm I)
    (H C : I → ℤ) :
    (∑ i, (H i - H (r i)) * C i) = ∑ i, H i * (C i - C (r.symm i)) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.sum_comp r (fun i => H i * C (r.symm i))

/-- The polygon crossing count is locally constant at every point
off the boundary. Repeated nonadjacent vertices, self-intersections
and an empty polygon are allowed. See Erickson pp. 2--4 and
M76 derivation 95. -/
theorem eventuallyEq_crossingIndex (P : Polygon (ℝ × ℝ) n)
    (hP : P.HasNonverticalEdges) {q : ℝ × ℝ} (hq : q ∉ P.boundary ℝ) :
    ∀ᶠ z in 𝓝 q, P.crossingIndex z = P.crossingIndex q := by
  let r := finRotate n
  let H (i : Fin n) (z : ℝ × ℝ) := horizontalStep (P i).1 z
  let C (i : Fin n) := aboveLine (P i) (P (r i)) q
  have hedges (i : Fin n) : ∀ᶠ z in 𝓝 q,
      crossingContribution (P i) (P (r i)) z = (H i z - H (r i) z) * C i := by
    apply eventually_crossingContribution (hP i)
    intro h
    apply hq
    exact mem_iUnion.mpr ⟨i, by simpa only [edgeSet, affineSegment_eq_segment] using h⟩
  have hvertices (i : Fin n) : ∀ᶠ z in 𝓝 q,
      H i z * (C i - C (r.symm i)) = H i q * (C i - C (r.symm i)) := by
    by_cases hi : q.1 = (P i).1
    · have hprev : (P (r.symm i)).1 ≠ (P i).1 := by
        simpa only [r, Equiv.apply_symm_apply] using hP (r.symm i)
      have hc : C i = C (r.symm i) := by
        simp only [C, aboveLine, Equiv.apply_symm_apply, hi, height_left,
          height_right hprev]
      exact Eventually.of_forall fun z => by rw [hc, sub_self, mul_zero, mul_zero]
    · filter_upwards [eventuallyEq_horizontalStep hi] with z hz
      rw [show H i z = H i q from hz]
  filter_upwards [Filter.eventually_all.mpr hedges,
    Filter.eventually_all.mpr hvertices] with z hz hv
  calc
    P.crossingIndex z = ∑ i, (H i z - H (r i) z) * C i :=
      Finset.sum_congr rfl fun i _ => hz i
    _ = ∑ i, H i z * (C i - C (r.symm i)) := sum_by_parts r _ C
    _ = ∑ i, H i q * (C i - C (r.symm i)) := Finset.sum_congr rfl fun i _ => hv i
    _ = P.crossingIndex q := (sum_by_parts r _ C).symm

/-- The signed ray count defines a locally constant integer-valued
function on the actual polygon complement. See Erickson pp. 2--4
and M76 derivation 95. -/
theorem isLocallyConstant_crossingIndex (P : Polygon (ℝ × ℝ) n)
    (hP : P.HasNonverticalEdges) :
    IsLocallyConstant (fun q : ↥((P.boundary ℝ)ᶜ) => P.crossingIndex q.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro q
  exact continuous_subtype_val.continuousAt.eventually
    (P.eventuallyEq_crossingIndex hP q.property)

/-- The ray count is constant on any preconnected subset of the
polygon complement. See Erickson p. 4 and M76 derivation 95. -/
theorem crossingIndex_eq_of_isPreconnected (P : Polygon (ℝ × ℝ) n)
    (hP : P.HasNonverticalEdges) {s : Set ↥((P.boundary ℝ)ᶜ)}
    (hs : IsPreconnected s) {q z : ↥((P.boundary ℝ)ᶜ)} (hq : q ∈ s) (hz : z ∈ s) :
    P.crossingIndex q.val = P.crossingIndex z.val :=
  (P.isLocallyConstant_crossingIndex hP).apply_eq_of_isPreconnected hs hq hz

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonEdgeIntersections
section
/-!
# Unique edges at nonvertex polygon points

The simplicial intersection law and distinct cyclic labels make
each nonvertex boundary point belong to one edge. Nonvertical
edges contain points avoiding every vertex line. See Erickson,
Simple Polygons, Section 1.2, pp. 2--4 and M76 derivation 96.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- A nonvertex point on a simple simplicial polygon cannot
belong to two different edges. See Erickson pp. 2--4 and
M76 derivation 96. -/
theorem eq_of_mem_edgeSets_of_not_vertex (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {q : E} (hq : q ∉ range P) {i j : Fin (n + 3)}
    (hi : q ∈ P.edgeSet ℝ i) (hj : q ∈ P.edgeSet ℝ j) : i = j := by
  classical
  by_contra hij
  by_cases hnext : j = finRotate (n + 3) i
  · subst j
    have heq : q = P (finRotate (n + 3) i) := by
      have : q ∈ P.edgeSet ℝ i ∩ P.edgeSet ℝ (finRotate (n + 3) i) := ⟨hi, hj⟩
      rwa [P.adjacent_edgeSet_inter hP hinj i] at this
    exact hq ⟨_, heq.symm⟩
  · have hsubset : (P.edgeVertices i : Set E) ∩ P.edgeVertices j ⊆ {P i} := by
      intro x hx
      simp only [edgeVertices, Finset.coe_pair, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff] at hx
      rcases hx.1 with rfl | rfl
      · exact mem_singleton _
      · rcases hx.2 with hj | hj
        · exact (hnext (hinj hj).symm).elim
        · exact (hij ((finRotate (n + 3)).injective (hinj hj))).elim
    have heq : q = P i := by
      have h := (convexHull_mono hsubset) (hP i j ⟨hi, hj⟩)
      simpa only [convexHull_singleton, mem_singleton_iff] using h
    exact hq ⟨i, heq.symm⟩

/-- Every nonvertical edge of a simple simplicial polygon has
a point on no vertex line and on no other edge. See Erickson
pp. 2--4 and M76 derivation 96. -/
theorem exists_regular_point_on_edge (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hnv : P.HasNonverticalEdges) (i : Fin (n + 3)) :
    ∃ q ∈ P.edgeSet ℝ i,
      (∀ j, q.1 ≠ (P j).1) ∧ ∀ j, j ≠ i → q ∉ P.edgeSet ℝ j := by
  have hlt : min (P i).1 (P (finRotate (n + 3) i)).1 <
      max (P i).1 (P (finRotate (n + 3) i)).1 := min_lt_max.mpr (hnv i)
  obtain ⟨x, hx, hreg⟩ := ((Ioo_infinite hlt).sdiff
    (finite_range (fun j => (P j).1))).nonempty
  let q : ℝ × ℝ := (x, PlanarSegment.height (P i) (P (finRotate (n + 3) i)) x)
  have hq : q ∈ P.edgeSet ℝ i := by
    rw [edgeSet, affineSegment_eq_segment, PlanarSegment.mem_segment_iff (hnv i)]
    exact ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩
  have hregular (j) : q.1 ≠ (P j).1 := fun h => hreg ⟨j, h.symm⟩
  refine ⟨q, hq, hregular, ?_⟩
  intro j hji hj
  have hqv : q ∉ range P := by
    rintro ⟨k, hk⟩
    exact hregular k (congrArg Prod.fst hk).symm
  exact hji (P.eq_of_mem_edgeSets_of_not_vertex hP hinj hqv hj hq)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonLocalEdges
section
/-!
# Exact local edge neighborhoods of polygons

Finite closed edges give ambient neighborhoods containing only
the incident edges. The simplicial intersection condition makes
these exactly two at a vertex and one at a nonvertex boundary
point. See Erickson, Simple Polygons, Section 1.2, pp. 2--3,
and M76 derivation 98.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A polygon edge is closed in its normed ambient space.
See Erickson pp. 2--3 and M76 derivation 98. -/
theorem isClosed_edgeSet (P : Polygon E n) (i : Fin n) : IsClosed (P.edgeSet ℝ i) := by
  rw [P.edgeSet_eq_convexHull]
  exact (P.edgeVertices i).finite_toSet.isClosed_convexHull ℝ

/-- The finite polygon boundary is closed, including the empty
polygon. See Erickson pp. 2--3 and M76 derivation 98. -/
theorem isClosed_boundary (P : Polygon E n) : IsClosed (P.boundary ℝ) :=
  isClosed_iUnion_of_finite P.isClosed_edgeSet

/-- Near any point, the boundary contains exactly the edges
incident to that point. See Erickson pp. 2--3 and derivation 98. -/
theorem eventually_boundary_iff_incident_edges (P : Polygon E n) (q : E) :
    ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ ∃ i, q ∈ P.edgeSet ℝ i ∧ x ∈ P.edgeSet ℝ i := by
  have h (i : Fin n) : ∀ᶠ x in 𝓝 q, x ∈ P.edgeSet ℝ i → q ∈ P.edgeSet ℝ i := by
    by_cases hq : q ∈ P.edgeSet ℝ i
    · exact Eventually.of_forall fun _ _ => hq
    · filter_upwards [(P.isClosed_edgeSet i).isOpen_compl.mem_nhds hq] with x hx
      exact fun hi => (hx hi).elim
  filter_upwards [Filter.eventually_all.mpr h] with x hx
  constructor
  · intro hxb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxb
    exact ⟨i, hx i hi, hi⟩
  · rintro ⟨i, _, hi⟩
    exact mem_iUnion.mpr ⟨i, hi⟩

/-- In a simple simplicial polygon, a vertex lies on an edge
precisely when it is an endpoint. See M76 derivation 98. -/
theorem vertex_mem_edgeSet_iff (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (i j : Fin n) :
    P i ∈ P.edgeSet ℝ j ↔ i = j ∨ i = finRotate n j := by
  have hv : P i ∈ (P.simplicialComplex hP).vertices := by
    rw [P.simplicialComplex_vertices]
    exact mem_range_self i
  rw [P.edgeSet_eq_convexHull,
    (P.simplicialComplex hP).vertex_mem_convexHull_iff hv (P.edgeVertices_mem_faces hP j)]
  simp only [edgeVertices, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff]

/-- Near a vertex of a simple simplicial polygon, the boundary
is exactly its predecessor and successor edges. See Erickson
pp. 2--3 and M76 derivation 98. -/
theorem eventually_boundary_iff_adjacent_edges (P : Polygon E n)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin n) :
    ∀ᶠ x in 𝓝 (P i), x ∈ P.boundary ℝ ↔
      x ∈ P.edgeSet ℝ ((finRotate n).symm i) ∪ P.edgeSet ℝ i := by
  filter_upwards [P.eventually_boundary_iff_incident_edges (P i)] with x hx
  rw [hx]
  constructor
  · rintro ⟨j, hj, hxj⟩
    rw [P.vertex_mem_edgeSet_iff hP hinj] at hj
    rcases hj with rfl | hj
    · exact Or.inr hxj
    · have hji : j = (finRotate n).symm i := by rw [hj, Equiv.symm_apply_apply]
      exact Or.inl (hji ▸ hxj)
  · rintro (hp | hn)
    · refine ⟨_, ?_, hp⟩
      exact (P.vertex_mem_edgeSet_iff hP hinj i _).mpr
        (Or.inr (Equiv.apply_symm_apply _ _).symm)
    · exact ⟨i, (P.vertex_mem_edgeSet_iff hP hinj i i).mpr (Or.inl rfl), hn⟩

/-- Near a nonvertex point of a simple simplicial polygon, the
boundary is its unique containing edge. See Erickson pp. 2--3
and M76 derivation 98. -/
theorem eventually_boundary_iff_single_edge (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) {q : E}
    (hqv : q ∉ range P) {i : Fin (n + 3)} (hqi : q ∈ P.edgeSet ℝ i) :
    ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ x ∈ P.edgeSet ℝ i := by
  filter_upwards [P.eventually_boundary_iff_incident_edges q] with x hx
  rw [hx]
  constructor
  · rintro ⟨j, hqj, hxj⟩
    have hji := P.eq_of_mem_edgeSets_of_not_vertex hP hinj hqv hqj hqi
    exact hji ▸ hxj
  · intro hxi
    exact ⟨i, hqi, hxi⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineBasisEquivalence
section
/-!
# Affine equivalence matching two labelled affine bases

The linear equivalence of difference bases, conjugated by basepoint
translations, matches all affine basis points. This supplies corner
coordinates for the local polygon models of Erickson, Simple
Polygons, Section 1.2, pp. 2--3. See M76 derivation 98.
-/

set_option autoImplicit false

open Affine

/-- Matching labelled affine bases extend to an affine equivalence.
An explicit base index also covers singleton bases without a choice
of a distinguished point. See M76 derivation 98. -/
theorem AffineBasis.exists_affineEquiv_map {ι K V W P Q : Type*}
    [Ring K] [AddCommGroup V] [Module K V] [AffineSpace V P]
    [AddCommGroup W] [Module K W] [AffineSpace W Q]
    (b : AffineBasis ι K P) (c : AffineBasis ι K Q) (i₀ : ι) :
    ∃ e : P ≃ᵃ[K] Q, ∀ i, e (b i) = c i := by
  classical
  let L := (b.basisOf i₀).equiv (c.basisOf i₀) (Equiv.refl _)
  let e : P ≃ᵃ[K] Q := (AffineEquiv.vaddConst K (b i₀)).symm.trans
    (L.toAffineEquiv.trans (AffineEquiv.vaddConst K (c i₀)))
  refine ⟨e, ?_⟩
  intro i
  change L (b i -ᵥ b i₀) +ᵥ c i₀ = c i
  by_cases hi : i = i₀
  · subst i
    simp only [vsub_self, map_zero, zero_vadd]
  · rw [← b.basisOf_apply i₀ ⟨i, hi⟩]
    change (b.basisOf i₀).equiv (c.basisOf i₀) (Equiv.refl _) (b.basisOf i₀ ⟨i, hi⟩)
      +ᵥ c i₀ = c i
    rw [Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply, AffineBasis.basisOf_apply, vsub_vadd]
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.PlanarCornerCoordinates
section
/-!
# Affine coordinates for independent planar corners

An independent adjacent triple is affinely equivalent to the
reference V-shaped triple, retaining all three labelled points.
See Erickson, Simple Polygons, pp. 2--3 and M76 derivation 98.
-/

set_option autoImplicit false

open Set

private theorem independent_reference_corner :
    AffineIndependent ℝ ![((-1 : ℝ), (1 : ℝ)), (0, 0), (1, 1)] := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(1 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
  · norm_num
  · simp [S]
  · simp [S]
  · simp [S]

/-- Any independent planar triple admits continuous affine
coordinates sending its center to zero and its neighbors to
the two unit-height corners. See M76 derivation 98. -/
theorem AffineIndependent.exists_planar_corner_coordinates {a b c : ℝ × ℝ}
    (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ e : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ), e a = (-1, 1) ∧ e b = (0, 0) ∧ e c = (1, 1) := by
  let B : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨![a, b, c], h,
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let C : AffineBasis (Fin 3) ℝ (ℝ × ℝ) :=
    ⟨![(-1, 1), (0, 0), (1, 1)], independent_reference_corner,
      independent_reference_corner.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [Module.finrank_prod])⟩
  obtain ⟨e, he⟩ := B.exists_affineEquiv_map C 1
  exact ⟨e.toContinuousAffineEquiv, he 0, he 1, he 2⟩

/-- In the interior horizontal strip, the two reference corner
segments are exactly the graph of absolute value. See Erickson
pp. 2--3 and M76 derivation 98. -/
theorem mem_reference_corner_iff {q : ℝ × ℝ} (hq : |q.1| < 1) :
    q ∈ segment ℝ (-1, 1) (0, 0) ∪ segment ℝ (0, 0) (1, 1) ↔ q.2 = |q.1| := by
  rw [mem_union, PlanarSegment.mem_segment_iff (by norm_num : (-1 : ℝ) ≠ 0),
    PlanarSegment.mem_segment_iff (by norm_num : (0 : ℝ) ≠ 1)]
  have hx := abs_lt.mp hq
  norm_num [PlanarSegment.height, AffineMap.lineMap_apply_module', uIcc_of_le] at ⊢
  by_cases hneg : q.1 ≤ 0
  · rw [abs_of_nonpos hneg]
    constructor
    · rintro (h | h)
      · linarith [h.2]
      · have hz : q.1 = 0 := le_antisymm hneg h.1.1
        simpa only [hz, neg_zero] using h.2
    · intro h
      exact Or.inl ⟨⟨hx.1.le, hneg⟩, by linarith⟩
  · have hpos := lt_of_not_ge hneg
    rw [abs_of_nonneg hpos.le]
    constructor
    · rintro (h | h)
      · exact (hneg h.1.2).elim
      · exact h.2
    · intro h
      exact Or.inr ⟨⟨hpos.le, hx.2.le⟩, h⟩
end
