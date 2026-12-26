-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL013

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.FinitePureCoverage
section
/-!
# Local coverage by finite pure complexes

A convex open region meeting a finite pure full-dimensional complex
is covered by it when all facets meeting that region have two full
cofaces. The proof removes the affine spans of the smaller skeleton
and applies connectedness of their complement. See Cairns 1940,
pp. 804--806 and M76 derivation 69.
-/

set_option autoImplicit false

open Set
open scoped Topology

namespace Geometry.SimplicialComplex

section Incidence

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Two distinct cofaces of dimension `n` contain the specified
finite face. Cardinality counts vertices, so the cofaces have
`n + 1` vertices. See Cairns pp. 804--806 and M76 derivation 69. -/
def HasTwoFullCofaces (K : SimplicialComplex 𝕜 E) (n : ℕ) (s : Finset E) : Prop :=
  ∃ t ∈ K.faces, ∃ u ∈ K.faces,
    s ⊆ t ∧ s ⊆ u ∧ t.card = n + 1 ∧ u.card = n + 1 ∧ t ≠ u

end Incidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A convex open region meeting a pure finite complex is
covered whenever every facet meeting the region has two full
cofaces. See Cairns pp. 804--806 and M76 derivation 69. -/
theorem covers_convex_open_of_paired_facets (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ E + 1)
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hmeet : (U ∩ K.space).Nonempty)
    (hpair : ∀ s ∈ K.faces, s.card = Module.finrank ℝ E →
      (convexHull ℝ (s : Set E) ∩ U).Nonempty →
        K.HasTwoFullCofaces (Module.finrank ℝ E) s) : U ⊆ K.space := by
  classical
  let S : Set (Finset E) := {s | s ∈ K.faces ∧ s.card < Module.finrank ℝ E}
  have hS : S.Finite := hfinite.subset (fun _ hs => hs.1)
  let : Finite S := hS.to_subtype
  let A : S → AffineSubspace ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  have hA : ∀ s, Module.finrank ℝ (A s).direction + 1 < Module.finrank ℝ E := by
    intro s
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces s.property.1)
    have hc : s.val.card = (s.val.card - 1) + 1 := by omega
    change Module.finrank ℝ (affineSpan ℝ (s.val : Set E)).direction + 1 < _
    rw [K.finrank_faceDirection_of_card s.property.1 hc]
    have hslt := s.property.2
    omega
  have hmeetint : (U ∩ interior K.space).Nonempty := by
    obtain ⟨x, hxU, hxK⟩ := hmeet
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxK
    obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
    let b := (K.indep ht).affineBasisOfCard htcard
    have hnonempty : (interior (convexHull ℝ (t : Set E))).Nonempty := by
      apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      simpa [b] using b.tot
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst hxs
    have hxcl : x ∈ closure (interior (convexHull ℝ (t : Set E))) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hnonempty]
      exact subset_closure hxt
    obtain ⟨y, hyU, hyint⟩ := mem_closure_iff.mp hxcl U hU hxU
    exact ⟨y, hyU, interior_mono (K.convexHull_subset_space ht) hyint⟩
  apply (K.isCompact_space_of_finite hfinite).isClosed.covers_of_interior_off_affineSubspaces
    hU hconv hmeetint A hA
  intro x hxU hxK hxA
  obtain ⟨s, hs, hxs⟩ := K.exists_face_intrinsicInterior_of_finite hfinite hxK
  have hscard : Module.finrank ℝ E ≤ s.card := by
    by_contra h
    have hsmall : s ∈ S := ⟨hs, not_le.mp h⟩
    apply hxA
    exact mem_iUnion.mpr ⟨⟨s, hsmall⟩,
      convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs)⟩
  obtain ⟨v, hv, hsv, hvcard⟩ := hpure s hs
  have hsle := Finset.card_le_card hsv
  by_cases hsfull : s.card = Module.finrank ℝ E + 1
  · exact K.mem_interior_space_of_full_face hs hsfull hxs
  · have hsfacet : s.card = Module.finrank ℝ E := by omega
    obtain ⟨t, ht, u, hu, hst, hsu, htcard, hucard, htu⟩ :=
      hpair s hs hsfacet ⟨x, intrinsicInterior_subset hxs, hxU⟩
    exact K.mem_interior_space_of_paired_facet hsfacet ht hu htcard hucard hst hsu htu hxs

/-- A carrier point is interior if every facet containing it
has two full cofaces. Finiteness supplies a neighborhood avoiding
all remaining facets. See Cairns pp. 804--806 and M76 derivation 69. -/
theorem mem_interior_space_of_paired_facets_at (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ E + 1)
    {x : E} (hx : x ∈ K.space)
    (hpair : ∀ s ∈ K.faces, s.card = Module.finrank ℝ E →
      x ∈ convexHull ℝ (s : Set E) → K.HasTwoFullCofaces (Module.finrank ℝ E) s) :
    x ∈ interior K.space := by
  classical
  let T := hfinite.toFinset.filter (fun s => s.card = Module.finrank ℝ E ∧
    ¬K.HasTwoFullCofaces (Module.finrank ℝ E) s)
  let B : Set E := ⋃ s ∈ T, convexHull ℝ (s : Set E)
  have hB : IsClosed B :=
    (T.finite_toSet.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxB : x ∉ B := by
    intro h
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp h
    obtain ⟨hsK, hcard, hnot⟩ := Finset.mem_filter.mp hs
    exact hnot (hpair s (hfinite.mem_toFinset.mp hsK) hcard hxs)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hxB)
  have hcover : Metric.ball x r ⊆ K.space := by
    apply K.covers_convex_open_of_paired_facets hfinite hpure Metric.isOpen_ball
      (convex_ball x r) ⟨x, Metric.mem_ball_self hr, hx⟩
    intro s hs hcard hmeet
    by_contra hnot
    obtain ⟨y, hyface, hyball⟩ := hmeet
    apply hball hyball
    exact mem_iUnion₂.mpr ⟨s,
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hs, hcard, hnot⟩, hyface⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hcover)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.ProjectedPureCoverage
section
/-!
# Local coverage in an embedded linear image

An injective carrier projection preserves full cofaces, their
distinctness and the containing facets of a point. The local pure
complex theorem therefore supplies image interior. See Cairns 1940,
pp. 804--806 and M76 derivation 70.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A linear embedding of a finite pure carrier has interior
at the image of a point with paired containing facets. Full faces
have target dimension plus one vertices. See Cairns pp. 804--806
and M76 derivation 70. -/
theorem mem_interior_linearImage_of_paired_facets_at (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (Q : E →L[ℝ] F) (hinj : InjOn Q K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ F + 1)
    {x : E} (hx : x ∈ K.space)
    (hpair : ∀ s ∈ K.faces, s.card = Module.finrank ℝ F →
      x ∈ convexHull ℝ (s : Set E) → K.HasTwoFullCofaces (Module.finrank ℝ F) s) :
    Q x ∈ interior (Q '' K.space) := by
  classical
  let L := K.embeddedLinearImage Q hinj
  have hfaces : L.faces = (fun s : Finset E => s.image Q) '' K.faces :=
    K.embeddedLinearImage_faces Q hinj
  have hspace : L.space = Q '' K.space := K.embeddedLinearImage_space Q hinj
  have hcard : ∀ s ∈ K.faces, (s.image Q).card = s.card := fun s hs =>
    Finset.card_image_of_injOn (hinj.mono (K.subset_space hs))
  have hfacesinj : InjOn (fun s : Finset E => s.image Q) K.faces := by
    intro s hs t ht he
    apply Finset.coe_injective
    apply (hinj.image_eq_image_iff (K.subset_space hs) (K.subset_space ht)).mp
    simpa only [Finset.coe_image] using congrArg (fun r : Finset F => (r : Set F)) he
  have hLfinite : L.faces.Finite := by
    rw [hfaces]
    exact hfinite.image _
  have hLpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ F + 1 := by
    intro s hs
    rw [hfaces] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨w, hw, hvw, hwcard⟩ := hpure v hv
    refine ⟨w.image Q, hfaces ▸ mem_image_of_mem _ hw, Finset.image_subset_image hvw, ?_⟩
    rw [hcard w hw]
    exact hwcard
  have hxL : Q x ∈ L.space := hspace ▸ mem_image_of_mem Q hx
  have hresult := L.mem_interior_space_of_paired_facets_at hLfinite hLpure hxL
  rw [hspace] at hresult
  apply hresult
  intro s hs hsCard hxs
  rw [hfaces] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  have hvcard : v.card = Module.finrank ℝ F := by
    rwa [hcard v hv] at hsCard
  have hxv : x ∈ convexHull ℝ (v : Set E) := by
    rw [Finset.coe_image] at hxs
    have himage : Q '' convexHull ℝ (v : Set E) = convexHull ℝ (Q '' (v : Set E)) := by
      simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
        Q.toLinearMap.toAffineMap.image_convexHull (v : Set E)
    rw [← himage] at hxs
    obtain ⟨y, hyv, hyx⟩ := hxs
    have he := hinj (K.convexHull_subset_space hv hyv) hx hyx
    exact he ▸ hyv
  obtain ⟨t, ht, u, hu, hvt, hvu, htcard, hucard, htu⟩ := hpair v hv hvcard hxv
  refine ⟨t.image Q, hfaces ▸ mem_image_of_mem _ ht,
    u.image Q, hfaces ▸ mem_image_of_mem _ hu,
    Finset.image_subset_image hvt, Finset.image_subset_image hvu, ?_, ?_, ?_⟩
  · rw [hcard t ht]
    exact htcard
  · rw [hcard u hu]
    exact hucard
  · exact fun he => htu (hfacesinj ht hu he)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialFrontierAttachment
section
/-!
# Frontier and intersection conditions for finite simplex attachment

The intrinsic frontier is covered by proper faces, and a distinct
face of no larger dimension meets a new face only there. These are
the geometric hypotheses of Cairns' finite recurrence, pp. 803--805;
see M76 derivation 64.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every intrinsic-boundary point of a face lies in a nonempty
proper face of the complex. See Cairns pp. 803--805 and M76 derivation 64. -/
theorem exists_properFace_of_mem_intrinsicFrontier (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) :
    ∃ t ∈ K.faces, t ⊂ s ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨i, hi, hxi⟩ :=
    (AffineIndependent.mem_intrinsicFrontier_convexHull_finset
      (K.nonempty_of_mem_faces hs) (K.indep hs) x).mp hx
  have hne : (s.erase i).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hxi
  exact ⟨s.erase i, K.down_closed hs (Finset.erase_subset i s) hne,
    Finset.erase_ssubset hi, hxi⟩

/-- Distinct faces of no larger cardinality meet the new face
only in its intrinsic frontier. See Cairns pp. 803--805 and
M76 derivation 64. -/
theorem inter_subset_intrinsicFrontier_of_card_le (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hne : t ≠ s) (hcard : t.card ≤ s.card) :
    convexHull ℝ (t : Set E) ∩ convexHull ℝ (s : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  have hproper : t ∩ s ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro he
    have hst : s ⊆ t := he ▸ Finset.inter_subset_left
    exact hne (Finset.eq_of_subset_of_card_le hst hcard).symm
  intro x hx
  apply (K.indep hs).convexHull_subset_intrinsicFrontier hproper
  simpa only [Finset.coe_inter] using K.inter_subset_convexHull ht hs hx

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.ClosedStarProjectionCoverage
section
/-!
# Local coverage for projections of closed face stars

Intrinsic-interior central points force every containing face to
contain the central face. Full cofaces and paired facets then stay
inside its closed star. See Cairns 1940, pp. 804--806 and M76
derivation 70.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

section Incidence

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]

/-- A two-vertex face link supplies two distinct full cofaces
of the central facet. See Cairns pp. 804--807 and M76 derivation 70. -/
theorem hasTwoFullCofaces_of_faceLink_ncard_eq_two (K : SimplicialComplex 𝕜 E)
    {s : Finset E} {n : ℕ} (hcard : s.card = n)
    (hlink : (K.faceLink s).vertices.ncard = 2) : K.HasTwoFullCofaces n s := by
  classical
  obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp hlink
  have hp : p ∈ (K.faceLink s).vertices := by rw [he]; exact Or.inl rfl
  have hq : q ∈ (K.faceLink s).vertices := by rw [he]; exact Or.inr rfl
  have hps := (K.faceLink_vertices_subset s hp).2
  have hqs := (K.faceLink_vertices_subset s hq).2
  have hpt : insert p s ∈ K.faces := by
    simpa only [Finset.union_singleton] using hp.2.2
  have hqu : insert q s ∈ K.faces := by
    simpa only [Finset.union_singleton] using hq.2.2
  refine ⟨insert p s, hpt, insert q s, hqu,
    Finset.subset_insert p s, Finset.subset_insert q s, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hps, hcard]
  · rw [Finset.card_insert_of_notMem hqs, hcard]
  · intro h
    have hp' : p ∈ insert q s := h ▸ Finset.mem_insert_self p s
    exact (Finset.mem_insert.mp hp').elim hpq hps

end Incidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any face hull containing a relative-interior point of
another face contains that whole face. See Cairns pp. 804--806
and M76 derivation 70. -/
theorem subset_of_mem_intrinsicInterior_face (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  by_contra hsub
  have hproper : s ∩ t ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun he => hsub (he ▸ Finset.inter_subset_right)⟩
  have hxi : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      K.inter_subset_convexHull hs ht ⟨intrinsicInterior_subset hxs, hxt⟩
  have hfront := (K.indep hs).convexHull_subset_intrinsicFrontier hproper hxi
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hfront
  exact hfront.2 hxs

variable {F : Type*} [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An embedded linear projection of a pure closed face star
contains a target neighborhood of each relative-interior central
point. Pairing is required only for facets containing the central
face. See Cairns pp. 804--806 and M76 derivation 70. -/
theorem mem_interior_linearImage_closedFaceStar (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces,
      t ⊆ u ∧ u.card = Module.finrank ℝ F + 1)
    {s : Finset E} (hs : s ∈ K.faces)
    (hpair : ∀ t ∈ K.faces, s ⊆ t → t.card = Module.finrank ℝ F →
      K.HasTwoFullCofaces (Module.finrank ℝ F) t)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (Q : E →L[ℝ] F) (hinj : InjOn Q (K.closedFaceStar s).space) :
    Q x ∈ interior (Q '' (K.closedFaceStar s).space) := by
  classical
  have hpureStar : ∀ t ∈ (K.closedFaceStar s).faces,
      ∃ u ∈ (K.closedFaceStar s).faces, t ⊆ u ∧ u.card = Module.finrank ℝ F + 1 := by
    intro t ht
    obtain ⟨u, hu, hstu, hucard⟩ := hpure (s ∪ t) ht.2
    have hsu : s ⊆ u := Finset.subset_union_left.trans hstu
    have htu : t ⊆ u := Finset.subset_union_right.trans hstu
    refine ⟨u, ⟨hu, ?_⟩, htu, hucard⟩
    simpa only [Finset.union_eq_right.mpr hsu] using hu
  have hsStar : s ∈ (K.closedFaceStar s).faces :=
    ⟨hs, by simpa only [Finset.union_self] using hs⟩
  have hxStar : x ∈ (K.closedFaceStar s).space :=
    convexHull_subset_space hsStar (intrinsicInterior_subset hx)
  apply (K.closedFaceStar s).mem_interior_linearImage_of_paired_facets_at
    (finite_closedFaceStar_faces hfinite s) Q hinj hpureStar hxStar
  intro t ht htcard hxt
  have hst := K.subset_of_mem_intrinsicInterior_face hs ht.1 hx hxt
  obtain ⟨u, hu, v, hv, htu, htv, hucard, hvcard, huv⟩ := hpair t ht.1 hst htcard
  refine ⟨u, ⟨hu, ?_⟩, v, ⟨hv, ?_⟩, htu, htv, hucard, hvcard, huv⟩
  · simpa only [Finset.union_eq_right.mpr (hst.trans htu)] using hu
  · simpa only [Finset.union_eq_right.mpr (hst.trans htv)] using hv

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.ClosedStarCarrierNeighborhood
section
/-!
# Closed stars are neighborhoods of their central relative interiors

The finite union of all noncontaining face hulls misses an
intrinsic-interior central point. Its complement is the required
carrier neighborhood. See Cairns 1940, pp. 804--806 and M76
derivations 66, 70.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A closed face star is a carrier neighborhood at every
intrinsic-interior point of its central face. See Cairns
pp. 804--806 and M76 derivations 66, 70. -/
theorem closedFaceStar_mem_nhds_of_intrinsicInterior (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    (x : K.space) (hx : (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    (Subtype.val ⁻¹' (K.closedFaceStar s).space : Set K.space) ∈ 𝓝 x := by
  classical
  let T := hfinite.toFinset.filter (fun t => ¬s ⊆ t)
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (T.finite_toSet.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxD : (x : E) ∉ D := by
    intro h
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp h
    obtain ⟨htK, hnot⟩ := Finset.mem_filter.mp ht
    exact hnot (K.subset_of_mem_intrinsicInterior_face hs
      (hfinite.mem_toFinset.mp htK) hx hxt)
  have hnhds : (Subtype.val ⁻¹' Dᶜ : Set K.space) ∈ 𝓝 x :=
    (hD.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxD
  apply Filter.mem_of_superset hnhds
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp y.property
  have hst : s ⊆ t := by
    by_contra h
    exact hy (mem_iUnion₂.mpr ⟨t,
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr ht, h⟩, hyt⟩)
  exact convexHull_subset_space
    (show t ∈ (K.closedFaceStar s).faces from
      ⟨ht, by simpa only [Finset.union_eq_right.mpr hst] using ht⟩) hyt

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.VertexStarChartRestriction
section
/-!
# Restricting open carrier charts to closed vertex stars

A closed vertex star is a neighborhood of its vertex. A chart
defined on the entire star therefore embeds it with the vertex
mapping to an interior point of the image. See Cairns 1940,
pp. 798--799, Hamilton 1976, pp. 68--69 and M76 derivation 73.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [TopologicalSpace F]

/-- An ambient function agreeing with an open carrier chart
on a closed vertex star is injective there and maps the vertex
to the interior of the image. See Cairns pp. 798--799 and
M76 derivation 73. -/
theorem injOn_and_interior_closedStar_of_chart (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {p : E} (hp : {p} ∈ K.faces)
    (e : OpenPartialHomeomorph K.space F) (f : E → F)
    (hsource : ∀ y : K.space, (y : E) ∈ (K.closedFaceStar {p}).space → y ∈ e.source)
    (he : ∀ y : K.space, (y : E) ∈ (K.closedFaceStar {p}).space → e y = f y) :
    InjOn f (K.closedFaceStar {p}).space ∧
      f p ∈ interior (f '' (K.closedFaceStar {p}).space) := by
  have hsub : (K.closedFaceStar {p}).space ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact convexHull_subset_space hs.1 hxs
  have hpK : p ∈ K.space := convexHull_subset_space hp (by simp)
  let a : K.space := ⟨p, hpK⟩
  let S : Set K.space := Subtype.val ⁻¹' (K.closedFaceStar {p}).space
  have hS : S ∈ 𝓝 a := K.closedFaceStar_mem_nhds_of_intrinsicInterior hfinite hp a (by
    simp [a, intrinsicInterior_singleton])
  have haS : (a : E) ∈ (K.closedFaceStar {p}).space :=
    (show a ∈ S from mem_of_mem_nhds hS)
  have himage : e '' S = f '' (K.closedFaceStar {p}).space := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (he y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hsub hy⟩, hy, he ⟨y, hsub hy⟩ hy⟩
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hexy : e ⟨x, hsub hx⟩ = e ⟨y, hsub hy⟩ := by
      rw [he _ hx, he _ hy]
      exact hxy
    exact congrArg Subtype.val (e.injOn (hsource _ hx) (hsource _ hy) hexy)
  · apply mem_interior_iff_mem_nhds.mpr
    have hn := e.image_mem_nhds (hsource a haS) hS
    rwa [himage, he a haS] at hn

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.EmbeddedManifoldConditions
section
/-!
# Purity and closed-link conditions under geometric embeddings

Facewise embeddings preserve full coface cardinalities, connected
link carriers and link vertex counts. See Cairns 1940,
pp. 798--800 and M76 derivation 79.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- Embedded images preserve a prescribed full-coface cardinality.
See Cairns pp. 798--800 and M76 derivation 79. -/
theorem AffineOnFaces.embeddedImage_pure (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {n : ℕ}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n) :
    ∀ s ∈ (hf.embeddedImage hinj).faces,
      ∃ t ∈ (hf.embeddedImage hinj).faces, s ⊆ t ∧ t.card = n := by
  classical
  intro s hs
  rw [hf.embeddedImage_faces hinj] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨t, ht, hut, hcard⟩ := hpure u hu
  refine ⟨t.image f, (hf.image_mem_embeddedImage_iff hinj (K.subset_space ht)).mpr ht,
    Finset.image_subset_image hut, ?_⟩
  exact (Finset.card_image_iff.mpr (hinj.mono (K.subset_space ht))).trans hcard

variable [DecidableEq E] [DecidableEq F]

/-- Connected links remain connected under a finite face-affine
embedding. See Cairns pp. 798--800 and M76 derivation 79. -/
theorem AffineOnFaces.isConnected_embeddedImage_faceLink (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hfinite : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    (hconn : IsConnected (K.faceLink s).space) :
    IsConnected ((hf.embeddedImage hinj).faceLink (s.image f)).space := by
  rw [(hf.embeddedImage_faceLink_carrier_vertices hinj hs).1]
  have hflink : (K.faceLink s).AffineOnFaces f := fun t ht => hf t ht.1
  exact hconn.image f (hflink.continuousOn (finite_faceLink_faces hfinite s))

/-- The actual link vertex count is preserved by an embedded
image. See Cairns pp. 798--800 and M76 derivation 79. -/
theorem AffineOnFaces.ncard_embeddedImage_faceLink (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.embeddedImage hinj).faceLink (s.image f)).vertices.ncard =
      (K.faceLink s).vertices.ncard := by
  rw [(hf.embeddedImage_faceLink_carrier_vertices hinj hs).2]
  exact (hinj.mono ((K.faceLink_vertices_subset s).trans
    (sdiff_subset.trans K.vertices_subset_space))).ncard_image

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.LinkGraphIncidence
section
/-!
# Edge degrees as vertex counts of actual links

Iterated links along disjoint faces equal the link of their union.
The neighbors of an actual vertex are exactly its singleton-link
vertices. This supplies the incidence condition for cyclic normal
links in Cairns 1940, pp. 800, 802, 807; see M76 derivation 41.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]

/-- Taking successive links along disjoint finite vertex sets
equals taking the link of their union. Downward closure supplies
all intermediate cofaces.
See Cairns pp. 800, 807 and M76 derivation 41. -/
theorem faceLink_faceLink (K : SimplicialComplex 𝕜 E) (s t : Finset E)
    (hst : Disjoint s t) : (K.faceLink s).faceLink t = K.faceLink (s ∪ t) := by
  ext u
  change ((u ∈ K.faces ∧ Disjoint s u ∧ s ∪ u ∈ K.faces) ∧ Disjoint t u ∧
      (t ∪ u ∈ K.faces ∧ Disjoint s (t ∪ u) ∧ s ∪ (t ∪ u) ∈ K.faces)) ↔
    (u ∈ K.faces ∧ Disjoint (s ∪ t) u ∧ (s ∪ t) ∪ u ∈ K.faces)
  constructor
  · rintro ⟨hu, htu, hstu⟩
    exact ⟨hu.1, Finset.disjoint_union_left.mpr ⟨hu.2.1, htu⟩,
      by simpa only [Finset.union_assoc] using hstu.2.2⟩
  · rintro ⟨hu, hsu, hstu⟩
    obtain ⟨hsu, htu⟩ := Finset.disjoint_union_left.mp hsu
    have hne := K.nonempty_of_mem_faces hu
    refine ⟨⟨hu, hsu, ?_⟩, htu, ?_, Finset.disjoint_union_right.mpr ⟨hst, hsu⟩, ?_⟩
    · exact K.down_closed hstu
        (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl u))
        (Finset.union_nonempty.mpr (Or.inr hne))
    · exact K.down_closed hstu
        (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl u))
        (Finset.union_nonempty.mpr (Or.inr hne))
    · simpa only [Finset.union_assoc] using hstu

/-- Two actual vertices are adjacent exactly when the second is
a vertex of the first vertex's link.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem edgeGraph_adj_iff_mem_faceLink (K : SimplicialComplex 𝕜 E) (u v : K.vertices) :
    K.vertexAbstractComplex.edgeGraph.Adj u v ↔ v.val ∈ (K.faceLink {u.val}).vertices := by
  change (u ≠ v ∧ ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces) ↔
    ({v.val} ∈ K.faces ∧ Disjoint ({u.val} : Finset E) {v.val} ∧
      ({u.val} : Finset E) ∪ {v.val} ∈ K.faces)
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
    Finset.singleton_union, Finset.disjoint_singleton_left, Finset.mem_singleton]
  constructor
  · rintro ⟨huv, hface⟩
    exact ⟨v.property, fun h => huv (Subtype.ext h), hface⟩
  · rintro ⟨_, huv, hface⟩
    exact ⟨fun h => huv (congrArg Subtype.val h), hface⟩

/-- Forgetting actual-vertex subtype labels maps the entire
neighbor set onto the singleton-link vertex set.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem image_edgeGraph_neighborSet (K : SimplicialComplex 𝕜 E) (u : K.vertices) :
    Subtype.val '' K.vertexAbstractComplex.edgeGraph.neighborSet u =
      (K.faceLink {u.val}).vertices := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (K.edgeGraph_adj_iff_mem_faceLink u v).mp hv
  · intro hx
    let v : K.vertices := ⟨x, (K.faceLink_vertices_subset {u.val} hx).1⟩
    exact ⟨v, (K.edgeGraph_adj_iff_mem_faceLink u v).mpr hx, rfl⟩

/-- The neighbor count is the number of actual singleton-link
vertices, with the same convention for infinite sets on both sides.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem ncard_edgeGraph_neighborSet (K : SimplicialComplex 𝕜 E) (u : K.vertices) :
    (K.vertexAbstractComplex.edgeGraph.neighborSet u).ncard =
      (K.faceLink {u.val}).vertices.ncard := by
  rw [← K.image_edgeGraph_neighborSet u, ncard_image_of_injective _ Subtype.val_injective]

/-- Degree at a vertex of a face link equals the vertex count
of the enlarged-face link in the original complex.
See Cairns pp. 800, 807 and M76 derivation 41. -/
theorem ncard_faceLink_edgeGraph_neighborSet (K : SimplicialComplex 𝕜 E)
    (s : Finset E) (u : (K.faceLink s).vertices) :
    ((K.faceLink s).vertexAbstractComplex.edgeGraph.neighborSet u).ncard =
      (K.faceLink (s ∪ {u.val})).vertices.ncard := by
  rw [(K.faceLink s).ncard_edgeGraph_neighborSet u,
    K.faceLink_faceLink s {u.val} u.property.2.1]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceLinkCofaceCount
section
/-!
# Link vertices count cofaces with one additional vertex

Insertion gives an actual bijection, with no finiteness or
purity assumption. See Cairns 1940, pp. 800--802, Alexander
1924, pp. 6--8 and M76 derivation 268.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]

/-- The link along a singleton is the actual vertex link.
See Cairns pp. 800--802 and M76 derivation 268. -/
theorem faceLink_singleton_eq_link (K : SimplicialComplex 𝕜 E) (q : E) :
    K.faceLink {q} = K.link q := by
  ext t
  change (t ∈ K.faces ∧ Disjoint ({q} : Finset E) t ∧ {q} ∪ t ∈ K.faces) ↔
    (t ∈ K.faces ∧ q ∉ t ∧ insert q t ∈ K.faces)
  simp only [Finset.disjoint_singleton_left, Finset.singleton_union]

/-- Inserting a link vertex counts exactly the cofaces whose
cardinality is one larger than the central face. Infinite
sets use the same `ncard` convention on both sides. See
Cairns pp. 800--802 and M76 derivation 268. -/
theorem ncard_faceLink_vertices_eq_cofaces (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    (K.faceLink s).vertices.ncard =
      {t : Finset E | t ∈ K.faces ∧ t.card = s.card + 1 ∧ s ⊆ t}.ncard := by
  apply ncard_congr (fun v _ => insert v s)
  · intro v hv
    have hvs : v ∉ s := (K.faceLink_vertices_subset s hv).2
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hvs], Finset.subset_insert v s⟩
    simpa only [Finset.union_singleton] using hv.2.2
  · intro v w hv _ h
    have hvs : v ∉ s := (K.faceLink_vertices_subset s hv).2
    have hvmem : v ∈ insert w s := h ▸ Finset.mem_insert_self v s
    exact (Finset.mem_insert.mp hvmem).resolve_right hvs
  · rintro t ⟨ht, htc, hst⟩
    have hdiff : (t \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hst, htc]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
    have hvmem : v ∈ t \ s := hv.symm ▸ Finset.mem_singleton_self v
    have hvt := (Finset.mem_sdiff.mp hvmem).1
    have hvs := (Finset.mem_sdiff.mp hvmem).2
    have heq : insert v s = t := by
      rw [← Finset.singleton_union, ← hv, Finset.sdiff_union_of_subset hst]
    refine ⟨v, ?_, heq⟩
    refine ⟨K.down_closed ht (Finset.singleton_subset_iff.mpr hvt)
      (Finset.singleton_nonempty v), Finset.disjoint_singleton_right.mpr hvs, ?_⟩
    simpa only [Finset.union_singleton, heq] using ht

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.EmbeddedVertexIncidence
section
/-!
# Vertex stars and coface counts under embedded images

Singleton face stars and links are the actual vertex stars and
links. Their exact image formulas, and the link-vertex/coface
bijection, transport the incidence required by ordinary-star
charts. See Hudson 1969, pp. 15--17 and M76 derivation 271.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

section Algebraic

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]

/-- A singleton closed face star is its vertex's closed star.
See Hudson pp. 8--9 and M76 derivation 271. -/
theorem closedFaceStar_singleton_eq_closedStar (K : SimplicialComplex 𝕜 E) (p : E) :
    K.closedFaceStar {p} = K.closedStar p := by
  ext t
  change (t ∈ K.faces ∧ {p} ∪ t ∈ K.faces) ↔
    (t ∈ K.faces ∧ insert p t ∈ K.faces)
  rw [Finset.singleton_union]

end Algebraic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq E] [DecidableEq F] {K : SimplicialComplex ℝ E} {f : E → F}

/-- The actual image vertex star is the image of its original
closed star. See Hudson pp. 15--17 and M76 derivation 271. -/
theorem AffineOnFaces.embeddedImage_closedStar_space (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {p : E} (hp : {p} ∈ K.faces) :
    ((hf.embeddedImage hinj).closedStar (f p)).space = f '' (K.closedStar p).space := by
  simpa only [Finset.image_singleton, closedFaceStar_singleton_eq_closedStar] using
    hf.embeddedImage_closedFaceStar_space hinj hp

/-- The actual image vertex link is the image of its original
link. See Hudson pp. 15--17 and M76 derivation 271. -/
theorem AffineOnFaces.embeddedImage_link_space (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {p : E} (hp : {p} ∈ K.faces) :
    ((hf.embeddedImage hinj).link (f p)).space = f '' (K.link p).space := by
  simpa only [Finset.image_singleton, faceLink_singleton_eq_link] using
    (hf.embeddedImage_faceLink_carrier_vertices hinj hp).1

omit [DecidableEq E] [DecidableEq F] in
/-- A prescribed number of cofaces with one extra vertex is
preserved by an actual face-affine embedding. No purity or
finiteness is needed for this counting statement. See Hudson
pp. 15--17 and M76 derivation 271. -/
theorem AffineOnFaces.embeddedImage_coface_count (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {n k : ℕ}
    (hcount : ∀ s ∈ K.faces, s.card = n →
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s ⊆ t}.ncard = k) :
    ∀ s ∈ (hf.embeddedImage hinj).faces, s.card = n →
      {t : Finset F | t ∈ (hf.embeddedImage hinj).faces ∧
        t.card = n + 1 ∧ s ⊆ t}.ncard = k := by
  classical
  intro s hs hsc
  rw [hf.embeddedImage_faces hinj] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  have huimage : (u.image f).card = u.card :=
    Finset.card_image_iff.mpr (hinj.mono (K.subset_space hu))
  have huc : u.card = n := huimage.symm.trans hsc
  have hlink := hf.ncard_embeddedImage_faceLink hinj hu
  rw [(hf.embeddedImage hinj).ncard_faceLink_vertices_eq_cofaces,
    K.ncard_faceLink_vertices_eq_cofaces, hsc, huc] at hlink
  exact hlink.trans (hcount u hu huc)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.OriginalBoundaryCharts
section
/-!
# Actual planar charts on the whole original boundary stars

The original region halfspace chart restricts to its exact zero
hyperplane. Its composition with the literal boundary homeomorphism
gives an intrinsic chart on the unchanged marked boundary complex.
See PrimeReduction006, sections2--3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] [TopologicalSpace X]

/-- A complete original boundary star inherits an actual planar
chart and its literal affine projection formula. No boundary-star
interior or link premise is supplied. See PrimeReduction006. -/
theorem exists_original_boundary_star_chart
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    {R : Set X} (g : E → R) (HB : A.space ≃ₜ frontier R)
    (hHB : ∀ z : A.space, (HB z : X) = (g z : X))
    {p : E} (hp : p ∈ A.vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : V3 →ᴬ[ℝ] V2) (q : OpenPartialHomeomorph A.space V2),
      (∀ z : A.space, (z : E) ∈ (A.closedStar p).space → z ∈ q.source) ∧
      (∀ z : A.space, q z = r (B (g z))) ∧
      (A.closedStar p).AffineOnFaces (fun z => r (B (g z))) := by
  have hstar : A.closedStar p ≤ K.closedStar p :=
    fun _ hs => ⟨hAK hs.1, hAK hs.2⟩
  have hpA : p ∈ A.space := A.vertices_subset_space hp
  have hpface : {p} ∈ A.faces := hp
  have hpstar : p ∈ (A.closedStar p).space := by
    apply (A.closedStar p).convexHull_subset_space (s := {p})
    · exact ⟨hpface, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        using hpface⟩
    · simp
  have hpB := hsource (SimplicialComplex.space_subset_of_le hstar hpstar)
  have hpfront : (g p : X) ∈ frontier R := by
    rw [← hHB ⟨p, hpA⟩]
    exact (HB ⟨p, hpA⟩).property
  rcases hregion with hinterior | ⟨ell, v, hv, hhalf⟩
  · exact False.elim (hpfront.2 (interior_maximal hinterior B.open_source hpB))
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  obtain ⟨a, r, hra, har, haz⟩ :=
    ell.toAffineMap.exists_zeroLevel_coordinates (F := V2) hell (by simp)
  obtain ⟨q0, hqsource, _, hqval, _⟩ := B.exists_affine_hypersurface_chart
    ell (B.isImage_frontier_of_affine_nonneg ell hell hhalf) a r hra har haz (HB ⟨p, hpA⟩)
  let q := HB.toOpenPartialHomeomorph.trans q0
  refine ⟨r, q, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨mem_univ _, ?_⟩
    change HB z ∈ q0.source
    rw [hqsource]
    change (HB z : X) ∈ B.source
    rw [hHB]
    exact hsource (SimplicialComplex.space_subset_of_le hstar hz)
  · intro z
    change q0 (HB z) = r (B (g z))
    rw [hqval, hHB]
  · exact (show (A.closedStar p).AffineOnFaces (fun z => B (g z)) from
      fun s hs => hface s (hstar hs)).postcomp r

/-- The actual original boundary charts produce complete planar
star neighborhoods in the genuine target V2. The graph ambient
space supplies no interior assumption. See PrimeReduction006. -/
theorem original_boundary_faceAffine_vertex_stars
    (K A : SimplicialComplex ℝ E) (hA : A.faces.Finite) (hAK : A ≤ K)
    {R : Set X} (g : E → R) (HB : A.space ≃ₜ frontier R)
    (hHB : ∀ z : A.space, (HB z : X) = (g z : X))
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ p : E, {p} ∈ A.faces → ∃ f : E → V2,
      (A.closedFaceStar {p}).AffineOnFaces f ∧
      InjOn f (A.closedFaceStar {p}).space ∧
      f p ∈ interior (f '' (A.closedFaceStar {p}).space) := by
  intro p hp
  obtain ⟨B, hsource, hface, hregion⟩ := hstars p (hAK hp)
  obtain ⟨r, q, hqsource, hqval, hqface⟩ :=
    exists_original_boundary_star_chart K A hAK g HB hHB hp B hsource hface hregion
  let f : E → V2 := fun z => r (B (g z))
  have hstar : A.closedFaceStar {p} = A.closedStar p :=
    A.closedFaceStar_singleton_eq_closedStar p
  refine ⟨f, hstar.symm ▸ hqface, ?_⟩
  exact A.injOn_and_interior_closedStar_of_chart hA hp q f
    (fun z hz => hqsource z (hstar ▸ hz)) (fun z _ => hqval z)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.BoundedRegionConvexTriangulation
section
/-!
# Purity of finite triangulations of convex bodies

The full-dimensional faces form a closed carrier containing the
body's interior away from finitely many proper affine subspaces.
Density then proves coverage and purity. This supplies the
convex-model input for finite PL interior openness in the collar
removal construction. See Cairns 1940, pp. 804--806, Hudson 1969,
pp. 5, 60--61 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Full-dimensional faces cover the closure of the ambient
interior of any finite carrier. No convexity of the whole
carrier is required. See Cairns pp. 804--806, Hudson p. 5
and M76 derivations 247, 258. -/
theorem exists_full_face_of_mem_closure_interior (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {x : E} (hx : x ∈ closure (interior K.space)) :
    ∃ s ∈ K.faces, s.card = Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) := by
  classical
  let S : Set (Finset E) :=
    {s | s ∈ K.faces ∧ affineSpan ℝ (s : Set E) ≠ ⊤}
  have hS : S.Finite := hK.subset (fun _ hs => hs.1)
  let : Finite S := hS.to_subtype
  let A : S → AffineSubspace ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  have hproper : ∀ s, A s ≠ ⊤ := fun s => s.property.2
  let T : Set (Finset E) :=
    {s | s ∈ K.faces ∧ affineSpan ℝ (s : Set E) = ⊤}
  have hT : T.Finite := hK.subset (fun _ hs => hs.1)
  let P : Set E := ⋃ s ∈ T, convexHull ℝ (s : Set E)
  have hP : IsClosed P :=
    (hT.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have havoid : interior K.space \ ⋃ s, (A s : Set E) ⊆ P := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp (interior_subset hy.1)
    have hspan : affineSpan ℝ (s : Set E) = ⊤ := by
      by_contra hnot
      exact hy.2 (mem_iUnion.mpr
        ⟨⟨s, hs, hnot⟩, convexHull_subset_affineSpan _ hys⟩)
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, hspan⟩, hys⟩
  have hclosure : interior K.space ⊆
      closure (interior K.space \ ⋃ s, (A s : Set E)) := by
    simpa only [sdiff_eq_compl_inter, inter_comm] using
      (AffineSubspace.dense_compl_iUnion A hproper).open_subset_closure_inter
        isOpen_interior
  have hintP : interior K.space ⊆ P := hclosure.trans (closure_minimal havoid hP)
  have hxP : x ∈ P := closure_minimal hintP hP hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hxP
  refine ⟨s, hs.1, ?_, hxs⟩
  have hrange : range ((↑) : s → E) = (s : Set E) := by ext y; simp
  have hspan : affineSpan ℝ (range ((↑) : s → E)) = ⊤ := by
    rw [hrange]
    exact hs.2
  simpa using (K.indep hs.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hspan

/-- Every ambient-interior point of a finite geometric carrier
lies in a full-dimensional face. See Cairns pp. 804--806,
Hudson p. 5 and M76 derivation 258. -/
theorem exists_full_face_of_mem_interior (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {x : E} (hx : x ∈ interior K.space) :
    ∃ s ∈ K.faces, s.card = Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) :=
  K.exists_full_face_of_mem_closure_interior hK (subset_closure hx)

/-- Full-dimensional faces cover a finite convex carrier with
nonempty interior. See Cairns pp. 804--806, Hudson p. 5 and
M76 derivation 247. -/
theorem exists_full_face_of_mem_convex_space (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty) {x : E} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, s.card = Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) := by
  have hspace : closure (interior K.space) = K.space := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne,
      (K.isCompact_space_of_finite hK).isClosed.closure_eq]
  exact K.exists_full_face_of_mem_closure_interior hK (hspace.symm ▸ hx)

/-- Every face of a finite triangulation of a full-dimensional
convex body is contained in a full-dimensional face. Purity is
derived from the actual geometric carrier. See Cairns
pp. 804--806 and M76 derivation 247. -/
theorem exists_full_coface_of_convex_space (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  have hsne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hsne
  obtain ⟨t, ht, htcard, hxt⟩ := K.exists_full_face_of_mem_convex_space hK hcv hne
    (K.convexHull_subset_space hs (intrinsicInterior_subset hx))
  exact ⟨t, ht, K.subset_of_mem_intrinsicInterior_face hs ht hx hxt, htcard⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionIntrinsicDensity
section
/-!
# Relative-interior points near a convex face

Translate the affine span into its direction space and apply
the convex interior-density theorem there. This supplies a
relative-interior facet point inside a prescribed ambient open
neighborhood. See Cairns 1940, pp. 804--806, Hudson 1969,
pp. 5, 60--61 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every point of a finite-dimensional convex set is a limit
of its intrinsic interior. See Cairns pp. 804--806 and
M76 derivation 247. -/
theorem Convex.subset_closure_intrinsicInterior {s : Set E} (hs : Convex ℝ s) :
    s ⊆ closure (intrinsicInterior ℝ s) := by
  intro x hx
  let A := affineSpan ℝ s
  let p : A := ⟨x, subset_affineSpan ℝ s hx⟩
  let : Nonempty A := ⟨p⟩
  let e := (AffineIsometryEquiv.constVSub ℝ p).symm.toHomeomorph
  let C := e ⁻¹' ((Subtype.val : A → E) ⁻¹' s)
  let f : A.direction → E := fun v => (e v : E)
  have hcv : Convex ℝ C := hs.affine_preimage
    (A.subtype.comp (AffineIsometryEquiv.constVSub ℝ p).symm.toAffineEquiv.toAffineMap)
  have hI : f '' interior C = intrinsicInterior ℝ s := by
    change (Subtype.val ∘ e) '' interior C = _
    rw [image_comp, e.image_interior, Homeomorph.image_preimage]
    rfl
  have hne : (interior C).Nonempty := by
    rw [← image_nonempty (f := f), hI]
    exact Set.Nonempty.intrinsicInterior hs ⟨x, hx⟩
  have hpC : e.symm p ∈ C := by
    change (e (e.symm p) : E) ∈ s
    simpa only [e.apply_symm_apply] using hx
  have hcl : e.symm p ∈ closure (interior C) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hpC
  rw [← hI]
  apply image_closure_subset_closure_image
    (continuous_subtype_val.comp e.continuous)
  exact ⟨e.symm p, hcl, congrArg Subtype.val (e.apply_symm_apply p)⟩

/-- An ambient open set meeting a convex set also meets its
intrinsic interior. See Cairns pp. 804--806 and
M76 derivation 247. -/
theorem Convex.intrinsicInterior_inter_open_nonempty {s U : Set E}
    (hs : Convex ℝ s) (hU : IsOpen U) (hne : (s ∩ U).Nonempty) :
    (intrinsicInterior ℝ s ∩ U).Nonempty := by
  obtain ⟨x, hxs, hxU⟩ := hne
  obtain ⟨y, hyU, hys⟩ := mem_closure_iff.mp
    (hs.subset_closure_intrinsicInterior hxs) U hU hxU
  exact ⟨y, hys, hyU⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.InteriorFullCofaces
section
/-!
# Full cofaces near the interior of a finite geometric carrier

A simplex meeting the carrier interior has an intrinsic-interior
point there. A full face through that point contains the entire
simplex by the geometric intersection law. See Cairns 1940,
pp. 804--806, Hudson 1969, p. 5 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A face meeting the ambient interior of a finite complex
is contained in a full-dimensional coface, independently of
global carrier convexity. See Cairns pp. 804--806 and M76
derivation 258. -/
theorem exists_full_coface_of_hull_meets_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmeet : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  obtain ⟨x, hxs, hxint⟩ :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior_inter_open_nonempty
      isOpen_interior hmeet
  obtain ⟨t, ht, htcard, hxt⟩ := K.exists_full_face_of_mem_interior hK hxint
  exact ⟨t, ht, K.subset_of_mem_intrinsicInterior_face hs ht hxs hxt, htcard⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineStarPurity
section
/-!
# Purity from the actual affine Brouwer stars

Every face contains a vertex. Its image in that vertex's affine
star chart meets the ambient interior, so it has a full coface.
The injective image correspondence pulls that coface back with
its cardinality unchanged. See Cairns 1940, pp. 798--799,
804--806 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DecidableEq V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite geometric complex with face-affine vertex-star charts
whose vertex images are interior is pure in the target dimension.
No incidence or purity hypothesis is assumed. See Cairns
pp. 798--799, 804--806 and M76 derivations 258 and 272. -/
theorem exists_full_coface_of_faceAffine_vertex_stars
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hstars : ∀ p : V, {p} ∈ K.faces → ∃ a : V → E,
      (K.closedFaceStar {p}).AffineOnFaces a ∧
      InjOn a (K.closedFaceStar {p}).space ∧
      a p ∈ interior (a '' (K.closedFaceStar {p}).space)) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  classical
  intro s hs
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : {p} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, hf, hinj, hint⟩ := hstars p hp
  let S := K.closedFaceStar {p}
  have hS : S.faces.Finite := finite_closedFaceStar_faces hK {p}
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.singleton_union, hps] using hs⟩
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hf.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hintJ : a p ∈ interior J.space := by
    rw [hf.embeddedImage_space hinj]
    exact hint
  obtain ⟨t, ht, hst, htcard⟩ := J.exists_full_coface_of_hull_meets_interior hJ hsJ
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  rw [hf.embeddedImage_faces hinj] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu.1, ?_, ?_⟩
  · intro v hvs
    obtain ⟨w, hwu, hwv⟩ := Finset.mem_image.mp
      (hst (Finset.mem_image.mpr ⟨v, hvs, rfl⟩))
    have hwveq := hinj (S.subset_space hu hwu) (S.subset_space hsS hvs) hwv
    exact hwveq ▸ hwu
  · exact (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hu))).symm.trans htcard

/-- Affine star charts are a special case of the face-affine
purity theorem. See Cairns pp. 798--799, 804--806 and
M76 derivations 258 and 272. -/
theorem exists_full_coface_of_affine_vertex_stars
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hstars : ∀ p : V, {p} ∈ K.faces → ∃ a : V →ᴬ[ℝ] E,
      InjOn a (K.closedFaceStar {p}).space ∧
      a p ∈ interior (a '' (K.closedFaceStar {p}).space)) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  apply K.exists_full_coface_of_faceAffine_vertex_stars hK
  intro p hp
  obtain ⟨a, hinj, hint⟩ := hstars p hp
  exact ⟨a, (K.closedFaceStar {p}).affineOnFaces_affine a, hinj, hint⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.BoundedRegionConvexFacets
section
/-!
# Paired interior facets of a convex triangulation

At an interior point of a facet, a neighborhood avoids every
noncontaining simplex. A point across that facet belongs to a
second full coface. The geometric intersection law supplies
the full facet inclusion. See Cairns 1940, pp. 804--806,
Hudson 1969, pp. 5, 60--61 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A facet with an intrinsic-interior point in the ambient
interior of any finite triangulation has two full cofaces.
See Cairns pp. 804--806 and M76 derivations 247, 258. -/
theorem hasTwoFullCofaces_of_mem_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E) {x : E}
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxint : x ∈ interior K.space) :
    K.HasTwoFullCofaces (Module.finrank ℝ E) s := by
  classical
  obtain ⟨t, ht, hst, htcard⟩ :=
    K.exists_full_coface_of_hull_meets_interior hK hs
      ⟨x, intrinsicInterior_subset hxs, hxint⟩
  obtain ⟨p, hps, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hst (show s.card + 1 = t.card by omega))
  have hptmem : p ∈ t := by rw [← hpt]; exact Finset.mem_insert_self p s
  let i : t := ⟨p, hptmem⟩
  let b : AffineBasis t ℝ E := (K.indep ht).affineBasisOfCard htcard
  have hcoord : EqOn (b.coord i) (AffineMap.const ℝ E 0) (s : Set E) := by
    intro v hv
    have hiv : i ≠ (⟨v, hst hv⟩ : t) := by
      intro he
      have hpv : p = v := congrArg Subtype.val he
      exact hps (hpv.symm ▸ hv)
    change b.coord i (b ⟨v, hst hv⟩) = 0
    exact b.coord_apply_ne hiv
  have hxi : b.coord i x = 0 := AffineMap.eqOn_affineSpan hcoord
    (convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs))
  let T : Set (Finset E) := {u | u ∈ K.faces ∧ x ∉ convexHull ℝ (u : Set E)}
  have hT : T.Finite := hK.subset (fun _ hu => hu.1)
  let B : Set E := ⋃ u ∈ T, convexHull ℝ (u : Set E)
  have hB : IsClosed B :=
    (hT.isCompact_biUnion (fun u _ => u.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxB : x ∉ B := by
    intro hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    exact hu.2 hxu
  let U := interior K.space \ B
  have hU : IsOpen U := isOpen_interior.sdiff hB
  have hxU : x ∈ U := ⟨hxint, hxB⟩
  have hxrel : x ∈ intrinsicInterior ℝ U :=
    interior_subset_intrinsicInterior (hU.interior_eq.symm ▸ hxU)
  have hdir : x - b i ∈ (affineSpan ℝ U).direction := by
    rw [hU.affineSpan_eq_top ⟨x, hxU⟩, AffineSubspace.direction_top]
    trivial
  obtain ⟨r, hr, hrU⟩ := exists_pos_smul_add_mem_of_intrinsicInterior hxrel hdir
  let z := r • (x - b i) + x
  have hzi : b.coord i z = -r := by
    change b.coord i (r • (x -ᵥ b i) +ᵥ x) = -r
    rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub,
      hxi, b.coord_apply_eq]
    simp
  obtain ⟨u, hu, hucard, hzu⟩ := K.exists_full_face_of_mem_interior hK hrU.1
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    by_contra hnot
    exact hrU.2 (mem_iUnion₂.mpr ⟨u, ⟨hu, hnot⟩, hzu⟩)
  have hsu : s ⊆ u := K.subset_of_mem_intrinsicInterior_face hs hu hxs hxu
  refine ⟨t, ht, u, hu, hst, hsu, htcard, hucard, ?_⟩
  intro htu
  have hzt : z ∈ convexHull ℝ (range b) := by
    simpa only [b, AffineIndependent.range_affineBasisOfCard, htu] using hzu
  have hnonneg := (b.convexHull_eq_nonneg_coord ▸ hzt) i
  rw [hzi] at hnonneg
  linarith

/-- The convex-carrier specialization of the local paired
facet theorem. See Cairns pp. 804--806 and M76 derivation 247. -/
theorem hasTwoFullCofaces_of_intrinsicInterior_mem_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (_hcv : Convex ℝ K.space) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E) {x : E}
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxint : x ∈ interior K.space) :
    K.HasTwoFullCofaces (Module.finrank ℝ E) s :=
  K.hasTwoFullCofaces_of_mem_interior hK hs hcard hxs hxint

/-- Every facet meeting the ambient interior of a finite
convex triangulation has two full cofaces. The meeting point
may lie on a proper face of the facet. See Cairns pp. 804--806
and M76 derivation 247. -/
theorem hasTwoFullCofaces_of_hull_meets_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcv : Convex ℝ K.space) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E)
    (hmeet : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    K.HasTwoFullCofaces (Module.finrank ℝ E) s := by
  obtain ⟨x, hxs, hxint⟩ :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior_inter_open_nonempty
      isOpen_interior hmeet
  exact K.hasTwoFullCofaces_of_intrinsicInterior_mem_interior hK hcv hs hcard hxs hxint

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.InteriorFacetLinks
section
/-!
# Exact link incidence at an interior geometric facet

Two full cofaces cover an ambient neighborhood along their
common facet. Relative-interior density excludes a third one.
Thus the actual facet link has exactly two vertices. See Cairns
1940, pp. 804--807, Hudson 1969, p. 5 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- Any full coface of a facet with two distinct full cofaces
equals one of them. The proof uses their actual geometric
neighborhood and the complex intersection law. See Cairns
pp. 804--806 and M76 derivation 258. -/
theorem full_coface_eq_of_paired_facet
    (K : SimplicialComplex ℝ E) {s t u w : Finset E}
    (hscard : s.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces) (hw : w ∈ K.faces)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (hwcard : w.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (hsw : s ⊆ w) (htu : t ≠ u)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    w = t ∨ w = u := by
  have hxint := K.mem_interior_union_of_paired_facet
    hscard ht hu htcard hucard hst hsu htu hxs
  obtain ⟨y, hyw, hyint⟩ :=
    (convex_convexHull ℝ (w : Set E)).intrinsicInterior_inter_open_nonempty
      isOpen_interior ⟨x, convexHull_mono hsw (intrinsicInterior_subset hxs), hxint⟩
  rcases interior_subset hyint with hyt | hyu
  · exact Or.inl (Finset.eq_of_subset_of_card_le
      (K.subset_of_mem_intrinsicInterior_face hw ht hyw hyt) (by omega))
  · exact Or.inr (Finset.eq_of_subset_of_card_le
      (K.subset_of_mem_intrinsicInterior_face hw hu hyw hyu) (by omega))

/-- The actual link of an interior facet of a finite geometric
complex has exactly two vertices. The facet may meet the
ambient interior only at a point of one of its proper faces.
See Cairns pp. 804--807 and M76 derivation 258. -/
theorem faceLink_ncard_eq_two_of_hull_meets_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ E)
    (hmeet : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    (K.faceLink s).vertices.ncard = 2 := by
  classical
  obtain ⟨x, hxs, hxint⟩ :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior_inter_open_nonempty
      isOpen_interior hmeet
  obtain ⟨t, ht, u, hu, hst, hsu, htcard, hucard, htu⟩ :=
    K.hasTwoFullCofaces_of_mem_interior hK hs hscard hxs hxint
  obtain ⟨p, hps, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hst (show s.card + 1 = t.card by omega))
  obtain ⟨q, hqs, hqu⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hsu (show s.card + 1 = u.card by omega))
  have hpq : p ≠ q := by
    intro he
    apply htu
    rw [← hpt, ← hqu, he]
  have hpoint {v : E} (hvs : v ∉ s) (hface : insert v s ∈ K.faces) :
      v ∈ (K.faceLink s).vertices := by
    refine ⟨K.down_closed hface (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self v s)) (Finset.singleton_nonempty v), ?_, ?_⟩
    · simpa using hvs
    · simpa only [Finset.union_singleton] using hface
  have hp : p ∈ (K.faceLink s).vertices := hpoint hps (hpt.symm ▸ ht)
  have hq : q ∈ (K.faceLink s).vertices := hpoint hqs (hqu.symm ▸ hu)
  have hset : (K.faceLink s).vertices = {p, q} := by
    ext v
    constructor
    · intro hv
      have hvs : v ∉ s := (K.faceLink_vertices_subset s hv).2
      have hw : insert v s ∈ K.faces := by
        simpa only [Finset.union_singleton] using hv.2.2
      have hwcard : (insert v s).card = Module.finrank ℝ E + 1 := by
        rw [Finset.card_insert_of_notMem hvs, hscard]
      rcases K.full_coface_eq_of_paired_facet hscard ht hu hw htcard hucard hwcard
        hst hsu (Finset.subset_insert v s) htu hxs with he | he
      · have hvp : v ∈ insert p s := (he.trans hpt.symm) ▸ Finset.mem_insert_self v s
        exact Or.inl ((Finset.mem_insert.mp hvp).resolve_right hvs)
      · have hvq : v ∈ insert q s := (he.trans hqu.symm) ▸ Finset.mem_insert_self v s
        exact Or.inr ((Finset.mem_insert.mp hvq).resolve_right hvs)
    · rintro (rfl | rfl)
      · exact hp
      · exact hq
  exact ncard_eq_two.mpr ⟨p, q, hpq, hset⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.AffineStarFacetLinks
section
/-!
# Facet links from actual affine Brouwer vertex stars

A containing vertex star retains the complete link of a face.
Its affine image meets the target interior, where geometric
facet incidence gives exactly two link vertices. Injectivity
transfers that count back to the original complex. See Cairns
1940, pp. 798--800, 804--807 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

section Incidence

variable {𝕜 V : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [DecidableEq V]

/-- Restricting to the closed star of a subface preserves the
entire link of the larger face. See Cairns pp. 799--800 and
M76 derivation 258. -/
theorem closedFaceStar_faceLink_of_subset (K : SimplicialComplex 𝕜 V)
    {r s : Finset V} (hrs : r ⊆ s) :
    (K.closedFaceStar r).faceLink s = K.faceLink s := by
  ext t
  constructor
  · intro ht
    exact ⟨ht.1.1, ht.2.1, ht.2.2.1⟩
  · intro ht
    refine ⟨⟨ht.1, ?_⟩, ht.2.1, ht.2.2, ?_⟩
    · exact K.down_closed ht.2.2
        (Finset.union_subset_union hrs (Finset.Subset.refl t))
        (Finset.union_nonempty.mpr (Or.inr (K.nonempty_of_mem_faces ht.1)))
    · simpa only [← Finset.union_assoc, Finset.union_eq_right.mpr hrs] using ht.2.2

end Incidence

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DecidableEq V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite complex with actual face-affine vertex-star
charts, every target-codimension-one face has exactly two
link vertices. No separate incidence hypothesis is needed.
See Cairns pp. 798--800, 804--807 and M76 derivations 258 and 272. -/
theorem faceLink_ncard_eq_two_of_faceAffine_vertex_stars
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hstars : ∀ p : V, {p} ∈ K.faces → ∃ a : V → E,
      (K.closedFaceStar {p}).AffineOnFaces a ∧
      InjOn a (K.closedFaceStar {p}).space ∧
      a p ∈ interior (a '' (K.closedFaceStar {p}).space)) :
    ∀ s ∈ K.faces, s.card = Module.finrank ℝ E → (K.faceLink s).vertices.ncard = 2 := by
  classical
  intro s hs hscard
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : {p} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, hf, hinj, hint⟩ := hstars p hp
  let S := K.closedFaceStar {p}
  have hS : S.faces.Finite := finite_closedFaceStar_faces hK {p}
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.singleton_union, hps] using hs⟩
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hf.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hintJ : a p ∈ interior J.space := by
    rw [hf.embeddedImage_space hinj]
    exact hint
  have hcardJ : (s.image a).card = Module.finrank ℝ E :=
    (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS))).trans hscard
  have hlink := J.faceLink_ncard_eq_two_of_hull_meets_interior hJ hsJ hcardJ
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  rw [hf.ncard_embeddedImage_faceLink hinj hsS] at hlink
  exact (K.closedFaceStar_faceLink_of_subset
    (Finset.singleton_subset_iff.mpr hps)) ▸ hlink

/-- Affine star charts imply the same exact facet-link count.
See Cairns pp. 798--800, 804--807 and M76 derivations 258 and 272. -/
theorem faceLink_ncard_eq_two_of_affine_vertex_stars
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hstars : ∀ p : V, {p} ∈ K.faces → ∃ a : V →ᴬ[ℝ] E,
      InjOn a (K.closedFaceStar {p}).space ∧
      a p ∈ interior (a '' (K.closedFaceStar {p}).space)) :
    ∀ s ∈ K.faces, s.card = Module.finrank ℝ E → (K.faceLink s).vertices.ncard = 2 := by
  apply K.faceLink_ncard_eq_two_of_faceAffine_vertex_stars hK
  intro p hp
  obtain ⟨a, hinj, hint⟩ := hstars p hp
  exact ⟨a, (K.closedFaceStar {p}).affineOnFaces_affine a, hinj, hint⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceLinkGraphCoordinates
section
/-!
# Graph coordinates for the actual face-link retraction

Interpolate zero on a central face and graph coordinates at
the other vertices. The first coordinate is positive away
from the central affine span. Normalizing the second gives
a point of the actual link. See Cairns 1940, pp. 799--800,
Hudson 1969, pp. 15--17 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {s : Finset E} {g : E → ℝ × E}

/-- The off-face graph coordinate has strictly positive first
coordinate away from the central affine span. Its denominator
is therefore justified before the link normalization. See
Hudson pp. 15--17 and M76 derivation 258. -/
theorem AffineOnFaces.graph_off_face_pos (hg : K.AffineOnFaces g)
    (hgv : ∀ v ∈ K.vertices, g v = if v ∈ s then 0 else (1, v))
    {x : E} (hx : x ∈ K.space) (hxoff : x ∉ affineSpan ℝ (s : Set E)) :
    0 < (g x).1 := by
  have hvertices (v : E) (hv : v ∈ K.vertices) : g v = 0 ∨ g v = (1, v) := by
    rw [hgv v hv]
    split_ifs <;> simp
  have hnonneg := (hg.graph_vertex_bounds hvertices hx).1
  apply lt_of_le_of_ne hnonneg
  intro he
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hg t ht
  let A : E →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ E).toAffineMap.comp a.toAffineMap
  have hAv (v : E) (hv : v ∈ t) : A v = if v ∈ s then 0 else 1 := by
    have hvK : v ∈ K.vertices := by rw [vertices_eq]; exact mem_biUnion ht hv
    change (a v).1 = _
    rw [← ha (subset_convexHull ℝ _ hv), hgv v hvK]
    split_ifs <;> rfl
  have hAx : A x = 0 := by
    change (a x).1 = 0
    rw [← ha hxt]
    exact he.symm
  have hxzero := t.mem_convexHull_zero_vertices A
    (fun v hv => by rw [hAv v hv]; split_ifs <;> norm_num) hxt hAx
  apply hxoff
  apply convexHull_subset_affineSpan _ (convexHull_mono (t := (s : Set E)) ?_ hxzero)
  intro v hv
  by_contra hvs
  change v ∉ s at hvs
  have hvzero : A v = 0 := hv.2
  rw [hAv v hv.1, if_neg hvs] at hvzero
  exact one_ne_zero hvzero

/-- A normalized off-face graph value on the closed star lies
in the actual face link. The central affine span is removed
before division. See Cairns pp. 799--800, Hudson pp. 15--17
and M76 derivation 258. -/
theorem AffineOnFaces.graph_off_face_normalized_mem_link (hg : K.AffineOnFaces g)
    (hgv : ∀ v ∈ K.vertices, g v = if v ∈ s then 0 else (1, v))
    {x : E} (hx : x ∈ (K.closedFaceStar s).space)
    (hxoff : x ∉ affineSpan ℝ (s : Set E)) :
    (g x).1⁻¹ • (g x).2 ∈ (K.faceLink s).space := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  have hxK : x ∈ K.space := K.convexHull_subset_space ht.1 hxt
  have hpos := hg.graph_off_face_pos hgv hxK hxoff
  let b : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E (1 : ℝ)).prod (ContinuousAffineMap.id ℝ E)
  have hverts : g '' (t : Set E) ⊆ insert 0 (b '' ((t \ s : Finset E) : Set E)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hvK : v ∈ K.vertices := by rw [vertices_eq]; exact mem_biUnion ht.1 hv
    rw [hgv v hvK]
    by_cases hvs : v ∈ s
    · simp only [if_pos hvs]
      exact mem_insert 0 _
    · rw [if_neg hvs]
      exact mem_insert_of_mem _ ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvs⟩, rfl⟩
  have hgcone : g x ∈ convexHull ℝ (insert 0 (b '' ((t \ s : Finset E) : Set E))) := by
    apply convexHull_mono hverts
    rw [← hg.image_convexHull ht.1]
    exact ⟨x, hxt, rfl⟩
  have hgzero : g x ≠ 0 := by
    intro he
    simp only [he, Prod.fst_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  obtain ⟨y, hy, r, hr, hgr⟩ := exists_pos_smul_of_mem_convexHull_insert_zero hgcone hgzero
  change y ∈ convexHull ℝ (b.toAffineMap '' ((t \ s : Finset E) : Set E)) at hy
  rw [← b.toAffineMap.image_convexHull] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  change g x = r • (1, z) at hgr
  have hfst : (g x).1 = r := by
    simpa only [Prod.smul_fst, smul_eq_mul, mul_one] using congrArg Prod.fst hgr
  have hsnd : (g x).2 = r • z := congrArg Prod.snd hgr
  rw [hfst, hsnd, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
  rcases K.sdiff_mem_faceLink_or_empty s ht with he | hface
  · simp only [he, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hz
  · exact convexHull_subset_space hface hz

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceLinkRetraction
section
/-!
# A continuous retraction onto the actual face link

Normalize the off-face graph interpolation on the closed star
away from the central affine span. Positive segments from any
central point retain the exact link endpoint. See Cairns 1940,
pp. 799--800, Hudson 1969, pp. 15--17 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {s : Finset E} {g : E → ℝ × E}

/-- A positive segment from the central face to the actual
link has its exact off-face graph coordinate. It remains in
the closed star and outside the central affine span. See
Cairns pp. 799--800 and M76 derivation 258. -/
theorem AffineOnFaces.graph_off_face_lineMap (hg : K.AffineOnFaces g)
    (hgv : ∀ v ∈ K.vertices, g v = if v ∈ s then 0 else (1, v))
    {x y : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ (K.faceLink s).space)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    AffineMap.lineMap x y r ∈ (K.closedFaceStar s).space ∧
      AffineMap.lineMap x y r ∉ affineSpan ℝ (s : Set E) ∧
      g (AffineMap.lineMap x y r) = (r, r • y) := by
  classical
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
  let u := s ∪ t
  have hu : u ∈ K.faces := ht.2.2
  obtain ⟨a, ha⟩ := hg u hu
  have hxU : x ∈ convexHull ℝ (u : Set E) := convexHull_mono Finset.subset_union_left hx
  have hyU : y ∈ convexHull ℝ (u : Set E) := convexHull_mono Finset.subset_union_right hyt
  have hzU : AffineMap.lineMap x y r ∈ convexHull ℝ (u : Set E) :=
    (convex_convexHull ℝ _).lineMap_mem hxU hyU ⟨hr.1.le, hr.2⟩
  have hvK (v : E) (hv : v ∈ u) : v ∈ K.vertices := by
    rw [vertices_eq]
    exact mem_biUnion hu hv
  have hazero : EqOn a.toAffineMap (AffineMap.const ℝ E (0 : ℝ × E)) (s : Set E) := by
    intro v hv
    change v ∈ s at hv
    have hvU : v ∈ u := Finset.mem_union_left t hv
    change a v = 0
    rw [← ha (subset_convexHull ℝ _ hvU), hgv v (hvK v hvU), if_pos hv]
  have hzero : ∀ z ∈ affineSpan ℝ (s : Set E), a z = 0 :=
    fun z hz => AffineMap.eqOn_affineSpan hazero hz
  let b : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E (1 : ℝ)).prod (ContinuousAffineMap.id ℝ E)
  have hagraph : EqOn a.toAffineMap b.toAffineMap (t : Set E) := by
    intro v hv
    have hvU : v ∈ u := Finset.mem_union_right s hv
    have hvs : v ∉ s := fun h => Finset.disjoint_left.mp ht.2.1 h hv
    change a v = (1, v)
    rw [← ha (subset_convexHull ℝ _ hvU), hgv v (hvK v hvU), if_neg hvs]
  have hay : a y = (1, y) :=
    AffineMap.eqOn_affineSpan hagraph (convexHull_subset_affineSpan _ hyt)
  have hformula : g (AffineMap.lineMap x y r) = (r, r • y) := by
    rw [ha hzU]
    change a.toAffineMap (AffineMap.lineMap x y r) = _
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (a x) (a y) r = _
    rw [hzero x (convexHull_subset_affineSpan _ hx), hay]
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have huStar : u ∈ (K.closedFaceStar s).faces := ⟨hu, by
    simpa only [u, ← Finset.union_assoc, Finset.union_self] using hu⟩
  refine ⟨(K.closedFaceStar s).convexHull_subset_space huStar hzU, ?_, hformula⟩
  intro hzspan
  have he : (r, r • y) = (0 : ℝ × E) :=
    hformula.symm.trans ((ha hzU).trans (hzero _ hzspan))
  exact hr.1.ne' (congrArg Prod.fst he)

variable [FiniteDimensional ℝ E]

/-- The closed face star minus the central affine span has a
continuous map onto the link along every positive central
segment. This actual map is used on local punctured balls;
division occurs only where its denominator is positive.
See Cairns pp. 799--800 and M76 derivation 258. -/
theorem exists_continuous_faceLink_retraction
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (s : Finset E) :
    ∃ R : E → E,
      ContinuousOn R ((K.closedFaceStar s).space \ (affineSpan ℝ (s : Set E) : Set E)) ∧
      MapsTo R ((K.closedFaceStar s).space \ (affineSpan ℝ (s : Set E) : Set E))
        (K.faceLink s).space ∧
      ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ (K.faceLink s).space,
        ∀ r ∈ Ioc (0 : ℝ) 1,
          AffineMap.lineMap x y r ∈
            (K.closedFaceStar s).space \ (affineSpan ℝ (s : Set E) : Set E) ∧
          R (AffineMap.lineMap x y r) = y := by
  classical
  obtain ⟨g, hg, hgv⟩ := K.exists_affineOnFaces_eqOn_vertices
    (fun v => if v ∈ s then (0 : ℝ × E) else (1, v))
  have hgv' (v : E) (hv : v ∈ K.vertices) :
      g v = if v ∈ s then 0 else (1, v) := hgv hv
  let D := (K.closedFaceStar s).space \ (affineSpan ℝ (s : Set E) : Set E)
  have hDK : D ⊆ K.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.1
    exact K.convexHull_subset_space ht.1 hxt
  let R : E → E := fun x => (g x).1⁻¹ • (g x).2
  have hgcont : ContinuousOn g D := (hg.continuousOn hK).mono hDK
  refine ⟨R, ?_, fun x hx => hg.graph_off_face_normalized_mem_link hgv' hx.1 hx.2, ?_⟩
  · exact (hgcont.fst.inv₀
      (fun x hx => (hg.graph_off_face_pos hgv' (hDK hx) hx.2).ne')).smul hgcont.snd
  · intro x hx y hy r hr
    obtain ⟨hzstar, hzoff, hformula⟩ := hg.graph_off_face_lineMap hgv' hx hy hr
    refine ⟨⟨hzstar, hzoff⟩, ?_⟩
    change (g (AffineMap.lineMap x y r)).1⁻¹ • (g (AffineMap.lineMap x y r)).2 = y
    rw [hformula]
    simp only [smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.InteriorConnectedLinks
section
/-!
# Connected face links from the actual local carrier geometry

An interior point of the central simplex has a small ambient
ball contained in its closed star. The complement of its
affine span in that ball is connected in codimension at least
two, and the actual link retraction maps it onto the entire
link. See Cairns 1940, pp. 799--800, 804--806 and M76 derivation 258.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A face meeting the carrier interior has connected link
when its affine span has codimension at least two. The
connected set is an actual local punctured ball and its
image is the entire link. See Cairns pp. 799--800, 804--806
and M76 derivation 258. -/
theorem isConnected_faceLink_of_hull_meets_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hcodim : Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction + 1 <
      Module.finrank ℝ E)
    (hmeet : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    IsConnected (K.faceLink s).space := by
  obtain ⟨x, hxs, hxint⟩ :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior_inter_open_nonempty
      isOpen_interior hmeet
  let xK : K.space := ⟨x, interior_subset hxint⟩
  have hstar : (K.closedFaceStar s).space ∈ 𝓝[K.space] x := by
    rw [← map_nhds_subtype_val xK]
    exact K.closedFaceStar_mem_nhds_of_intrinsicInterior hK hs xK hxs
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxint)] at hstar
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hstar
  let A := affineSpan ℝ (s : Set E)
  let B := Metric.ball x ε \ (A : Set E)
  let D := (K.closedFaceStar s).space \ (A : Set E)
  have hBD : B ⊆ D := fun _ hy => ⟨hball hy.1, hy.2⟩
  have hconn : IsConnected B := by
    simpa only [B, iUnion_const] using
      (AffineSubspace.isPathConnected_sdiff_iUnion (fun _ : Unit => A)
        (fun _ => hcodim) Metric.isOpen_ball (convex_ball x ε)
        ⟨x, Metric.mem_ball_self hε⟩).isConnected
  obtain ⟨R, hRcont, hRmap, hRline⟩ := K.exists_continuous_faceLink_retraction hK s
  have himage : R '' B = (K.faceLink s).space := by
    apply subset_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hRmap (hBD hy)
    · intro y hy
      have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0,
          AffineMap.lineMap x y r ∈ Metric.ball x ε :=
        AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
          (by simpa using Metric.ball_mem_nhds x hε)
      obtain ⟨r, hrball, hr⟩ := (hnear.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      obtain ⟨hrD, hrR⟩ := hRline x (intrinsicInterior_subset hxs) y hy r
        ⟨hr.1, hr.2.le⟩
      exact ⟨AffineMap.lineMap x y r, ⟨hrball, hrD.2⟩, hrR⟩
  rw [← himage]
  exact hconn.image R (hRcont.mono hBD)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineStarConnectedLinks
section
/-!
# Connected links from the actual affine Brouwer vertex stars

The affine image of a containing vertex star retains the complete
face link. Its central face meets the ambient carrier interior,
so its link is connected in codimension at least two. The actual
carrier homeomorphism transfers this back to the source link.
See Cairns 1940, pp. 799--800, 804--807 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DecidableEq V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite face-affine embedding also reflects connectedness
of the complete face link. The inverse is the actual compact
carrier homeomorphism. See Cairns pp. 799--800 and M76 derivation 258. -/
theorem AffineOnFaces.isConnected_faceLink_of_embeddedImage [DecidableEq E]
    {K : SimplicialComplex ℝ V} {f : V → E} (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) {s : Finset V} (hs : s ∈ K.faces)
    (hconn : IsConnected ((hf.embeddedImage hinj).faceLink (s.image f)).space) :
    IsConnected (K.faceLink s).space := by
  rw [(hf.embeddedImage_faceLink_carrier_vertices hinj hs).1] at hconn
  have hfL : (K.faceLink s).AffineOnFaces f := fun t ht => hf t ht.1
  have hinjL : InjOn f (K.faceLink s).space :=
    hinj.mono (space_subset_of_le (fun _ ht => ht.1))
  exact isConnected_iff_connectedSpace.mpr
    ((hfL.homeomorphImage (finite_faceLink_faces hK s) hinjL).connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp hconn))

variable [FiniteDimensional ℝ E]

/-- Actual face-affine vertex-star charts force connected links
for every face of target codimension at least two. No link
connectivity assumption is supplied. See Cairns pp. 799--800,
804--807 and M76 derivations 258 and 272. -/
theorem isConnected_faceLink_of_faceAffine_vertex_stars
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hstars : ∀ p : V, {p} ∈ K.faces → ∃ a : V → E,
      (K.closedFaceStar {p}).AffineOnFaces a ∧
      InjOn a (K.closedFaceStar {p}).space ∧
      a p ∈ interior (a '' (K.closedFaceStar {p}).space)) :
    ∀ s ∈ K.faces, s.card < Module.finrank ℝ E → IsConnected (K.faceLink s).space := by
  classical
  intro s hs hscard
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hps⟩
  have hp : {p} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, hf, hinj, hint⟩ := hstars p hp
  let S := K.closedFaceStar {p}
  have hS : S.faces.Finite := finite_closedFaceStar_faces hK {p}
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.singleton_union, hps] using hs⟩
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hf.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hintJ : a p ∈ interior J.space := by
    rw [hf.embeddedImage_space hinj]
    exact hint
  have hcardJ : (s.image a).card = s.card :=
    Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS))
  have hdim : Module.finrank ℝ (affineSpan ℝ ((s.image a : Finset E) : Set E)).direction =
      s.card - 1 := J.finrank_faceDirection_of_card hsJ (by omega)
  have hcodim : Module.finrank ℝ (affineSpan ℝ ((s.image a : Finset E) : Set E)).direction + 1 <
      Module.finrank ℝ E := by rw [hdim]; omega
  have hlink := J.isConnected_faceLink_of_hull_meets_interior hJ hsJ hcodim
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  have hsource := hf.isConnected_faceLink_of_embeddedImage hinj hS hsS hlink
  exact (K.closedFaceStar_faceLink_of_subset
    (Finset.singleton_subset_iff.mpr hps)) ▸ hsource

/-- Affine vertex-star charts give connected links in target
codimension at least two. See Cairns pp. 799--800, 804--807
and M76 derivations 258 and 272. -/
theorem isConnected_faceLink_of_affine_vertex_stars
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hstars : ∀ p : V, {p} ∈ K.faces → ∃ a : V →ᴬ[ℝ] E,
      InjOn a (K.closedFaceStar {p}).space ∧
      a p ∈ interior (a '' (K.closedFaceStar {p}).space)) :
    ∀ s ∈ K.faces, s.card < Module.finrank ℝ E → IsConnected (K.faceLink s).space := by
  apply K.isConnected_faceLink_of_faceAffine_vertex_stars hK
  intro p hp
  obtain ⟨a, hinj, hint⟩ := hstars p hp
  exact ⟨a, (K.closedFaceStar {p}).affineOnFaces_affine a, hinj, hint⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.OriginalBoundaryLinks
section
/-!
# Surface incidence of the unchanged original boundary

The actual original halfspace charts construct planar chart stars.
Their full images give triangular purity, two triangular cofaces
at every edge and connected vertex links. See PrimeReduction006.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- All local surface incidence is derived on the unchanged
original boundary mark. No surface-chart, purity or link supplier
is assumed. See PrimeReduction006, section3. -/
theorem original_boundary_surface_incidence
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    (∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3) ∧
      (∀ s ∈ A.faces, s.card = 2 → (A.faceLink s).vertices.ncard = 2) ∧
      ∀ p ∈ A.vertices, IsConnected (A.faceLink {p}).space := by
  obtain ⟨HB, hHB, _⟩ := exists_original_boundary_homeomorph
    (SimplicialComplex.space_subset_of_le hAK) hFR H g hg hboundary
  have hA : A.faces.Finite := hK.subset hAK
  have hplanar := original_boundary_faceAffine_vertex_stars K A hA hAK g HB hHB hstars
  refine ⟨?_, ?_, ?_⟩
  · simpa using A.exists_full_coface_of_faceAffine_vertex_stars hA hplanar
  · intro s hs hscard
    apply A.faceLink_ncard_eq_two_of_faceAffine_vertex_stars hA hplanar s hs
    simpa using hscard
  · intro p hp
    apply A.isConnected_faceLink_of_faceAffine_vertex_stars hA hplanar {p} hp
    simp

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.OriginalBoundaryTopCycles
section
/-!
# Top cycles of the entire original frontier

The same original halfspace charts construct every purity, incidence
and full-link hypothesis of the explicit kernel equivalence. No
boundary connectedness or surface supplier is assumed. See Dehn
derivation 018 and PrimeReduction006.
-/

set_option autoImplicit false

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The literal original frontier charts give the entire top-cycle
and vertex-potential equivalence, including all boundary components.
See Dehn derivation 018. -/
noncomputable def original_boundary_topCycleEquiv
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    [Fintype A.vertices]
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    LinearMap.ker (vertexCoboundary A.vertexAbstractComplex.toPreAbstractSimplicialComplex)
      ≃ₗ[ZMod 2] LinearMap.ker
        (edgeCoboundary A.vertexAbstractComplex.toPreAbstractSimplicialComplex).dualMap := by
  classical
  have hA : A.faces.Finite := hK.subset hAK
  obtain ⟨hpure, hcounts, hlinks⟩ := original_boundary_surface_incidence
    K A hK hAK hFR H g hg hboundary hstars
  apply A.boundaryTopCycleEquiv hpure
  · intro e
    rw [A.triangleCofaces_card_eq_original e]
    let s : Finset E := e.val.map (Function.Embedding.subtype _)
    have hs : s ∈ A.faces := e.property.1
    have hsc : s.card = 2 := by
      simpa only [s, Finset.card_map] using e.property.2
    have hlink : (A.faceLink s).vertices.ncard =
        {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
      simpa only [hsc] using A.ncard_faceLink_vertices_eq_cofaces s
    exact hlink.symm.trans (hcounts s hs hsc)
  · intro p
    exact ((A.faceLink {p.val}).connected_edgeGraph_of_isConnected
      (SimplicialComplex.finite_faceLink_faces hA _) (hlinks p.val p.property)).preconnected

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.VertexLinkTriangleIncidence
section
/-!
# Actual triangles and edge cofaces of a vertex link

Adjoining and erasing the original central vertex retain the complete
face sets. Iterated links identify the exact coface counts. See Dehn
derivation 016 and Hatcher, Algebraic Topology, pp. 235--239.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- Every face in the full original vertex link lies in an actual
triangle, by erasing the central vertex from a tetrahedral coface.
See Dehn derivation 016. -/
theorem faceLink_singleton_triangular_pure
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) (p : E) :
    ∀ s ∈ (K.faceLink {p}).faces,
      ∃ t ∈ (K.faceLink {p}).faces, s ⊆ t ∧ t.card = 3 := by
  intro s hs
  obtain ⟨t, ht, hst, htc⟩ := hpure _ hs.2.2
  have hpt : p ∈ t := hst (Finset.mem_union_left _ (Finset.mem_singleton_self p))
  have hcard : (t.erase p).card = 3 := by
    rw [Finset.card_erase_of_mem hpt, htc]
  have hne : (t.erase p).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨t.erase p, ⟨K.down_closed ht (Finset.erase_subset _ _) hne,
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _), ?_⟩, ?_, hcard⟩
  · simpa only [Finset.singleton_union, Finset.insert_erase hpt] using ht
  · intro v hv
    exact Finset.mem_erase.mpr
      ⟨fun hvp => Finset.disjoint_singleton_left.mp hs.2.1 (hvp ▸ hv),
        hst (Finset.mem_union_right _ hv)⟩

/-- The triangles above an actual link edge are counted by the
original joined triangle's complete link. See Dehn derivation 016. -/
theorem vertexLink_triangle_cofaces_ncard
    {p : E} {e : Finset E} (he : e ∈ (K.faceLink {p}).faces) (hec : e.card = 2) :
    {t : Finset E | t ∈ (K.faceLink {p}).faces ∧ t.card = 3 ∧ e ⊆ t}.ncard =
      (K.faceLink (insert p e)).vertices.ncard := by
  have hcount := (K.faceLink {p}).ncard_faceLink_vertices_eq_cofaces e
  rw [K.faceLink_faceLink _ _ he.2.1, Finset.singleton_union] at hcount
  simpa only [hec, Nat.reduceAdd] using hcount.symm

/-- A central vertex outside the original subcomplex cannot occur
in any of its joined faces. See Dehn derivation 016. -/
theorem insert_notMem_faces_of_vertex_off_subcomplex
    (A : SimplicialComplex ℝ E) {p : E} (hp : p ∉ A.vertices) (e : Finset E) :
    insert p e ∉ A.faces := by
  intro h
  exact hp (A.down_closed h (Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self p e)) (Finset.singleton_nonempty p))

/-- An original boundary triangle at p supplies an actual link edge
whose join lies in the entire original boundary mark.
See Dehn derivation 016. -/
theorem exists_vertexLink_edge_in_subcomplex
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    {p : E} (hp : p ∈ A.vertices) :
    ∃ e ∈ (K.faceLink {p}).faces, e.card = 2 ∧ insert p e ∈ A.faces := by
  obtain ⟨t, ht, hpt, htc⟩ := hpure {p} hp
  have hpmem : p ∈ t := hpt (Finset.mem_singleton_self p)
  have hec : (t.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpmem, htc]
  have hne : (t.erase p).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨t.erase p, ⟨K.down_closed (hAK ht) (Finset.erase_subset _ _) hne,
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _), ?_⟩, hec, ?_⟩
  · simpa only [Finset.singleton_union, Finset.insert_erase hpmem] using hAK ht
  · simpa only [Finset.insert_erase hpmem] using ht

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.HalfspacePunctureConnected
section
/-!
# Connected halfspace patches with a boundary subset removed

The strict positive part of an open convex patch is connected and
dense in its nonnegative part. Removing a subset of the zero plane
retains that connected dense subset. This supplies the actual local
boundary-link argument in Dehn derivation 013, using the face-star
geometry of Cairns pp. 799--800 and Hudson pp. 15--17.
-/

set_option autoImplicit false

open Set

namespace ContinuousAffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Removing any subset of the zero plane from a nonempty open convex
halfspace patch leaves a connected set, including the whole retained
zero-level part. See Dehn derivation 013. -/
theorem isConnected_halfspace_sdiff
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    {U A : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hne : (U ∩ {x | 0 ≤ ell x}).Nonempty)
    (hA : A ⊆ {x | ell x = 0}) :
    IsConnected ((U ∩ {x | 0 ≤ ell x}) \ A) := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hclosure : closure {x | 0 < ell x} = {x | 0 ≤ ell x} := by
    change closure ((ell : E → ℝ) ⁻¹' Ioi 0) = (ell : E → ℝ) ⁻¹' Ici 0
    rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have hdense : U ∩ {x | 0 ≤ ell x} ⊆ closure (U ∩ {x | 0 < ell x}) := by
    intro x hx
    exact hU.inter_closure ⟨hx.1, hclosure.symm ▸ hx.2⟩
  have hpos : (U ∩ {x | 0 < ell x}).Nonempty := (hne.mono hdense).of_closure
  have hconnected : IsConnected (U ∩ {x | 0 < ell x}) :=
    (hconv.inter ((convex_Ioi (0 : ℝ)).affine_preimage ell.toAffineMap)).isConnected hpos
  apply hconnected.subset_closure
  · intro x hx
    have hxpos : 0 < ell x := hx.2
    refine ⟨⟨hx.1, hxpos.le⟩, ?_⟩
    intro hxA
    exact (ne_of_gt hxpos) (hA hxA)
  · intro x hx
    exact hdense hx.1

end ContinuousAffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.HalfspaceConnectedLinks
section
/-!
# Connected face links from an actual halfspace patch

A small halfball in the original closed star remains connected after
removing the central face span. The actual face-link retraction maps
it onto the entire link, including zero-height directions. See Cairns
pp. 799--800, Hudson pp. 15--17 and Dehn derivation 013.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A finite complex occupying a full local halfspace has connected
complete links at its zero-plane faces. The retraction and its entire
image are constructed. See Dehn derivation 013. -/
theorem isConnected_faceLink_of_halfspace_patch
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (hhalf : K.space ⊆ {z | 0 ≤ ell z})
    (hzero : ∀ z ∈ affineSpan ℝ (s : Set E), ell z = 0)
    {V : Set E} (hV : IsOpen V)
    (hpatch : V ∩ {z | 0 ≤ ell z} ⊆ K.space)
    (hmeet : (convexHull ℝ (s : Set E) ∩ V).Nonempty) :
    IsConnected (K.faceLink s).space := by
  obtain ⟨x, hxs, hxV⟩ :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior_inter_open_nonempty hV hmeet
  let xK : K.space := ⟨x, K.convexHull_subset_space hs (intrinsicInterior_subset hxs)⟩
  have hstar : (K.closedFaceStar s).space ∈ 𝓝[K.space] x := by
    rw [← map_nhds_subtype_val xK]
    exact K.closedFaceStar_mem_nhds_of_intrinsicInterior hK hs xK hxs
  obtain ⟨δ, hδ, hδstar⟩ := Metric.mem_nhdsWithin_iff.mp hstar
  have hsmall : V ∩ Metric.ball x δ ∈ 𝓝 x :=
    inter_mem (hV.mem_nhds hxV) (Metric.ball_mem_nhds x hδ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  have hballstar : Metric.ball x ε ∩ {z | 0 ≤ ell z} ⊆ (K.closedFaceStar s).space := by
    intro z hz
    exact hδstar ⟨(hball hz.1).2, hpatch ⟨(hball hz.1).1, hz.2⟩⟩
  let A := affineSpan ℝ (s : Set E)
  let B := (Metric.ball x ε ∩ {z | 0 ≤ ell z}) \ (A : Set E)
  let D := (K.closedFaceStar s).space \ (A : Set E)
  have hBD : B ⊆ D := fun _ hy => ⟨hballstar hy.1, hy.2⟩
  have hconn : IsConnected B := by
    apply ell.isConnected_halfspace_sdiff hell Metric.isOpen_ball (convex_ball x ε)
    · refine ⟨x, Metric.mem_ball_self hε, ?_⟩
      change 0 ≤ ell x
      rw [hzero x (convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs))]
    · intro z hz
      exact hzero z hz
  obtain ⟨R, hRcont, hRmap, hRline⟩ := K.exists_continuous_faceLink_retraction hK s
  have himage : R '' B = (K.faceLink s).space := by
    apply subset_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hRmap (hBD hy)
    · intro y hy
      have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0,
          AffineMap.lineMap x y r ∈ Metric.ball x ε :=
        AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
          (by simpa using Metric.ball_mem_nhds x hε)
      obtain ⟨r, hrball, hr⟩ := (hnear.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      obtain ⟨hrD, hrR⟩ := hRline x (intrinsicInterior_subset hxs) y hy r
        ⟨hr.1, hr.2.le⟩
      have hstarle : K.closedFaceStar s ≤ K := fun _ ht => ht.1
      have hrhalf : 0 ≤ ell (AffineMap.lineMap x y r) :=
        hhalf (space_subset_of_le hstarle hrD.1)
      exact ⟨AffineMap.lineMap x y r, ⟨⟨hrball, hrhalf⟩, hrD.2⟩, hrR⟩
  rw [← himage]
  exact hconn.image R (hRcont.mono hBD)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Simplicial.BoundaryFacetLinks
section
/-!
# One coface at an actual halfspace boundary facet

Two distinct full cofaces would put the facet's relative interior
inside the ambient interior of their union, contradicting its exact
zero coordinate in the containing halfspace. See PrimeReduction005.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A full coface of a boundary facet is unique when the entire
carrier lies on its specified halfspace side. No manifold or collar
assumption is needed. See PrimeReduction005, section2. -/
theorem faceLink_ncard_eq_one_of_halfspace
    (K : SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hst : s ⊆ t)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (ell : E →ᴬ[ℝ] ℝ) (v : E) (hv : ell.contLinear v = 1)
    (hhalf : K.space ⊆ {x | 0 ≤ ell x})
    (hzero : ∀ x ∈ convexHull ℝ (s : Set E), ell x = 0) :
    (K.faceLink s).vertices.ncard = 1 := by
  classical
  obtain ⟨x, hxs⟩ := (intrinsicInterior_nonempty
    (convex_convexHull ℝ (s : Set E))).mpr
      (show (s : Set E).Nonempty from K.nonempty_of_mem_faces hs).convexHull
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hunique (u : Finset E) (hu : u ∈ K.faces)
      (hucard : u.card = Module.finrank ℝ E + 1) (hsu : s ⊆ u) : u = t := by
    by_contra hut
    have hxint := K.mem_interior_space_of_paired_facet
      hscard ht hu htcard hucard hst hsu (Ne.symm hut) hxs
    have hxhalf : x ∈ interior ((ell : E → ℝ) ⁻¹' Ici 0) :=
      interior_mono hhalf hxint
    have hxpos := hopen.interior_preimage_subset_preimage_interior hxhalf
    have hxzero := hzero x (intrinsicInterior_subset hxs)
    simp only [mem_preimage, interior_Ici, mem_Ioi, hxzero, lt_self_iff_false] at hxpos
  rw [K.ncard_faceLink_vertices_eq_cofaces]
  apply ncard_eq_one.mpr
  refine ⟨t, ?_⟩
  ext u
  constructor
  · rintro ⟨hu, hucard, hsu⟩
    exact mem_singleton_iff.mpr (hunique u hu (by omega) hsu)
  · intro hu
    rcases mem_singleton_iff.mp hu with rfl
    exact ⟨ht, by omega, hst⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Topology.OriginalStarNeighborhood
section
/-!
# Original ambient neighborhoods inside transported finite stars

The finite closed star is a relative carrier neighborhood. Transport
through the literal model inverse and the original subtype topology
produces an ambient open set whose intersection with the original
region lies in that same star. See PrimeReduction004, section3.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E X V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] [TopologicalSpace X] [TopologicalSpace V]

/-- A chart defined on the whole transported star has a genuine open
ambient neighborhood whose original-region part is in the star image.
The original region itself need not be open. See PrimeReduction004. -/
theorem exists_original_open_neighborhood_of_closedStar
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (B : OpenPartialHomeomorph X V)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source) :
    InjOn (fun z => B (g z)) (K.closedStar p).space ∧
      ∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ B.source ∧
        O ∩ R ⊆ (fun z => (g z : X)) '' (K.closedStar p).space := by
  let S := (K.closedStar p).space
  have hSK : S ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact K.convexHull_subset_space hs.1 hxs
  have hpK : p ∈ K.space := K.vertices_subset_space hp
  let pK : K.space := ⟨p, hpK⟩
  have hstar : K.closedFaceStar {p} = K.closedStar p := by
    ext s
    simp only [closedFaceStar, closedStar, Finset.singleton_union]
  have hS : Subtype.val ⁻¹' S ∈ 𝓝 pK := by
    change Subtype.val ⁻¹' (K.closedStar p).space ∈ 𝓝 pK
    rw [← hstar]
    exact K.closedFaceStar_mem_nhds_of_intrinsicInterior hK hp pK (by
      simp [pK, intrinsicInterior_singleton])
  have hpS : p ∈ S := (show pK ∈ Subtype.val ⁻¹' S from mem_of_mem_nhds hS)
  have hgp : g p = H.symm pK := Subtype.ext (hg pK)
  have hHgp : H (g p) = pK := by rw [hgp, H.apply_symm_apply]
  have hT : H ⁻¹' (Subtype.val ⁻¹' S) ∈ 𝓝 (g p) := by
    have h := H.continuous.continuousAt.preimage_mem_nhds
      (show Subtype.val ⁻¹' S ∈ 𝓝 (H (g p)) by rw [hHgp]; exact hS)
    exact h
  obtain ⟨U, hU, hUT⟩ := (mem_nhds_subtype R (g p) _).mp hT
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.mp
    (inter_mem hU (B.open_source.mem_nhds (hsource hpS)))
  refine ⟨?_, O, hO, hpO, fun x hx => (hOU hx).2, ?_⟩
  · intro x hx y hy hxy
    have hxy' : (g x : X) = (g y : X) := B.injOn (hsource hx) (hsource hy) hxy
    have hgi : H.symm (⟨x, hSK hx⟩ : K.space) = H.symm ⟨y, hSK hy⟩ :=
      Subtype.ext ((hg ⟨x, hSK hx⟩).symm.trans (hxy'.trans (hg ⟨y, hSK hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hgi)
  · intro x hx
    let xR : R := ⟨x, hx.2⟩
    have hxS : (H xR : E) ∈ S := hUT (show xR ∈ Subtype.val ⁻¹' U from (hOU hx.1).1)
    refine ⟨H xR, hxS, ?_⟩
    exact (hg (H xR)).trans (congrArg Subtype.val (H.symm_apply_apply xR))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.OriginalStarChartImages
section
/-!
# Exact local region and frontier in the original star image

The transported relative star contains the original region part of an
ambient open set. Its actual region chart makes that containment a full
local halfspace, retaining the old frontier on the whole star.
See PrimeReduction derivation004, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] [TopologicalSpace X]

/-- The whole original star image has an actual interior or halfspace
neighborhood at its vertex, with the full original frontier identified
on every point of the star. See PrimeReduction004, section3. -/
theorem exists_original_closedStar_image_neighborhood
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    InjOn (fun z => B (g z)) (K.closedStar p).space ∧
      ∃ V : Set V3, IsOpen V ∧ B (g p) ∈ V ∧
        (V ⊆ (fun z => B (g z)) '' (K.closedStar p).space ∨
          ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
            V ∩ {z | 0 ≤ ell z} ⊆ (fun z => B (g z)) '' (K.closedStar p).space ∧
            (fun z => B (g z)) '' (K.closedStar p).space ⊆ {z | 0 ≤ ell z} ∧
            ∀ z ∈ (K.closedStar p).space,
              (g z : X) ∈ frontier R ↔ ell (B (g z)) = 0) := by
  obtain ⟨hinj, O, hO, hpO, hOB, hOR⟩ :=
    K.exists_original_open_neighborhood_of_closedStar hK H g hg hp B hsource
  refine ⟨hinj, B '' O, B.isOpen_image_of_subset_source hO hOB,
    mem_image_of_mem B hpO, ?_⟩
  rcases hregion with hinterior | ⟨ell, v, hv, hhalf⟩
  · left
    rintro z ⟨x, hxO, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hOR ⟨hxO, hinterior (hOB hxO)⟩
    exact ⟨y, hy, congrArg B hyx⟩
  · right
    refine ⟨ell, v, hv, ?_, ?_, ?_⟩
    · rintro z ⟨⟨x, hxO, rfl⟩, hxell⟩
      obtain ⟨y, hy, hyx⟩ := hOR ⟨hxO, (hhalf x (hOB hxO)).mpr hxell⟩
      exact ⟨y, hy, congrArg B hyx⟩
    · rintro z ⟨x, hx, rfl⟩
      exact (hhalf (g x) (hsource hx)).mp (g x).property
    · have hlin : ell.toAffineMap.linear ≠ 0 := by
        intro h
        have hval : ell.toAffineMap.linear v = 1 := hv
        rw [h] at hval
        exact zero_ne_one hval
      intro z hz
      exact ((B.isImage_frontier_of_affine_nonneg ell hlin hhalf).apply_mem_iff
        (hsource hz)).symm

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.OriginalBoundaryMarks
section
/-!
# Literal marked subsets in the original finite model

The unchanged inverse model identifies every original marked subset.
The geometric singleton intersection law identifies marked vertices.
See PrimeReduction005, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

/-- Literal forward and inverse model formulas retain membership
in every entire original marked subset. See PrimeReduction005. -/
theorem original_model_mem_image_iff
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {R S : Set X} {T : Set E} (H : R ≃ₜ T) (F : X → E) (g : E → R)
    (hHF : ∀ x : R, (H x : E) = F x)
    (hg : ∀ z : T, (g z : X) = (H.symm z : X)) (hSR : S ⊆ R)
    (z : T) : (g z : X) ∈ S ↔ (z : E) ∈ F '' S := by
  have hFg : F (g z) = (z : E) := by
    rw [hg z, ← hHF (H.symm z), H.apply_symm_apply]
  constructor
  · intro hz
    exact ⟨g z, hz, hFg⟩
  · rintro ⟨x, hx, hFx⟩
    have hHx : H ⟨x, hSR hx⟩ = z :=
      Subtype.ext ((hHF ⟨x, hSR hx⟩).trans hFx)
    have hvalue : (g z : X) = x := by
      rw [hg z, ← hHx, H.symm_apply_apply]
    exact hvalue.symm ▸ hx

end PoincareMT.M76

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An original complex vertex in a subcomplex carrier is a vertex
of that subcomplex, by geometric intersection. See PrimeReduction005. -/
theorem vertex_mem_subcomplex_space_iff
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K) {p : E}
    (hp : p ∈ K.vertices) : p ∈ A.space ↔ p ∈ A.vertices := by
  classical
  constructor
  · intro hpA
    obtain ⟨s, hs, hps⟩ := mem_space_iff.mp hpA
    have hsingleton : p ∈ intrinsicInterior ℝ
        (convexHull ℝ (({p} : Finset E) : Set E)) := by
      simp [intrinsicInterior_singleton]
    have hsub : ({p} : Finset E) ⊆ s :=
      K.subset_of_mem_intrinsicInterior_face hp (hAK hs) hsingleton hps
    exact A.down_closed hs hsub (Finset.singleton_nonempty p)
  · exact fun hpA => A.vertices_subset_space hpA

/-- Fullness supplies a vertex outside the whole marked carrier
for every unmarked face. See PrimeReduction005, section1. -/
theorem exists_vertex_off_full_subcomplex
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsA : s ∉ A.faces) :
    ∃ p ∈ s, p ∉ A.space := by
  classical
  by_contra h
  push Not at h
  apply hsA (hfull s hs ?_)
  intro p hp
  have hpK : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
  exact (vertex_mem_subcomplex_space_iff hAK hpK).mp (h p hp)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Simplicial.OriginalFacetIncidence
section
/-!
# Exact facet incidence in the original domain model

Whole original charts give one coface at each old-boundary triangle
and two at every other triangle of the same marked finite model.
See PrimeReduction005, sections3--5.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- A triangle with an original interior vertex has exactly two
cofaces, derived in that vertex's actual complete chart star.
See PrimeReduction005, section3. -/
theorem faceLink_ncard_eq_two_of_original_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = 3)
    {p : E} (hps : p ∈ s) (hpfront : (g p : X) ∉ frontier R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    (K.faceLink s).vertices.ncard = 2 := by
  classical
  have hp : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  let a : E → V3 := fun z => B (g z)
  let S := K.closedStar p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hpS : p ∈ S.space := S.subset_space hsS hps
  obtain ⟨hinj, V, hV, hpV, hcase⟩ :=
    exists_original_closedStar_image_neighborhood K hK H g hg hp B hsource hregion
  have hint : a p ∈ interior (a '' S.space) := by
    rcases hcase with hinside | ⟨ell, v, hv, hpatch, hhalf, hfront⟩
    · exact interior_maximal hinside hV hpV
    · have hnonneg : 0 ≤ ell (a p) := hhalf (mem_image_of_mem a hpS)
      have hne : ell (a p) ≠ 0 := fun h => hpfront ((hfront p hpS).mpr h)
      have hpos : 0 < ell (a p) := lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact interior_maximal
        (fun z hz => hpatch ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
        (hV.inter (isOpen_lt continuous_const ell.continuous)) ⟨hpV, hpos⟩
  let J := hface.embeddedImage hinj
  have hJ : J.faces.Finite := hface.embeddedImage_finite hinj
    (hK.subset (fun _ ht => ht.1))
  have hsJ : s.image a ∈ J.faces :=
    (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hcardJ : (s.image a).card = Module.finrank ℝ V3 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS)), hscard]
    simp
  have hintJ : a p ∈ interior J.space := by
    rw [hface.embeddedImage_space hinj]
    exact hint
  have hlink := J.faceLink_ncard_eq_two_of_hull_meets_interior hJ hsJ hcardJ
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  rw [hface.ncard_embeddedImage_faceLink hinj hsS] at hlink
  have hSl : S.faceLink s = K.faceLink s := by
    change (K.closedStar p).faceLink s = K.faceLink s
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at hlink

/-- A triangle whose original vertices all lie in the old frontier
has exactly one coface, in its same actual halfspace chart star.
See PrimeReduction005, section4. -/
theorem faceLink_ncard_eq_one_of_original_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = 3)
    (hsfront : ∀ q ∈ s, (g q : X) ∈ frontier R)
    {p : E} (hps : p ∈ s) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (hcoface : ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) :
    (K.faceLink s).vertices.ncard = 1 := by
  classical
  have hp : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  let a : E → V3 := fun z => B (g z)
  let S := K.closedStar p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hpS : p ∈ S.space := S.subset_space hsS hps
  rcases hregion with hinterior | ⟨ell, v, hv, hhalf⟩
  · exact False.elim ((hsfront p hps).2
      (interior_maximal hinterior B.open_source (hsource hpS)))
  have hinj := (K.exists_original_open_neighborhood_of_closedStar
    hK H g hg hp B hsource).1
  let J := hface.embeddedImage hinj
  have hsJ : s.image a ∈ J.faces :=
    (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hcardJ : (s.image a).card = Module.finrank ℝ V3 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS)), hscard]
    simp
  obtain ⟨t, ht, hst, htcard⟩ := hcoface
  have hpt : p ∈ t := hst hps
  have htS : t ∈ S.faces := ⟨ht, by simpa only [Finset.insert_eq_of_mem hpt] using ht⟩
  have htJ : t.image a ∈ J.faces :=
    (hface.image_mem_embeddedImage_iff hinj (S.subset_space htS)).mpr htS
  have htcardJ : (t.image a).card = Module.finrank ℝ V3 + 1 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space htS)), htcard]
    simp
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hfront := B.isImage_frontier_of_affine_nonneg ell hell hhalf
  have hJhalf : J.space ⊆ {z | 0 ≤ ell z} := by
    rw [hface.embeddedImage_space hinj]
    rintro z ⟨q, hq, rfl⟩
    exact (hhalf (g q) (hsource hq)).mp (g q).property
  have hzero : ∀ z ∈ convexHull ℝ (s.image a : Set V3), ell z = 0 := by
    have hvert : EqOn ell.toAffineMap (AffineMap.const ℝ V3 0) (s.image a : Set V3) := by
      rintro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact (hfront.apply_mem_iff (hsource (S.subset_space hsS hq))).mpr (hsfront q hq)
    intro z hz
    exact AffineMap.eqOn_affineSpan hvert (convexHull_subset_affineSpan _ hz)
  have hlink := J.faceLink_ncard_eq_one_of_halfspace hsJ hcardJ htJ
    (Finset.image_subset_image hst) htcardJ ell v hv hJhalf hzero
  rw [hface.ncard_embeddedImage_faceLink hinj hsS] at hlink
  have hSl : S.faceLink s = K.faceLink s := by
    change (K.closedStar p).faceLink s = K.faceLink s
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at hlink

/-- The same full original-boundary mark determines the exact one/two
incidence of every triangle. The cases consume no incidence supplier.
See PrimeReduction005, section5. -/
theorem original_chart_stars_facet_incidence
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ s ∈ K.faces, s.card = 3 →
      (s ∈ A.faces → (K.faceLink s).vertices.ncard = 1) ∧
      (s ∉ A.faces → (K.faceLink s).vertices.ncard = 2) := by
  intro s hs hscard
  constructor
  · intro hsA
    obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, hface, hregion⟩ := hstars p hp
    apply faceLink_ncard_eq_one_of_original_chart K hK H g hg hs hscard
      (fun q hq => (hboundary q (K.subset_space hs hq)).mpr (A.subset_space hsA hq))
      hps B hsource hface hregion (hpure s hs)
  · intro hsA
    obtain ⟨p, hps, hpA⟩ :=
      SimplicialComplex.exists_vertex_off_full_subcomplex hAK hfull hs hsA
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, hface, hregion⟩ := hstars p hp
    exact faceLink_ncard_eq_two_of_original_chart K hK H g hg hs hscard hps
      (fun h => hpA ((hboundary p (K.subset_space hs hps)).mp h)) B hsource hface hregion

end PoincareMT.M76
end
