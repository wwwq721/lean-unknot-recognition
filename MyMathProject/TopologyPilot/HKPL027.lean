-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL022
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL026

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coverings.BoundaryVertexRimCover
section
/-!
# The whole original vertex rim covered by incident edge bases

A least coface in each original barycentric chain supplies an actual
incident boundary edge. Every point of the whole fine face lies in
its dual. See Hudson1969 pp.8--19 and PrimeReduction015, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]

omit [Fintype L.faces] in
open Classical in
/-- Every whole incident ambient edge dual lies in the original
vertex link. The assertion includes all closed fine faces. -/
theorem boundary_edge_dual_subset_vertex_link (hLK : L ≤ K)
    {p : E} (hp : p ∈ L.vertices) {s : Finset E} (hsc : s.card = 2) (hps : p ∈ s) :
    (K.barycentricDualBlock s).space ⊆
      ((K.barycentricDualBlock {p}).link p).space := by
  classical
  have hstrict : ({p} : Finset E) ⊂ s := by
    apply (Finset.singleton_subset_iff.mpr hps).ssubset_of_ne
    intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_singleton, hsc] at hc
    omega
  simpa only [Finset.centroid_singleton, id_eq] using
    space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset (hLK hp) hstrict)

open Classical in
/-- The complete common rim of the two original vertex disks is
exactly the union of all incident boundary-edge dual bases. -/
theorem boundary_vertex_rim_eq_iUnion_edges (hLK : L ≤ K)
    {p : E} (hp : p ∈ L.vertices) :
    (L.barycentricDualBlock {p}).space ∩
        ((K.barycentricDualBlock {p}).link p).space =
      ⋃ s ∈ L.faces, ⋃ (_ : s.card = 2), ⋃ (_ : p ∈ s),
        (L.barycentricDualBlock s).space := by
  classical
  let N := K.barycentricDualBlock {p}
  let M := L.barycentricDualBlock {p}
  have hMN : M ≤ N := K.barycentricDualBlock_mono_of_subcomplex L hLK {p}
  have hstar : M.closedStar p = M := by
    simpa only [M, Finset.centroid_singleton, id_eq] using
      L.barycentricDualBlock_closedStar_faceCentroid hp
  have hlink : (M.link p).space = M.space ∩ (N.link p).space :=
    N.link_space_eq_inter_of_closedStar_eq M hMN p hstar
  ext x
  constructor
  · intro hx
    have hxM : x ∈ (M.link p).space := hlink.symm.subset hx
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hxM
    obtain ⟨a, ha, hfaces, hchain, hfa⟩ :=
      (L.barycentricSubdivision_faces_of_face_chains f).mp hf.1.1
    have hdata (u : Finset E) (hu : u ∈ a) : p ∈ u ∧ u ≠ {p} := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : L.faces) = ⟨u, hfaces u hu⟩ :=
        L.faceCentroid_injective hvu
      have hvu' : v = u := congrArg Subtype.val he
      refine ⟨hvu' ▸ hpv (Finset.mem_singleton_self _), ?_⟩
      intro hueq
      apply hf.2.1
      simpa only [hueq, Finset.centroid_singleton, id_eq] using hcu
    obtain ⟨v, hv, hminimal⟩ := a.exists_min_image Finset.card ha
    have hleast (u : Finset E) (hu : u ∈ a) : v ⊆ u := by
      rcases hchain v hv u hu with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hminimal u hu)).symm.subset
    have hnot : ¬ v ⊆ {p} := fun h => (hdata v hv).2
      (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (hdata v hv).1))
    obtain ⟨q, hqv, hqnot⟩ := Finset.not_subset.mp hnot
    have hqp : q ≠ p := by simpa only [Finset.mem_singleton] using hqnot
    let s : Finset E := {p, q}
    have hps : p ∈ s := Finset.mem_insert_self _ _
    have hsv : s ⊆ v := Finset.insert_subset_iff.mpr
      ⟨(hdata v hv).1, Finset.singleton_subset_iff.mpr hqv⟩
    have hs : s ∈ L.faces := L.down_closed (hfaces v hv) hsv ⟨p, hps⟩
    have hcard : s.card = 2 := by simp only [s, Finset.card_pair (Ne.symm hqp)]
    have hfedge : f ∈ (L.barycentricDualBlock s).faces := by
      refine ⟨hf.1.1, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact ⟨u, hfaces u hu, hsv.trans (hleast u hu), huy⟩
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr
      ⟨hcard, hps, (L.barycentricDualBlock s).convexHull_subset_space hfedge hxf⟩⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hcard, hps, hx⟩ := mem_iUnion₂.mp hx
    refine ⟨space_subset_of_le
      (L.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hps)) hx, ?_⟩
    exact K.boundary_edge_dual_subset_vertex_link L hLK hp hcard hps
      (space_subset_of_le (K.barycentricDualBlock_mono_of_subcomplex L hLK s) hx)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryVertexBand
section
/-!
# The actual prescribed side band of an original vertex block

The once-chosen edge maps agree on whole overlaps, and their shared
images are the complete dual intersections. Finite pasting therefore
retains injectivity across all pieces. See PrimeReduction015, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : BoundaryTriangleFibers K L}

local notation "I" => Icc (0 : ℝ) 1

open Classical in
/-- Construct the whole original vertex side band from the same
edge family, preserving every entire incident edge map. -/
theorem BoundaryEdgeFamily.exists_vertex_band (P : BoundaryEdgeFamily T)
    (hLK : L ≤ K) (hLcard : ∀ u ∈ L.faces, u.card ≤ 3)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {p : E} (hp : p ∈ L.vertices) :
    let B := ((K.barycentricDualBlock {p}).link p).space
    let W := (L.barycentricDualBlock {p}).space
    let q := B ∩ W
    ∃ f : E × ℝ → E, FinitePiecewiseAffineOn f (q ×ˢ I) ∧
      InjOn f (q ×ˢ I) ∧ MapsTo f (q ×ˢ I) B ∧
      (∀ x ∈ q, f (x, 0) = x) ∧
      (∀ x ∈ q ×ˢ I, f x ∈ W ↔ x.2 = 0) ∧
      (∀ s ∈ L.faces, s.card = 2 → p ∈ s →
        ∀ x ∈ (L.barycentricDualBlock s).space ×ˢ I, f x = P.map s x) := by
  classical
  let B := ((K.barycentricDualBlock {p}).link p).space
  let W := (L.barycentricDualBlock {p}).space
  let q := B ∩ W
  let J := {s : Finset E // s ∈ L.faces ∧ s.card = 2 ∧ p ∈ s}
  have hJset : {s : Finset E | s ∈ L.faces ∧ s.card = 2 ∧ p ∈ s}.Finite :=
    (Set.toFinite L.faces).subset (fun _ hs => hs.1)
  let : Finite J := hJset.to_subtype
  let S : J → Set E := fun s => (L.barycentricDualBlock s).space
  have htarget (s : J) : (K.barycentricDualBlock s).space ⊆ B :=
    K.boundary_edge_dual_subset_vertex_link L hLK hp s.property.2.1 s.property.2.2
  have hSq (s : J) : S s ⊆ q := by
    intro x hx
    exact ⟨htarget s (space_subset_of_le
      (K.barycentricDualBlock_mono_of_subcomplex L hLK s) hx),
      space_subset_of_le (L.barycentricDualBlock_antitone
        (Finset.singleton_subset_iff.mpr s.property.2.2)) hx⟩
  have hcover : (⋃ s : J, S s) = q := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact hSq s hs
    · intro x hx
      have hx' := (K.boundary_vertex_rim_eq_iUnion_edges L hLK hp).subset
        ⟨hx.2, hx.1⟩
      simp only [mem_iUnion] at hx'
      obtain ⟨s, hs, hc, hp, hx⟩ := hx'
      exact mem_iUnion.mpr ⟨⟨s, hs, hc, hp⟩, hx⟩
  have hcoverI : (⋃ s : J, S s ×ˢ I) = q ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨hcover.subset (mem_iUnion.mpr ⟨s, hs.1⟩), hs.2⟩
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨s, hs, hx.2⟩
  have hagree (s t : J) (x : E × ℝ) (hx : x ∈ S s ×ˢ I)
      (hy : x ∈ S t ×ˢ I) : P.map s x = P.map t x :=
    P.agrees hLK hLcard hfull s.property.1 t.property.1
      s.property.2.1 t.property.2.1 x ⟨⟨hx.1, hy.1⟩, hx.2⟩
  have hinjective (s t : J) (x y : E × ℝ) (hx : x ∈ S s ×ˢ I)
      (hy : y ∈ S t ×ˢ I) (he : P.map s x = P.map t y) : x = y := by
    have hxN := (P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩
    have hyN : P.map s x ∈ (K.barycentricDualBlock t).space := he.symm ▸
      (P.image_eq t t.property.1 t.property.2.1).subset ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (P.overlap_image hLK hLcard hfull
      s.property.1 t.property.1 s.property.2.1 t.property.2.1).symm.subset ⟨hxN, hyN⟩
    have hzx' : z = x := P.injective s s.property.1 s.property.2.1
      ⟨hz.1.1, hz.2⟩ hx hzx
    subst z
    exact P.injective t t.property.1 t.property.2.1 ⟨hz.1.2, hz.2⟩ hy
      ((hagree s t x hx ⟨hz.1.2, hz.2⟩).symm.trans he)
  let f : E × ℝ → E := fun x => if hx : x ∈ ⋃ s : J, S s ×ˢ I then
    P.map (mem_iUnion.mp hx).choose x else 0
  have hvalue (s : J) (x : E × ℝ) (hx : x ∈ S s ×ˢ I) : f x = P.map s x := by
    have hu : x ∈ ⋃ s : J, S s ×ˢ I := mem_iUnion.mpr ⟨s, hx⟩
    dsimp only [f]
    rw [dif_pos hu]
    exact hagree _ s x (mem_iUnion.mp hu).choose_spec hx
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcoverI]
    exact FinitePiecewiseAffineOn.iUnion fun s =>
      (P.piecewiseAffine s s.property.1 s.property.2.1).congr
        (fun x hx => (hvalue s x hx).symm)
  · intro x hx y hy he
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hcoverI.symm.subset hy)
    exact hinjective s t x y hs ht ((hvalue s x hs).symm.trans (he.trans (hvalue t y ht)))
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    rw [hvalue s x hs]
    exact htarget s ((P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hs, rfl⟩)
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    exact (hvalue s (x, 0) ⟨hs, by norm_num⟩).trans
      (P.central s s.property.1 s.property.2.1 x hs)
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    rw [hvalue s x hs]
    constructor
    · intro hy
      exact (P.boundary s s.property.1 s.property.2.1 x hs).mp
        (L.barycentricSubdivision_isSubdivision.space_eq.subset
          (space_subset_of_le (L.barycentricDualBlock_le {p}) hy))
    · intro ht
      have he : x = (x.1, 0) := Prod.ext rfl ht
      rw [he, P.central s s.property.1 s.property.2.1 _ hs.1]
      exact (hSq s hs.1).2
  · intro s hs hc hp x hx
    exact hvalue ⟨s, hs, hc, hp⟩ x hx

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Affine.ConvexZeroSectionDisk
section
/-!
# The complete zero-plane section of a finite convex body

Actual affine coordinates and their inverse identify the entire
section rim with the original body's frontier intersection.
See Hudson1969 pp.12--19 and PrimeReduction013, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The whole zero-plane section is a finite PL ball with its complete
original frontier intersection as rim. All plane coordinates and the
section triangulation are constructed internally. See Prime013. -/
theorem isFinitePLBallPair_convex_zero_section
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s) (hspace : K.space = s)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hne : ∃ x ∈ interior s, A x = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    IsFinitePLBallPair F (s ∩ {x | A x = 0}) (frontier s ∩ {x | A x = 0}) := by
  classical
  obtain ⟨J, hJ, hJs⟩ := K.exists_finite_triangulation_inter_halfspaces hK {A, -A}
  have hsection : J.space = s ∩ {x | A x = 0} := by
    rw [hJs, hspace]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, AffineMap.coe_neg, Pi.neg_apply]
    exact and_congr_right (fun _ => ⟨fun h => le_antisymm h.1 (neg_nonpos.mp h.2),
      fun h => by simp [h]⟩)
  obtain ⟨a, r, hleft, hright, ha⟩ := A.exists_zeroLevel_coordinates hA hdim
  let T := s ∩ {x | A x = 0}
  let C := a ⁻¹' s
  have hrC : r '' T = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ s
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, ha y⟩, hleft y⟩
  have hT : IsCompact T := hs.inter_right
    (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  have hC : IsCompact C := hrC ▸ hT.image r.continuous
  obtain ⟨w, hw, hAw⟩ := hne
  have hrange : ∃ y, a y ∈ interior s :=
    ⟨r w, by rw [hright hAw]; exact hw⟩
  have hCne : (interior C).Nonempty := by
    obtain ⟨y, hy⟩ := hrange
    exact ⟨y, preimage_interior_subset_interior_preimage a.continuous hy⟩
  have hf : FinitePiecewiseAffineOn r T :=
    ⟨J, hJ, hsection, J.affineOnFaces_affine r⟩
  have hinj : InjOn r T := by
    intro x hx y hy hxy
    have h := congrArg a hxy
    rwa [hright hx.2, hright hy.2] at h
  obtain ⟨e, he, hval⟩ := hf.exists_homeomorph_image hinj
  let G := e.trans (Homeomorph.setCongr hrC)
  have hGval (x : T) : (G x : F) = r x := hval x
  refine ⟨fun x hx => ⟨hs.isClosed.frontier_subset hx.1, hx.2⟩,
    C, hC, hcv.affine_preimage a.toAffineMap, hCne, G,
    he.setCongr rfl hrC, ?_⟩
  intro x
  rw [hGval, a.frontier_preimage_convex hs.isClosed hcv hrange]
  change ((x : E) ∈ frontier s ∧ A (x : E) = 0) ↔ a (r x) ∈ frontier s
  rw [hright x.property.2]
  exact and_iff_left x.property.2

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Affine.ConvexHalfBodyDisks
section
/-!
# The two complete boundary disks of a convex half body

The positive cap and entire zero section have the same exact rim.
An actual negative interior witness is constructed from the retained
normal and central neighborhood. See PrimeReduction013, sections2--3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Both whole half-body boundary pieces are actual finite PL disks
with their common complete section rim. See PrimeReduction013. -/
theorem isFinitePLBallPair_convex_half_body_sides
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hC0 : (0 : E) ∈ interior C) (hspace : K.space = C)
    (A : E →ₗ[ℝ] ℝ) (v : E) (hv : A v = 1)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    IsFinitePLBallPair F (frontier C ∩ {x | 0 ≤ A x})
        (frontier C ∩ {x | A x = 0}) ∧
      IsFinitePLBallPair F (C ∩ {x | A x = 0})
        (frontier C ∩ {x | A x = 0}) := by
  have hA : A ≠ 0 := by
    intro h
    simp [h] at hv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC0
  let r := ε / (‖v‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrv : r * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hq : -r • v ∈ interior C := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hr]
    exact hrv
  have hqA : A (-r • v) < 0 := by
    rw [map_smul, hv, smul_eq_mul, mul_one]
    exact neg_lt_zero.mpr hr
  exact ⟨K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hspace
    A.toAffineMap ⟨-r • v, hq, hqA⟩ ⟨0, hC0, map_zero A⟩ hdim,
    K.isFinitePLBallPair_convex_zero_section hK hC hcv hspace A.toAffineMap
      hA ⟨0, hC0, map_zero A⟩ hdim⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Disks.BoundaryVertexDisks
section
/-!
# Both whole boundary disks of the original vertex block

Restrict the same constructed half-ball chart to the entire original
link and old-boundary dual. Both have the whole common intersection
as rim. See Hudson1969 pp.12--19 and PrimeReduction013, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

local notation "V3" => (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces] {p : E}

/-- The actual original link and boundary dual are both finite PL
disks with the same entire common rim. See PrimeReduction013. -/
theorem BoundaryVertexHalfBall.boundary_disks (H : BoundaryVertexHalfBall K L p) :
    IsFinitePLBallPair (ℝ × ℝ) ((K.barycentricDualBlock {p}).link p).space
        (((K.barycentricDualBlock {p}).link p).space ∩ (L.barycentricDualBlock {p}).space) ∧
      IsFinitePLBallPair (ℝ × ℝ) (L.barycentricDualBlock {p}).space
        (((K.barycentricDualBlock {p}).link p).space ∩ (L.barycentricDualBlock {p}).space) := by
  classical
  let N := K.barycentricDualBlock {p}
  let B := (N.link p).space
  let W := (L.barycentricDualBlock {p}).space
  let U := frontier H.body ∩ {x | 0 ≤ H.height x}
  let Z := H.body ∩ {x | H.height x = 0}
  obtain ⟨J, hJ, hJC⟩ := H.polyhedral
  obtain ⟨hU, hZ⟩ := J.isFinitePLBallPair_convex_half_body_sides
    hJ H.compact H.convex H.center hJC H.height H.normal H.normalized
    (F := ℝ × ℝ) (by simp [Module.finrank_prod])
  have hBN : B ⊆ N.space := fun _ hx => H.ball.1 (Or.inl hx)
  have hWN : W ⊆ N.space := fun _ hx => H.ball.1 (Or.inr hx)
  have hUT : U ⊆ H.body ∩ {x | 0 ≤ H.height x} :=
    fun _ hx => ⟨H.compact.isClosed.frontier_subset hx.1, hx.2⟩
  have hZT : Z ⊆ H.body ∩ {x | 0 ≤ H.height x} :=
    fun _ hx => ⟨hx.1, hx.2.ge⟩
  have hmemB (x : N.space) : (x : E) ∈ B ↔ (H.chart x : V3) ∈ U := by
    exact (H.link x).trans (and_iff_left (H.chart x).property.2).symm
  have hmemW (x : N.space) : (x : E) ∈ W ↔ (H.chart x : V3) ∈ Z := by
    constructor
    · intro hx
      exact ⟨(H.chart x).property.1, (H.boundary x).mpr hx⟩
    · intro hx
      exact (H.boundary x).mp hx.2
  let GB := H.chart.restrictSubsets hBN hUT hmemB
  let GW := H.chart.restrictSubsets hWN hZT hmemW
  have hGB : GB.IsFinitePL := H.piecewiseAffine.restrictSubsets hBN hUT hmemB
    (N.link p) (finite_link_faces (K.barycentricDualBlock_finite {p}) p) rfl
  have hGW : GW.IsFinitePL := H.piecewiseAffine.restrictSubsets hWN hZT hmemW
    (L.barycentricDualBlock {p}) (L.barycentricDualBlock_finite {p}) rfl
  constructor
  · apply hU.of_homeomorph inter_subset_left GB hGB
    intro x
    change ((x : E) ∈ B ∧ (x : E) ∈ W) ↔
      (H.chart ⟨x, hBN x.property⟩ : V3) ∈ frontier H.body ∧
        H.height (H.chart ⟨x, hBN x.property⟩ : V3) = 0
    rw [and_iff_right x.property,
      and_iff_right ((H.link ⟨x, hBN x.property⟩).mp x.property)]
    exact (H.boundary ⟨x, hBN x.property⟩).symm
  · apply hZ.of_homeomorph inter_subset_right GW hGW
    intro x
    change ((x : E) ∈ B ∧ (x : E) ∈ W) ↔
      (H.chart ⟨x, hWN x.property⟩ : V3) ∈ frontier H.body ∧
        H.height (H.chart ⟨x, hWN x.property⟩ : V3) = 0
    rw [and_iff_left x.property,
      and_iff_left ((H.boundary ⟨x, hWN x.property⟩).mpr x.property)]
    exact H.link ⟨x, hWN x.property⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLDiskSideBand
section
/-!
# Pasting a disk with its actual assigned side band

The bottom map is the literal identity. Whole-band injectivity and
the exact bottom contact give the complete pasted boundary map and
its parameter-one rim. See Hudson1969, pp.15--19,58--63 and M76
derivation351. No product neighborhood is asserted here.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

local notation "I" => Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Paste the central disk and the complete assigned side band.
The exact bottom contact yields injectivity, and the full top rim
is identified in both directions. See derivation351. -/
theorem IsFinitePLBallPair.exists_disk_side_band_map
    {B q : Set E} (hB : IsFinitePLBallPair (ℝ × ℝ) B q)
    (F : E × ℝ → E) (hF : FinitePiecewiseAffineOn F (q ×ˢ I))
    (hi : InjOn F (q ×ˢ I)) (hzero : ∀ x ∈ q, F (x, 0) = x)
    (hcontact : ∀ x ∈ q ×ˢ I, F x ∈ B ↔ x.2 = 0) :
    ∃ H : (((B ×ˢ {(0 : ℝ)}) ∪ (q ×ˢ I)) : Set (E × ℝ)) ≃ₜ
        (B ∪ F '' (q ×ˢ I) : Set E), H.IsFinitePL ∧
      (∀ (x : E) (hx : x ∈ B),
        (H ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩ : E) = x) ∧
      (∀ (x : E × ℝ) (hx : x ∈ q ×ˢ I),
        (H ⟨x, Or.inr hx⟩ : E) = F x) ∧
      ∀ x : ((B ×ˢ {(0 : ℝ)}) ∪ (q ×ˢ I) : Set (E × ℝ)),
        (x : E × ℝ) ∈ q ×ˢ {1} ↔ (H x : E) ∈ F '' (q ×ˢ {1}) := by
  classical
  let base : Set (E × ℝ) := B ×ˢ {(0 : ℝ)}
  let side : Set (E × ℝ) := q ×ˢ I
  let rim : Set (E × ℝ) := q ×ˢ {(1 : ℝ)}
  let f : E × ℝ → E := fun x => if x.2 = 0 then x.1 else F x
  have hfbase (x : E × ℝ) (hx : x ∈ base) : f x = x.1 := if_pos hx.2
  have hfside (x : E × ℝ) (hx : x ∈ side) : f x = F x := by
    by_cases ht : x.2 = 0
    · change (if x.2 = 0 then x.1 else F x) = F x
      rw [if_pos ht]
      have he : x = (x.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [he, hzero x.1 hx.1]
    · exact if_neg ht
  have hbaseball := hB.prod_singleton (0 : ℝ)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKb, _⟩, _⟩, _⟩ := hbaseball
  have hfbasePL : FinitePiecewiseAffineOn f base := by
    have hfst : FinitePiecewiseAffineOn (Prod.fst : E × ℝ → E) base :=
      ⟨K, hK, hKb, K.affineOnFaces_affine
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap⟩
    exact hfst.congr (fun x hx => (hfbase x hx).symm)
  have hfsidePL : FinitePiecewiseAffineOn f side :=
    hF.congr (fun x hx => (hfside x hx).symm)
  have hf : FinitePiecewiseAffineOn f (base ∪ side) :=
    finitePiecewiseAffineOn_union hfbasePL hfsidePL
  have hcross (x y : E × ℝ) (hx : x ∈ base) (hy : y ∈ side)
      (he : f x = f y) : x = y := by
    have hyB : F y ∈ B := by rw [← hfside y hy, ← he, hfbase x hx]; exact hx.1
    have hyt : y.2 = 0 := (hcontact y hy).mp hyB
    have hFval : F y = y.1 := by
      have he' : y = (y.1, (0 : ℝ)) := Prod.ext rfl hyt
      rw [he', hzero y.1 hy.1]
    exact Prod.ext ((hfbase x hx).symm.trans (he.trans ((hfside y hy).trans hFval)))
      (hx.2.trans hyt.symm)
  have hfi : InjOn f (base ∪ side) := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Prod.ext ((hfbase x hx).symm.trans (he.trans (hfbase y hy)))
        (hx.2.trans hy.2.symm)
    · exact hcross x y hx hy he
    · exact (hcross y x hy hx he.symm).symm
    · exact hi hx hy ((hfside x hx).symm.trans (he.trans (hfside y hy)))
  have himage : f '' (base ∪ side) = B ∪ F '' side := by
    ext x
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · rw [hfbase y hy]
        exact Or.inl hy.1
      · exact Or.inr ⟨y, hy, (hfside y hy).symm⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨(x, 0), Or.inl ⟨hx, rfl⟩, hfbase (x, 0) ⟨hx, rfl⟩⟩
      · exact ⟨y, Or.inr hy, hfside y hy⟩
  have hrimside : rim ⊆ side := by
    intro x hx
    exact ⟨hx.1, by rw [show x.2 = 1 from hx.2]; exact ⟨zero_le_one, le_rfl⟩⟩
  have hrimimage : f '' rim = F '' rim := image_congr (fun x hx => hfside x (hrimside hx))
  obtain ⟨H0, _, hH0val⟩ := hf.exists_homeomorph_image hfi
  let H := H0.trans (Homeomorph.setCongr himage)
  have hHval (x : (base ∪ side : Set (E × ℝ))) : (H x : E) = f x := hH0val x
  have hH : H.IsFinitePL := ⟨f, hf, hHval⟩
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro x hx
    exact (hHval ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩).trans (hfbase (x, 0) ⟨hx, rfl⟩)
  · intro x hx
    exact (hHval ⟨x, Or.inr hx⟩).trans (hfside x hx)
  · intro x
    rw [hHval, ← hrimimage]
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨y, hy, hyx⟩
      have he : y = (x : E × ℝ) := hfi (Or.inr (hrimside hy)) x.property hyx
      exact he ▸ hy

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialPathFamily
section
/-!
# A common geometric complex for actual finite paths

Self-incidence and vertex-only intersections between whole
path carriers produce one finite geometric edge complex.
This supplies the actual common triangulation in the proper
arc disk cut. See Hudson 1969, pp. 12--19, Alexander 1924,
pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [Finite ι]

/-- Finitely many simplicial paths meeting only at vertices
of each path have one actual finite geometric complex. Its
complete carrier is exactly the union of the original paths.
No common edge enumeration or preexisting alignment is assumed.
See Hudson pp. 12--19 and M76 derivation 248. -/
theorem exists_common_simplicial_path_complex
    (n : ι → ℕ) (p : (a : ι) → Fin (n a + 2) → E)
    (hpi : ∀ a, Function.Injective (p a))
    (hself : ∀ a, ∀ i j : Fin (n a + 1),
      segment ℝ (p a i.castSucc) (p a i.succ) ∩
          segment ℝ (p a j.castSucc) (p a j.succ) ⊆
        convexHull ℝ (({p a i.castSucc, p a i.succ} : Set E) ∩
          {p a j.castSucc, p a j.succ}))
    (hvertex : ∀ a, ∀ (i : Fin (n a + 1)) (j : Fin (n a + 2)),
      p a j ∈ segment ℝ (p a i.castSucc) (p a i.succ) →
        p a j = p a i.castSucc ∨ p a j = p a i.succ)
    (hcross : ∀ a b, a ≠ b →
      pathCarrier (p a) ∩ pathCarrier (p b) ⊆ range (p a) ∩ range (p b)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      (∀ (a : ι) (i : Fin (n a + 1)),
        ({p a i.castSucc, p a i.succ} : Finset E) ∈ K.faces) ∧
      K.space = ⋃ a, pathCarrier (p a) := by
  classical
  let I := (a : ι) × Fin (n a + 1)
  let u : I → E := fun i => p i.1 i.2.castSucc
  let v : I → E := fun i => p i.1 i.2.succ
  have hne (i : I) : u i ≠ v i :=
    (hpi i.1).ne (ne_of_lt Fin.castSucc_lt_succ)
  have hinter (i j : I) : segment ℝ (u i) (v i) ∩ segment ℝ (u j) (v j) ⊆
      convexHull ℝ (({u i, v i} : Set E) ∩ {u j, v j}) := by
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    intro x hx
    by_cases hab : a = b
    · subst b
      exact hself a i j hx
    · have hxab : x ∈ pathCarrier (p a) ∩ pathCarrier (p b) :=
        ⟨mem_iUnion.mpr ⟨i, hx.1⟩, mem_iUnion.mpr ⟨j, hx.2⟩⟩
      obtain ⟨hxa, hxb⟩ := hcross a b hab hxab
      obtain ⟨k, hk⟩ := hxa
      obtain ⟨l, hl⟩ := hxb
      apply subset_convexHull ℝ _
      constructor
      · have hk' := hvertex a i k (hk.symm ▸ hx.1)
        simpa only [u, v, hk, mem_insert_iff, mem_singleton_iff] using hk'
      · have hl' := hvertex b j l (hl.symm ▸ hx.2)
        simpa only [u, v, hl, mem_insert_iff, mem_singleton_iff] using hl'
  obtain ⟨K, hK, hfaces, hspace⟩ :=
    SimplicialComplex.exists_finite_segment_complex u v hne hinter
  refine ⟨K, hK, ?_, ?_⟩
  · intro a i
    exact (hfaces _).mpr
      ⟨Finset.insert_nonempty _ _, ⟨a, i⟩, Finset.Subset.refl _⟩
  · simpa only [I, u, v, iUnion_sigma, pathCarrier] using hspace

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonPathRegionPartition
section
/-!
# Actual disk regions cut by a polygonal path

The two endpoint-matched cycles cancel their common directed
path. One common generic shear makes the signed crossing-index
partition applicable, and its inverse retains the literal
closed regions and shared arc. See Erickson, Simple Polygons,
pp. 4--9, Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- The two cycles sharing an oppositely oriented path have
crossing indices adding to the original cycle at every query.
This is a literal finite-sum identity before any simplicity
assumptions. See Erickson pp. 8--9 and M76 derivation 248. -/
theorem crossingIndex_three_paths {m n k : ℕ}
    (u : Fin (m + 2) → ℝ × ℝ) (v : Fin (n + 2) → ℝ × ℝ)
    (w : Fin (k + 2) → ℝ × ℝ)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hwu : w 0 = u 0) (hwv : w (Fin.last (k + 1)) = v 0)
    (q : ℝ × ℝ) :
    (ofPaths u v).crossingIndex q =
      (ofPaths u (fun i => w i.rev)).crossingIndex q +
        (ofPaths w v).crossingIndex q := by
  exact Fin.cyclicEdgeSum_three_paths (fun a b => PlanarSegment.crossingContribution a b q)
    (fun a b => PlanarSegment.crossingContribution_swap a b q) u v w huv hvu hwu hwv

/-- Three actual polygonal paths cut the original closed
polygon region into its two specified closed subregions.
The boundary paths meet only on the inserted path, and the
inserted path is contained in the original closed region.
All three cycle simplicity hypotheses are explicit here;
the common-complex path constructor supplies them separately.
See Erickson pp. 8--9 and M76 derivation 248. -/
theorem region_partition_three_paths {m n k : ℕ}
    (u : Fin (m + 4) → ℝ × ℝ) (v : Fin (n + 4) → ℝ × ℝ)
    (w : Fin (k + 4) → ℝ × ℝ)
    (huv : u (Fin.last (m + 3)) = v 0)
    (hvu : v (Fin.last (n + 3)) = u 0)
    (hwu : w 0 = u 0) (hwv : w (Fin.last (k + 3)) = v 0)
    (hP : (ofPaths u v).HasSimplicialEdges) (hiP : Function.Injective (ofPaths u v))
    (hQ : (ofPaths u (fun i => w i.rev)).HasSimplicialEdges)
    (hiQ : Function.Injective (ofPaths u (fun i => w i.rev)))
    (hR : (ofPaths w v).HasSimplicialEdges) (hiR : Function.Injective (ofPaths w v))
    (hwP : pathCarrier w ⊆ closure (ofPaths u v).inside)
    (hinter : pathCarrier u ∩ pathCarrier v ⊆ pathCarrier w) :
    Disjoint (ofPaths u (fun i => w i.rev)).inside (ofPaths w v).inside ∧
      closure (ofPaths u v).inside =
        closure (ofPaths u (fun i => w i.rev)).inside ∪ closure (ofPaths w v).inside ∧
      closure (ofPaths u (fun i => w i.rev)).inside ∩ closure (ofPaths w v).inside =
        pathCarrier w := by
  let P := ofPaths u v
  let Q := ofPaths u (fun i => w i.rev)
  let R := ofPaths w v
  have huv' : u (Fin.last (m + 3)) = (fun i : Fin (k + 4) => w i.rev) 0 := by
    simpa only [Fin.rev_zero] using huv.trans hwv.symm
  have hvu' : (fun i => w i.rev) (Fin.last (k + 3)) = u 0 := by
    simpa only [Fin.rev_last] using hwu
  have hPb : P.boundary ℝ = pathCarrier u ∪ pathCarrier v := boundary_ofPaths u v huv hvu
  have hQb : Q.boundary ℝ = pathCarrier u ∪ pathCarrier w := by
    dsimp only [Q]
    rw [boundary_ofPaths u (fun i => w i.rev) huv' hvu', pathCarrier_reverse]
  have hRb : R.boundary ℝ = pathCarrier w ∪ pathCarrier v :=
    boundary_ofPaths w v hwv (hvu.trans hwu.symm)
  have hBP : P.boundary ℝ ⊆ closure P.inside := by
    rw [← P.frontier_inside hP hiP]
    exact frontier_subset_closure
  have hQP : Q.boundary ℝ ⊆ closure P.inside := by
    rw [hQb]
    exact union_subset (fun x hx => hBP (hPb.symm ▸ Or.inl hx)) hwP
  have hRP : R.boundary ℝ ⊆ closure P.inside := by
    rw [hRb]
    exact union_subset hwP (fun x hx => hBP (hPb.symm ▸ Or.inr hx))
  have hcover : P.boundary ℝ ⊆ Q.boundary ℝ ∪ R.boundary ℝ := by
    rw [hPb, hQb, hRb]
    exact fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inr h))
  have hcommon : Q.boundary ℝ ∩ R.boundary ℝ = pathCarrier w := by
    rw [hQb, hRb]
    ext x
    constructor
    · rintro ⟨hu | hw, hw' | hv⟩
      · exact hw'
      · exact hinter ⟨hu, hv⟩
      · exact hw
      · exact hw
    · exact fun hx => ⟨Or.inr hx, Or.inl hx⟩
  have hfinite := (finite_range P).union ((finite_range Q).union (finite_range R))
  obtain ⟨e, he⟩ := hfinite.exists_planar_coordinates_injOn_fst
  let f := e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hnv {l : ℕ} (S : Polygon (ℝ × ℝ) (l + 3)) (hiS : Function.Injective S)
      (hS : range S ⊆ range P ∪ (range Q ∪ range R)) :
      (S.affineImage f).HasNonverticalEdges := by
    apply hasNonverticalEdges_of_injective_fst _ (by omega)
    intro i j hij
    exact hiS (he (hS (mem_range_self i)) (hS (mem_range_self j)) hij)
  have hmap {a b : ℕ} (s : Fin (a + 1) → ℝ × ℝ) (t : Fin (b + 1) → ℝ × ℝ) :
      ofPaths (e ∘ s) (e ∘ t) = (ofPaths s t).affineImage f := by
    change mk (Fin.append (Fin.init (e ∘ s)) (Fin.init (e ∘ t))) =
      mk (e ∘ Fin.append (Fin.init s) (Fin.init t))
    apply congrArg mk
    funext i
    induction i using Fin.addCases <;> simp [Fin.init, Function.comp_def]
  have hsum (q : ℝ × ℝ) : (P.affineImage f).crossingIndex q =
      (Q.affineImage f).crossingIndex q + (R.affineImage f).crossingIndex q := by
    rw [show P = ofPaths u v from rfl, show Q = ofPaths u (fun i => w i.rev) from rfl,
      show R = ofPaths w v from rfl, ← hmap, ← hmap, ← hmap]
    exact crossingIndex_three_paths (e ∘ u) (e ∘ v) (e ∘ w)
      (congrArg e huv) (congrArg e hvu) (congrArg e hwu) (congrArg e hwv) q
  obtain ⟨hdis, hwhole⟩ := region_partition_of_index_sum
    (P.affineImage f) (Q.affineImage f) (R.affineImage f)
    (P.hasSimplicialEdges_affineImage hP f e.injective) (e.injective.comp hiP)
    (hnv P hiP subset_union_left)
    (Q.hasSimplicialEdges_affineImage hQ f e.injective) (e.injective.comp hiQ)
    (hnv Q hiQ (subset_union_left.trans subset_union_right))
    (R.hasSimplicialEdges_affineImage hR f e.injective) (e.injective.comp hiR)
    (hnv R hiR (subset_union_right.trans subset_union_right))
    (by rw [affineImage_boundary, closure_inside_linearImage]; exact image_mono hQP)
    (by rw [affineImage_boundary, closure_inside_linearImage]; exact image_mono hRP)
    (by simp only [affineImage_boundary, ← image_union]; exact image_mono hcover) hsum
  rw [inside_linearImage, inside_linearImage] at hdis
  have hdis' : Disjoint Q.inside R.inside := (disjoint_image_iff e.injective).mp hdis
  refine ⟨hdis', ?_, ?_⟩
  · apply (image_injective.mpr e.injective)
    rw [P.closure_inside_linearImage e, Q.closure_inside_linearImage e,
      R.closure_inside_linearImage e] at hwhole
    simpa only [image_union] using hwhole
  · rw [Q.closure_inside_inter_eq_boundary_inter R hQ hiQ hR hiR hdis', hcommon]

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonProperArcCut
section
/-!
# The two actual disks of a proper polygonal arc cut

Construct the three simple cycles from their actual paths in
one geometric complex. A proper interior path then cuts the
whole original disk into two finite PL disks, retaining both
complete rims, their exact common arc and the original outer
boundary contacts. See Erickson, Simple Polygons, pp. 8--9,
Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- A properly embedded finite polygonal path cuts an actual
polygon disk into two finite PL disk pairs. All path segments
belong to one actual geometric complex; each path has at least
three edges, obtainable by subdivision before applying this
theorem. Complete boundary and outer-rim contact formulas are
retained for subsequent simultaneous local level charts.
See Alexander pp. 6--7 and M76 derivation 248. -/
theorem exists_finitePL_disk_cut_of_paths {m n k : ℕ}
    (K : SimplicialComplex ℝ (ℝ × ℝ))
    (u : Fin (m + 4) → ℝ × ℝ) (v : Fin (n + 4) → ℝ × ℝ)
    (w : Fin (k + 4) → ℝ × ℝ)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (huv : u (Fin.last (m + 3)) = v 0)
    (hvu : v (Fin.last (n + 3)) = u 0)
    (hwu : w 0 = u 0) (hwv : w (Fin.last (k + 3)) = v 0)
    (huK : ∀ i : Fin (m + 3), ({u i.castSucc, u i.succ} : Finset (ℝ × ℝ)) ∈ K.faces)
    (hvK : ∀ i : Fin (n + 3), ({v i.castSucc, v i.succ} : Finset (ℝ × ℝ)) ∈ K.faces)
    (hwK : ∀ i : Fin (k + 3), ({w i.castSucc, w i.succ} : Finset (ℝ × ℝ)) ∈ K.faces)
    (hinter : pathCarrier u ∩ pathCarrier v ⊆ {u 0, v 0})
    (hproper : pathCarrier w \ {u 0, v 0} ⊆ (ofPaths u v).inside) :
    ∃ d₀ d₁ : Set (ℝ × ℝ),
      IsFinitePLBallPair (ℝ × ℝ) d₀ (pathCarrier u ∪ pathCarrier w) ∧
      IsFinitePLBallPair (ℝ × ℝ) d₁ (pathCarrier w ∪ pathCarrier v) ∧
      d₀ ∪ d₁ = closure (ofPaths u v).inside ∧
      d₀ ∩ d₁ = pathCarrier w ∧
      d₀ ∩ (ofPaths u v).boundary ℝ = pathCarrier u ∧
      d₁ ∩ (ofPaths u v).boundary ℝ = pathCarrier v := by
  classical
  let P := ofPaths u v
  let Q := ofPaths u (fun i => w i.rev)
  let R := ofPaths w v
  have hrange {j : ℕ} (a : Fin (j + 2) → ℝ × ℝ) : range a ⊆ pathCarrier a := by
    rintro _ ⟨i, rfl⟩
    exact vertex_mem_pathCarrier a i
  have hP : P.HasSimplicialEdges := hasSimplicialEdges_ofPaths K u v huv hvu huK hvK
  have hiP : Function.Injective P := injective_ofPaths u v hu hv huv hvu
    ((inter_subset_inter (hrange u) (hrange v)).trans hinter)
  have hPb : P.boundary ℝ = pathCarrier u ∪ pathCarrier v := boundary_ofPaths u v huv hvu
  have hwend : {u 0, v 0} ⊆ pathCarrier w := by
    rintro x (rfl | hx)
    · rw [← hwu]
      exact vertex_mem_pathCarrier w 0
    · have hx' : x = v 0 := hx
      rw [hx', ← hwv]
      exact vertex_mem_pathCarrier w (Fin.last (k + 3))
  have hendsu : {u 0, v 0} ⊆ pathCarrier u := by
    rintro x (rfl | hx)
    · exact vertex_mem_pathCarrier u 0
    · have hx' : x = v 0 := hx
      rw [hx', ← huv]
      exact vertex_mem_pathCarrier u (Fin.last (m + 3))
  have hendsv : {u 0, v 0} ⊆ pathCarrier v := by
    rintro x (rfl | hx)
    · rw [← hvu]
      exact vertex_mem_pathCarrier v (Fin.last (n + 3))
    · have hx' : x = v 0 := hx
      rw [hx']
      exact vertex_mem_pathCarrier v 0
  have hwcontact : pathCarrier w ∩ (pathCarrier u ∪ pathCarrier v) ⊆ {u 0, v 0} := by
    intro x hx
    by_contra hn
    exact (hproper ⟨hx.1, hn⟩).1 (hPb.symm ▸ hx.2)
  have hwP : pathCarrier w ⊆ closure P.inside := by
    intro x hx
    by_cases he : x ∈ ({u 0, v 0} : Set (ℝ × ℝ))
    · apply frontier_subset_closure
      rw [P.frontier_inside hP hiP, hPb]
      exact Or.inl (hendsu he)
    · exact subset_closure (hproper ⟨hx, he⟩)
  have huv' : u (Fin.last (m + 3)) = (fun i : Fin (k + 4) => w i.rev) 0 := by
    simpa only [Fin.rev_zero] using huv.trans hwv.symm
  have hvu' : (fun i => w i.rev) (Fin.last (k + 3)) = u 0 := by
    simpa only [Fin.rev_last] using hwu
  have hwK' : ∀ i : Fin (k + 3),
      ({w i.castSucc.rev, w i.succ.rev} : Finset (ℝ × ℝ)) ∈ K.faces := by
    intro i
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Finset.pair_comm] using hwK i.rev
  have hQ : Q.HasSimplicialEdges :=
    hasSimplicialEdges_ofPaths K u (fun i => w i.rev) huv' hvu' huK hwK'
  have hR : R.HasSimplicialEdges :=
    hasSimplicialEdges_ofPaths K w v hwv (hvu.trans hwu.symm) hwK hvK
  have hiQ : Function.Injective Q := by
    apply injective_ofPaths u (fun i => w i.rev) hu (hw.comp Fin.rev_injective) huv' hvu'
    intro x hx
    have hxw : x ∈ pathCarrier w := by
      rw [← pathCarrier_reverse w]
      exact hrange (fun i => w i.rev) hx.2
    simpa only [Fin.rev_zero, hwv] using hwcontact ⟨hxw, Or.inl (hrange u hx.1)⟩
  have hiR : Function.Injective R := by
    apply injective_ofPaths w v hw hv hwv (hvu.trans hwu.symm)
    intro x hx
    simpa only [hwu] using hwcontact ⟨hrange w hx.1, Or.inr (hrange v hx.2)⟩
  obtain ⟨_, hwhole, hcommon⟩ := region_partition_three_paths u v w huv hvu hwu hwv
    hP hiP hQ hiQ hR hiR hwP (hinter.trans hwend)
  have hQb : Q.boundary ℝ = pathCarrier u ∪ pathCarrier w := by
    dsimp only [Q]
    rw [boundary_ofPaths u (fun i => w i.rev) huv' hvu', pathCarrier_reverse]
  have hRb : R.boundary ℝ = pathCarrier w ∪ pathCarrier v :=
    boundary_ofPaths w v hwv (hvu.trans hwu.symm)
  have hd₀ : IsFinitePLBallPair (ℝ × ℝ) (closure Q.inside) (pathCarrier u ∪ pathCarrier w) := by
    rw [← hQb]
    exact Q.isFinitePLBallPair_closed_inside hQ hiQ
  have hd₁ : IsFinitePLBallPair (ℝ × ℝ) (closure R.inside) (pathCarrier w ∪ pathCarrier v) := by
    rw [← hRb]
    exact R.isFinitePLBallPair_closed_inside hR hiR
  refine ⟨closure Q.inside, closure R.inside, hd₀, hd₁, hwhole.symm, hcommon, ?_, ?_⟩
  · rw [hPb]
    ext x
    constructor
    · rintro ⟨hx, hu' | hv'⟩
      · exact hu'
      · have hxw : x ∈ pathCarrier w := hcommon ▸ And.intro hx (hd₁.1 (Or.inr hv'))
        exact hendsu (hwcontact ⟨hxw, Or.inr hv'⟩)
    · exact fun hx => ⟨hd₀.1 (Or.inl hx), Or.inl hx⟩
  · rw [hPb]
    ext x
    constructor
    · rintro ⟨hx, hu' | hv'⟩
      · have hxw : x ∈ pathCarrier w := hcommon ▸ And.intro (hd₀.1 (Or.inl hu')) hx
        exact hendsv (hwcontact ⟨hxw, Or.inl hu'⟩)
      · exact hv'
    · exact fun hx => ⟨hd₁.1 (Or.inr hx), Or.inr hx⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexProperArcCut
section
/-!
# Actual proper-arc cuts of a convex planar disk

Marked finite PL interval charts construct the three actual
paths and their common geometric complex. The literal polygon
cycles then cut the original convex disk into two finite PL
disks, retaining every complete boundary contact. See Erickson,
Simple Polygons, pp. 8--9, Alexander 1924, pp. 6--7 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

/-- A proper finite PL arc cuts a compact convex planar disk
whose boundary is given as two marked PL intervals. The two
pieces retain exactly the original outer arcs and common arc.
No polygon or common triangulation is assumed as input.
See Alexander pp. 6--7 and M76 derivation 248. -/
theorem IsCompact.exists_finitePL_disk_cut_of_proper_arc
    {C U V W : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hC : IsCompact C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hU : IsFinitePLBallPair ℝ U {a, b})
    (hV : IsFinitePLBallPair ℝ V {a, b})
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hUV : U ∩ V ⊆ {a, b}) (hrim : U ∪ V = frontier C)
    (hproper : W \ {a, b} ⊆ interior C) :
    ∃ d₀ d₁ : Set (ℝ × ℝ),
      IsFinitePLBallPair (ℝ × ℝ) d₀ (U ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) d₁ (W ∪ V) ∧
      d₀ ∪ d₁ = C ∧ d₀ ∩ d₁ = W ∧
      d₀ ∩ frontier C = U ∧ d₁ ∩ frontier C = V := by
  classical
  let A : Fin 3 → Set (ℝ × ℝ) := ![U, V, W]
  have hA (i : Fin 3) : IsFinitePLBallPair ℝ (A i) {a, b} := by
    fin_cases i
    · exact hU
    · exact hV
    · exact hW
  choose n p hpi hp0 hp1 hcarrier hself hvertex using
    fun i => (hA i).exists_simplicial_path_with_endpoints hab
  have hWcontact : W ∩ (U ∪ V) ⊆ {a, b} := by
    intro x hx
    by_contra hnot
    have hfront : x ∈ frontier C := hrim ▸ hx.2
    exact hfront.2 (hproper ⟨hx.1, hnot⟩)
  have hcontact (i j : Fin 3) (hij : i ≠ j) : A i ∩ A j ⊆ {a, b} := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hUV
    · exact fun _ hx => hWcontact ⟨hx.2, Or.inl hx.1⟩
    · exact fun _ hx => hUV ⟨hx.2, hx.1⟩
    · exact (hij rfl).elim
    · exact fun _ hx => hWcontact ⟨hx.2, Or.inr hx.1⟩
    · exact fun _ hx => hWcontact ⟨hx.1, Or.inl hx.2⟩
    · exact fun _ hx => hWcontact ⟨hx.1, Or.inr hx.2⟩
    · exact (hij rfl).elim
  have hrange (i : Fin 3) : ({a, b} : Set (ℝ × ℝ)) ⊆ range (p i) := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨0, (hp0 i).trans hx.symm⟩
    · exact ⟨Fin.last (n i + 3), (hp1 i).trans hx.symm⟩
  have hcross (i j : Fin 3) (hij : i ≠ j) :
      Polygon.pathCarrier (p i) ∩ Polygon.pathCarrier (p j) ⊆ range (p i) ∩ range (p j) := by
    rw [hcarrier i, hcarrier j]
    exact (hcontact i j hij).trans (fun _ hx => ⟨hrange i hx, hrange j hx⟩)
  obtain ⟨K, _, hKedge, _⟩ := Polygon.exists_common_simplicial_path_complex
    (fun i => n i + 2) p hpi hself hvertex hcross
  let u := p 0
  let v : Fin (n 1 + 4) → ℝ × ℝ := fun i => p 1 i.rev
  let w := p 2
  have hu0 : u 0 = a := hp0 0
  have hu1 : u (Fin.last (n 0 + 3)) = b := hp1 0
  have hv0 : v 0 = b := by simpa only [v, Fin.rev_zero] using hp1 1
  have hv1 : v (Fin.last (n 1 + 3)) = a := by simpa only [v, Fin.rev_last] using hp0 1
  have hw0 : w 0 = a := hp0 2
  have hw1 : w (Fin.last (n 2 + 3)) = b := hp1 2
  have huv : u (Fin.last (n 0 + 3)) = v 0 := hu1.trans hv0.symm
  have hvu : v (Fin.last (n 1 + 3)) = u 0 := hv1.trans hu0.symm
  have huK : ∀ i : Fin (n 0 + 3),
      ({u i.castSucc, u i.succ} : Finset (ℝ × ℝ)) ∈ K.faces := hKedge 0
  have hvK : ∀ i : Fin (n 1 + 3),
      ({v i.castSucc, v i.succ} : Finset (ℝ × ℝ)) ∈ K.faces := by
    intro i
    simpa only [v, Fin.rev_castSucc, Fin.rev_succ, Finset.pair_comm] using hKedge 1 i.rev
  have hwK : ∀ i : Fin (n 2 + 3),
      ({w i.castSucc, w i.succ} : Finset (ℝ × ℝ)) ∈ K.faces := hKedge 2
  have huC : Polygon.pathCarrier u = U := hcarrier 0
  have hvC : Polygon.pathCarrier v = V := (Polygon.pathCarrier_reverse (p 1)).trans (hcarrier 1)
  have hwC : Polygon.pathCarrier w = W := hcarrier 2
  have hui : Function.Injective u := hpi 0
  have hvi : Function.Injective v := (hpi 1).comp Fin.rev_injective
  have hwi : Function.Injective w := hpi 2
  have hpaths : Polygon.pathCarrier u ∩ Polygon.pathCarrier v ⊆ {u 0, v 0} := by
    rw [huC, hvC, hu0, hv0]
    exact hUV
  let P := Polygon.ofPaths u v
  have hP : P.HasSimplicialEdges := Polygon.hasSimplicialEdges_ofPaths K u v huv hvu huK hvK
  have hiP : Function.Injective P := by
    apply Polygon.injective_ofPaths u v hui hvi huv hvu
    intro x hx
    obtain ⟨i, hi⟩ := hx.1
    obtain ⟨j, hj⟩ := hx.2
    exact hpaths ⟨hi ▸ Polygon.vertex_mem_pathCarrier u i,
      hj ▸ Polygon.vertex_mem_pathCarrier v j⟩
  have hfront : frontier C = P.boundary ℝ := by
    dsimp only [P]
    rw [Polygon.boundary_ofPaths u v huv hvu, huC, hvC]
    exact hrim.symm
  have hPC : closure P.inside = C :=
    P.closure_inside_eq_of_compact_convex hP hiP hC hcv hne hfront
  have hPi : interior C = P.inside := by
    rw [← hPC]
    exact P.interior_closure_inside hP hiP
  have hproper' : Polygon.pathCarrier w \ {u 0, v 0} ⊆ P.inside := by
    rw [hwC, hu0, hv0, ← hPi]
    exact hproper
  obtain ⟨d₀, d₁, hd₀, hd₁, hwhole, hcommon, houter₀, houter₁⟩ :=
    Polygon.exists_finitePL_disk_cut_of_paths K u v w hui hvi hwi huv hvu
      (hw0.trans hu0.symm) (hw1.trans hv0.symm) huK hvK hwK hpaths hproper'
  refine ⟨d₀, d₁, ?_, ?_, hwhole.trans hPC, hcommon.trans hwC, ?_, ?_⟩
  · simpa only [huC, hwC] using hd₀
  · simpa only [hwC, hvC] using hd₁
  · rw [hfront]
    exact houter₀.trans huC
  · rw [hfront]
    exact houter₁.trans hvC

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.FinitePLProperArcCut
section
/-!
# Proper-arc cuts of actual finite PL disks

One fixed convex model transports the three marked intervals,
the actual planar cut, and both resulting pieces. Exact union,
shared arc and full outer contacts are retained in the original
ambient space. See Hudson 1969, pp. 15--19, Alexander 1924,
pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A proper finite PL interval cuts an actual finite PL disk
into two disk pairs with exact whole-arc intersection and exact
outer boundary contacts. The outer boundary is specified by
its two marked PL intervals. See Alexander pp. 6--7 and
M76 derivation 248. -/
theorem IsFinitePLBallPair.exists_proper_arc_cut
    {s q U V W : Set E} {a b : E}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (hU : IsFinitePLBallPair ℝ U {a, b})
    (hV : IsFinitePLBallPair ℝ V {a, b})
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hUV : U ∩ V ⊆ {a, b}) (hrim : U ∪ V = q)
    (hproper : W \ {a, b} ⊆ s \ q) :
    ∃ d₀ d₁ : Set E,
      IsFinitePLBallPair (ℝ × ℝ) d₀ (U ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) d₁ (W ∪ V) ∧
      d₀ ∪ d₁ = s ∧ d₀ ∩ d₁ = W ∧ d₀ ∩ q = U ∧ d₁ ∩ q = V := by
  obtain ⟨hqs, C, hC, hcv, hne, e, he, heb⟩ := hs
  have hUs : U ⊆ s := (subset_union_left.trans hrim.subset).trans hqs
  have hVs : V ⊆ s := (subset_union_right.trans hrim.subset).trans hqs
  have habs : ({a, b} : Set E) ⊆ s := hU.1.trans hUs
  have hWs : W ⊆ s := by
    intro x hx
    by_cases hm : x ∈ ({a, b} : Set E)
    · exact habs hm
    · exact (hproper ⟨hx, hm⟩).1
  have has : a ∈ s := habs (by simp)
  have hbs : b ∈ s := habs (by simp)
  have hecopy := he
  obtain ⟨f, hf, heval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  have hgf : LeftInvOn g f s := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← hgval, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← hgval ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have hfmap (x : E) (hx : x ∈ s) : f x ∈ C := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hgmap (y : ℝ × ℝ) (hy : y ∈ C) : g y ∈ s := by
    rw [← hgval ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hbound (x : E) (hx : x ∈ s) : x ∈ q ↔ f x ∈ frontier C := by
    simpa only [heval] using heb ⟨x, hx⟩
  have hfbound : f '' q = frontier C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hbound x (hqs hx)).mp hx
    · intro hy
      have hyC := hC.isClosed.frontier_subset hy
      refine ⟨g y, (hbound _ (hgmap y hyC)).mpr ?_, hfg hyC⟩
      rwa [hfg hyC]
  have hgfimage {t : Set E} (ht : t ⊆ s) : g '' (f '' t) = t := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      rw [hgf (ht hy)] at hyx
      exact hyx ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (ht hx)⟩
  have hgC : g '' C = s := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hgmap y hy
    · intro x hx
      exact ⟨f x, hfmap x hx, hgf hx⟩
  have hgbound : g '' frontier C = q := by
    rw [← hfbound]
    exact hgfimage hqs
  have hUi : IsFinitePLBallPair ℝ (f '' U) {f a, f b} := by
    simpa only [image_pair] using hU.image_of_subset hf hUs hgf.injOn
  have hVi : IsFinitePLBallPair ℝ (f '' V) {f a, f b} := by
    simpa only [image_pair] using hV.image_of_subset hf hVs hgf.injOn
  have hWi : IsFinitePLBallPair ℝ (f '' W) {f a, f b} := by
    simpa only [image_pair] using hW.image_of_subset hf hWs hgf.injOn
  have habi : f a ≠ f b := fun h => hab (hgf.injOn has hbs h)
  have hUVi : (f '' U) ∩ (f '' V) ⊆ {f a, f b} := by
    rw [← hgf.injOn.image_inter hUs hVs, ← image_pair]
    exact image_mono hUV
  have hrimi : (f '' U) ∪ (f '' V) = frontier C := by
    rw [← image_union, hrim, hfbound]
  have hproperi : (f '' W) \ {f a, f b} ⊆ interior C := by
    rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
    have hxnot : x ∉ ({a, b} : Set E) := by
      intro hx'
      apply hnot
      rw [← image_pair]
      exact mem_image_of_mem f hx'
    have hxproper := hproper ⟨hx, hxnot⟩
    by_contra hni
    exact hxproper.2 ((hbound x hxproper.1).mpr
      ⟨subset_closure (hfmap x hxproper.1), hni⟩)
  obtain ⟨D₀, D₁, hD₀, hD₁, hwhole, hcommon, houter₀, houter₁⟩ :=
    hC.exists_finitePL_disk_cut_of_proper_arc hcv hne hUi hVi hWi habi hUVi hrimi hproperi
  have hD₀C : D₀ ⊆ C := subset_union_left.trans hwhole.subset
  have hD₁C : D₁ ⊆ C := subset_union_right.trans hwhole.subset
  have hd₀ := hD₀.image_of_subset hg hD₀C hfg.injOn
  have hd₁ := hD₁.image_of_subset hg hD₁C hfg.injOn
  rw [image_union, hgfimage hUs, hgfimage hWs] at hd₀
  rw [image_union, hgfimage hWs, hgfimage hVs] at hd₁
  refine ⟨g '' D₀, g '' D₁, hd₀, hd₁, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, hwhole, hgC]
  · rw [← hfg.injOn.image_inter hD₀C hD₁C, hcommon, hgfimage hWs]
  · rw [← hgbound, ← hfg.injOn.image_inter hD₀C hC.isClosed.frontier_subset,
      houter₀, hgfimage hUs]
  · rw [← hgbound, ← hfg.injOn.image_inter hD₁C hC.isClosed.frontier_subset,
      houter₁, hgfimage hVs]

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PlanarDiskConvexContainment
section
/-!
# Convex containment of actual planar finite PL disks

An actual finite PL disk with a simple polygon as its specified
boundary is the closed canonical inside of that polygon. Affine
plane coordinates therefore put every planar disk in any convex
set containing its boundary vertices, including an open convex
set. See Alexander 1924, pp. 6--8, Erickson, Simple Polygons,
pp. 8--9 and M76 derivation 278b.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

/-- A finite PL disk in the real plane is exactly the closed
canonical inside of its specified simple polygon boundary.
See Alexander pp. 6--8 and M76 derivation 278b. -/
theorem IsFinitePLBallPair.eq_closure_polygon_inside {n : ℕ}
    {d : Set (ℝ × ℝ)} (P : Polygon (ℝ × ℝ) (n + 3))
    (hd : IsFinitePLBallPair (ℝ × ℝ) d (P.boundary ℝ))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    d = closure P.inside := by
  rw [P.inside_eq_of_open_bounded_frontier hP hinj isOpen_interior
    (hd.isCompact.isBounded.subset interior_subset)
    (hd.isConnected_interior_of_finrank_eq rfl).nonempty
    (hd.frontier_interior_of_finrank_eq rfl)]
  exact (hd.closure_interior_of_finrank_eq rfl).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every actual finite PL disk in a nonconstant affine plane
of a three-dimensional space lies in any convex set containing
its simple polygon's vertices. The convex set need not be closed.
See Alexander pp. 6--8 and M76 derivation 278b. -/
theorem IsFinitePLBallPair.subset_convex_of_planar_polygon_boundary {n : ℕ}
    {d C : Set E} (P : Polygon E (n + 3))
    (hd : IsFinitePLBallPair (ℝ × ℝ) d (P.boundary ℝ))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (hdplane : d ⊆ {x | A x = 0}) (hC : Convex ℝ C) (hPC : range P ⊆ C) :
    d ⊆ C := by
  obtain ⟨a, r, _, hright, _⟩ := A.exists_zeroLevel_coordinates hA
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  let Q := P.affineImage r.toAffineMap
  have hQ := P.affineImage_of_leftInvOn hP hinj r.toAffineMap a.toAffineMap
    (fun x hx => hright (hdplane (hd.1 hx)))
  have hdQ : IsFinitePLBallPair (ℝ × ℝ) (r '' d) (Q.boundary ℝ) := by
    simpa only [Q, Polygon.affineImage_boundary, ContinuousAffineMap.coe_toAffineMap] using
      hd.affine_image r (hright.injOn.mono hdplane)
  have heq := hdQ.eq_closure_polygon_inside Q hQ.2.1 hQ.1
  have hvertices : range Q ⊆ a ⁻¹' C := by
    rintro y ⟨i, rfl⟩
    change a (r (P i)) ∈ C
    rw [hright (hdplane (hd.1 (P.vertex_mem_boundary i)))]
    exact hPC (mem_range_self i)
  have hinside := Q.closure_inside_subset_convex hQ.2.1 hQ.1
    (hC.affine_preimage a.toAffineMap) hvertices
  intro x hx
  have hax := hinside (heq.subset (mem_image_of_mem r hx))
  change a (r x) ∈ C at hax
  rwa [hright (hdplane hx)] at hax

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PlanarPLDiskUniqueness
section
/-!
# Uniqueness of the actual planar disk with a prescribed rim

Two planar finite PL disks with the same complete boundary
are the same closed polygon inside. One affine retraction
returns this equality to the original height plane. See
Alexander 1924, pp. 6--8 and M76 derivation 248g.
-/

set_option autoImplicit false

open Set

namespace Set

/-- Actual finite PL disks in the real plane with the same
complete rim are equal. No common model chart or convexity
is assumed. See Alexander pp. 6--8 and derivation248g. -/
theorem IsFinitePLBallPair.eq_of_same_planar_rim {d e q : Set (ℝ × ℝ)}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) (he : IsFinitePLBallPair (ℝ × ℝ) e q) :
    d = e := by
  obtain ⟨n, P, hPi, hPe, hPq⟩ := hd.exists_polygon_boundary
  have hdP : IsFinitePLBallPair (ℝ × ℝ) d (P.boundary ℝ) := by rwa [hPq]
  have heP : IsFinitePLBallPair (ℝ × ℝ) e (P.boundary ℝ) := by rwa [hPq]
  exact (hdP.eq_closure_polygon_inside P hPe hPi).trans
    (heP.eq_closure_polygon_inside P hPe hPi).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Two finite PL disks in the same nonconstant affine plane
of a three-dimensional space with the same complete rim are
equal as actual subsets. The coordinate retraction is shared
by both disks. See Alexander pp. 6--8 and derivation248g. -/
theorem IsFinitePLBallPair.eq_of_same_rim_in_affine_plane {d e q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) (he : IsFinitePLBallPair (ℝ × ℝ) e q)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    {c : ℝ} (hdplane : d ⊆ {x | A x = c}) (heplane : e ⊆ {x | A x = c}) :
    d = e := by
  let B := A - AffineMap.const ℝ E c
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  have hdB : d ⊆ {x | B x = 0} := by
    intro x hx
    change A x - c = 0
    exact sub_eq_zero.mpr (hdplane hx)
  have heB : e ⊆ {x | B x = 0} := by
    intro x hx
    change A x - c = 0
    exact sub_eq_zero.mpr (heplane hx)
  obtain ⟨a, r, _, hleft, _⟩ := B.exists_zeroLevel_coordinates hB
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  have hrd := hd.affine_image r (hleft.injOn.mono hdB)
  have hre := he.affine_image r (hleft.injOn.mono heB)
  exact (hleft.injOn.image_eq_image_iff hdB heB).mp (hrd.eq_of_same_planar_rim hre)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLSubdiskUniqueness
section
/-!
# Uniqueness of subdisks with a fixed rim inside one PL disk

One fixed planar model transports both actual subdisks and
their common rim. Planar uniqueness then returns equality in
the original ambient space. See Alexander 1924, pp. 6--8,
Hudson 1969, pp. 15--19 and M76 derivation 287.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Two actual finite PL subdisks contained in the same
finite PL disk and having the same complete rim are equal.
The common containing disk supplies a single planar model.
See Alexander pp. 6--8 and M76 derivation 287. -/
theorem IsFinitePLBallPair.subdisks_eq_of_same_rim {s q d e r : Set E}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d r)
    (he : IsFinitePLBallPair (ℝ × ℝ) e r) (hds : d ⊆ s) (hes : e ⊆ s) : d = e := by
  obtain ⟨_, C, _, _, _, H, hH, _⟩ := hs
  obtain ⟨f, hf, hHf⟩ := hH
  have hfi : InjOn f s := by
    intro x hx y hy hxy
    have hxyH : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHf ⟨x, hx⟩).trans (hxy.trans (hHf ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hxyH)
  have hfd := hd.image_of_subset hf hds hfi
  have hfe := he.image_of_subset hf hes hfi
  exact (hfi.image_eq_image_iff hds hes).mp (hfd.eq_of_same_planar_rim hfe)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLBoundaryAttachedDisk
section
/-!
# The actual complement of a boundary-attached subdisk

A proper arc cuts the original containing disk. Common-model
disk uniqueness identifies the first piece with the already
chosen subdisk, giving its literal complementary closed disk.
See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19 and
M76 derivation 287.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Removing an actual boundary-attached disk except its
shared inner arc leaves a finite PL disk with its exact full
rim. Both outer contacts and the entire union are retained.
The complementary boundary interval is explicit.
See Alexander pp. 6--8 and M76 derivation 287. -/
theorem IsFinitePLBallPair.boundary_attached_disk_complement
    {s q D U V W : Set E} {a b : E}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (hD : IsFinitePLBallPair (ℝ × ℝ) D (U ∪ W)) (hDs : D ⊆ s)
    (hU : IsFinitePLBallPair ℝ U {a, b})
    (hV : IsFinitePLBallPair ℝ V {a, b})
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hUV : U ∩ V ⊆ {a, b}) (hrim : U ∪ V = q)
    (hproper : W \ {a, b} ⊆ s \ q) :
    IsFinitePLBallPair (ℝ × ℝ) (s \ (D \ W)) (W ∪ V) ∧
      D ∪ (s \ (D \ W)) = s ∧ D ∩ (s \ (D \ W)) = W ∧
      D ∩ q = U ∧ (s \ (D \ W)) ∩ q = V := by
  obtain ⟨d₀, d₁, hd₀, hd₁, hwhole, hcommon, houter₀, houter₁⟩ :=
    hs.exists_proper_arc_cut hU hV hW hab hUV hrim hproper
  have hD₀ : D = d₀ := hs.subdisks_eq_of_same_rim hD hd₀ hDs
    (subset_union_left.trans hwhole.subset)
  subst d₀
  have hactual : d₁ = s \ (D \ W) := by
    ext x
    have hc : (x ∈ D ∨ x ∈ d₁) ↔ x ∈ s := Set.ext_iff.mp hwhole x
    have hi : (x ∈ D ∧ x ∈ d₁) ↔ x ∈ W := Set.ext_iff.mp hcommon x
    change x ∈ d₁ ↔ x ∈ s ∧ ¬ (x ∈ D ∧ x ∉ W)
    tauto
  rw [hactual] at hd₁ hwhole hcommon houter₁
  exact ⟨hd₁, hwhole, hcommon, houter₀, houter₁⟩

/-- An actual disk attached along a prescribed outer rim
interval has its complementary interval and closed disk
constructed internally. All contacts use the original sets.
See Alexander pp. 6--8 and M76 derivation 287. -/
theorem IsFinitePLBallPair.exists_boundary_attached_disk_complement
    {s q D U W : Set E} {a b : E}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (hD : IsFinitePLBallPair (ℝ × ℝ) D (U ∪ W)) (hDs : D ⊆ s)
    (hU : IsFinitePLBallPair ℝ U {a, b}) (hUq : U ⊆ q)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hproper : W \ {a, b} ⊆ s \ q) :
    ∃ V : Set E, IsFinitePLBallPair ℝ V {a, b} ∧
      U ∪ V = q ∧ U ∩ V = {a, b} ∧
      IsFinitePLBallPair (ℝ × ℝ) (s \ (D \ W)) (W ∪ V) ∧
      D ∪ (s \ (D \ W)) = s ∧ D ∩ (s \ (D \ W)) = W ∧
      D ∩ q = U ∧ (s \ (D \ W)) ∩ q = V := by
  obtain ⟨V, hV, hrim, hUV⟩ := hs.exists_boundary_arc_complement hU hUq hab
  exact ⟨V, hV, hrim, hUV,
    hs.boundary_attached_disk_complement hD hDs hU hV hW hab hUV.subset hrim hproper⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBoundaryBandComplement
section
/-!
# The actual disk left by an assigned boundary band

Split the original rim into two intervals. Remove the two literal
image rectangles successively using the checked attached-disk
complement. The remaining disk has exactly the parameter-one rim.
No annulus-complement or remaining-cap premise is used. See Hudson
1969, pp.15--19, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

local notation "I" => Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem band_rectangle_data
    {q U : Set E} {a b : E} (hU : IsFinitePLBallPair ℝ U {a, b})
    (hab : a ≠ b) (hUq : U ⊆ q) (f : E × ℝ → E)
    (hf : FinitePiecewiseAffineOn f (q ×ˢ I)) (hi : InjOn f (q ×ˢ I))
    (hzero : ∀ x ∈ q, f (x, 0) = x) :
    IsFinitePLBallPair (ℝ × ℝ) (f '' (U ×ˢ I))
        (U ∪ ((f '' ({a, b} ×ˢ I)) ∪ (f '' (U ×ˢ {1})))) ∧
      IsFinitePLBallPair ℝ ((f '' ({a, b} ×ˢ I)) ∪ (f '' (U ×ˢ {1}))) {a, b} ∧
      IsFinitePLBallPair ℝ (f '' (U ×ˢ {1})) {f (a, 1), f (b, 1)} ∧
      IsFinitePLBallPair ℝ ((f '' ({a, b} ×ˢ I)) ∪ U) {f (a, 1), f (b, 1)} := by
  have hrect := hU.prod (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one))
  have hsub : U ×ˢ I ⊆ q ×ˢ I := prod_mono hUq Subset.rfl
  have ha : a ∈ q := hUq (hU.1 (Or.inl rfl))
  have hb : b ∈ q := hUq (hU.1 (Or.inr rfl))
  have hbottom : f '' (U ×ˢ ({0} : Set ℝ)) = U := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      change t = 0 at ht
      rw [ht, hzero y (hUq hy)]
      exact hy
    · intro hx
      exact ⟨(x, 0), ⟨hx, rfl⟩, hzero x (hUq hx)⟩
  have hfalse := hU.interval_prism_rim_arcs hab (show (0 : ℝ) < 1 from zero_lt_one) false
  have htrue := hU.interval_prism_rim_arcs hab (show (0 : ℝ) < 1 from zero_lt_one) true
  dsimp only at hfalse htrue
  simp only [Bool.false_eq_true, if_false, if_true] at hfalse htrue
  have hside (j : Bool) :
      ({a, b} ×ˢ I) ∪ (U ×ˢ {if j then 0 else 1}) ⊆ q ×ˢ I := by
    rintro x (hx | hx)
    · exact ⟨hUq (hU.1 hx.1), hx.2⟩
    · refine ⟨hUq hx.1, ?_⟩
      have ht : x.2 = if j then 0 else 1 := hx.2
      rw [ht]
      cases j <;> exact ⟨by norm_num, by norm_num⟩
  have htop : U ×ˢ ({1} : Set ℝ) ⊆ q ×ˢ I := by
    intro x hx
    refine ⟨hUq hx.1, ?_⟩
    rw [show x.2 = 1 from hx.2]
    exact ⟨zero_le_one, le_rfl⟩
  have hball := hrect.image_of_subset hf hsub hi
  rw [← hfalse.2.2.1, image_union, hbottom, image_union] at hball
  have hlow := hfalse.2.1.image_of_subset hf (hside false) hi
  have hupp := htrue.2.1.image_of_subset hf (hside true) hi
  have htopBall := htrue.1.image_of_subset hf htop hi
  refine ⟨hball, ?_, ?_, ?_⟩
  · simpa only [image_union, image_pair, hzero a ha, hzero b hb] using hlow
  · simpa only [image_pair] using htopBall
  · simpa only [image_union, hbottom, image_pair] using hupp

/-- An actual finite PL band on the full rim of a disk leaves a
literal finite PL disk with the full parameter-one curve as rim.
The band is jointly injective and meets the original rim exactly at
parameter zero. See Hudson pp.15--19 and derivation351. -/
theorem IsFinitePLBallPair.boundary_band_complement
    {s q : Set E} (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    {a b : E} (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b)
    (f : E × ℝ → E) (hf : FinitePiecewiseAffineOn f (q ×ˢ I))
    (hi : InjOn f (q ×ˢ I)) (hinside : MapsTo f (q ×ˢ I) s)
    (hzero : ∀ x ∈ q, f (x, 0) = x)
    (hproper : ∀ x ∈ q ×ˢ I, f x ∈ q ↔ x.2 = 0) :
    IsFinitePLBallPair (ℝ × ℝ)
      (s \ ((f '' (q ×ˢ I)) \ (f '' (q ×ˢ {1})))) (f '' (q ×ˢ {1})) := by
  obtain ⟨U, V, hU, hV, hUV, hIV⟩ := hs.exists_boundary_arcs ha hb hab
  have hUq : U ⊆ q := subset_union_left.trans hUV.subset
  have hVq : V ⊆ q := subset_union_right.trans hUV.subset
  let A := f '' (U ×ˢ I)
  let B := f '' (V ×ˢ I)
  let L := f '' ({a, b} ×ˢ I)
  let T := f '' (U ×ˢ ({1} : Set ℝ))
  let Z := f '' (V ×ˢ ({1} : Set ℝ))
  let W := L ∪ T
  let C := s \ (A \ W)
  let J := ({f (a, 1), f (b, 1)} : Set E)
  have hsubU : U ×ˢ I ⊆ q ×ˢ I := prod_mono hUq Subset.rfl
  have hsubV : V ×ˢ I ⊆ q ×ˢ I := prod_mono hVq Subset.rfl
  have hsubL : ({a, b} : Set E) ×ˢ I ⊆ q ×ˢ I :=
    prod_mono (by rintro x (rfl | rfl) <;> assumption) Subset.rfl
  have htopI {X : Set E} (hXq : X ⊆ q) :
      X ×ˢ ({1} : Set ℝ) ⊆ q ×ˢ I := by
    intro x hx
    exact ⟨hXq hx.1, by rw [show x.2 = 1 from hx.2]; exact ⟨zero_le_one, le_rfl⟩⟩
  have hA := band_rectangle_data hU hab hUq f hf hi hzero
  have hB := band_rectangle_data hV hab hVq f hf hi hzero
  have hAs : A ⊆ s := by rintro x ⟨y, hy, rfl⟩; exact hinside (hsubU hy)
  have hBs : B ⊆ s := by rintro x ⟨y, hy, rfl⟩; exact hinside (hsubV hy)
  have hWproper : W \ {a, b} ⊆ s \ q := by
    intro x hx
    have hxA : x ∈ A := hA.1.1 (Or.inr hx.1)
    refine ⟨hAs hxA, ?_⟩
    intro hxq
    obtain ⟨y, hy, rfl⟩ := hxA
    have hy0 := (hproper y (hsubU hy)).mp hxq
    have hval : f y = y.1 := by
      rw [← Prod.eta y, hy0, hzero y.1 (hUq hy.1)]
    rcases hx.1 with hxL | hxT
    · obtain ⟨z, hz, hzf⟩ := hxL
      have he := hi (hsubL hz) (hsubU hy) hzf
      have hyend : y.1 ∈ ({a, b} : Set E) := he ▸ hz.1
      exact hx.2 (hval.symm ▸ hyend)
    · obtain ⟨z, hz, hzf⟩ := hxT
      have he := hi (htopI hUq hz) (hsubU hy) hzf
      have hy1 : y.2 = 1 := by simpa only [he, mem_singleton_iff] using hz.2
      exact zero_ne_one (hy0.symm.trans hy1)
  have hfirst := hs.boundary_attached_disk_complement hA.1 hAs hU hV hA.2.1 hab
    hIV.subset hUV hWproper
  have hC : IsFinitePLBallPair (ℝ × ℝ) C (W ∪ V) := hfirst.1
  have hAC : A ∪ C = s := hfirst.2.1
  have hACinter : A ∩ C = W := hfirst.2.2.1
  have hAB : A ∩ B = L := by
    rw [← hi.image_inter hsubU hsubV]
    apply congrArg (Set.image f)
    ext x
    change (x.1 ∈ U ∧ x.2 ∈ I) ∧ (x.1 ∈ V ∧ x.2 ∈ I) ↔
      x.1 ∈ ({a, b} : Set E) ∧ x.2 ∈ I
    have he := Set.ext_iff.mp hIV x.1
    change (x.1 ∈ U ∧ x.1 ∈ V) ↔ x.1 ∈ ({a, b} : Set E) at he
    tauto
  have hBC : B ⊆ C := by
    intro x hx
    refine ⟨hBs hx, ?_⟩
    rintro ⟨hxA, hxW⟩
    exact hxW (Or.inl (hAB.subset ⟨hxA, hx⟩))
  have hLT : L ∩ T = J := by
    rw [← hi.image_inter hsubL (htopI hUq)]
    have he : (({a, b} : Set E) ×ˢ I) ∩ (U ×ˢ ({1} : Set ℝ)) =
        ({(a, 1), (b, 1)} : Set (E × ℝ)) := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩
        rcases hx.1 with hxa | hxb
        · exact Or.inl (Prod.ext hxa hy.2)
        · exact Or.inr (Prod.ext hxb hy.2)
      · rintro (rfl | rfl)
        · exact ⟨⟨Or.inl rfl, zero_le_one, le_rfl⟩, hU.1 (Or.inl rfl), rfl⟩
        · exact ⟨⟨Or.inr rfl, zero_le_one, le_rfl⟩, hU.1 (Or.inr rfl), rfl⟩
    rw [he, image_pair]
  have hZT : Z ∩ T = J := by
    rw [← hi.image_inter (htopI hVq) (htopI hUq)]
    have he : (V ×ˢ ({1} : Set ℝ)) ∩ (U ×ˢ ({1} : Set ℝ)) =
        ({(a, 1), (b, 1)} : Set (E × ℝ)) := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩
        rcases hIV.subset ⟨hy.1, hx.1⟩ with hxa | hxb
        · exact Or.inl (Prod.ext hxa hx.2)
        · exact Or.inr (Prod.ext hxb hx.2)
      · rintro (rfl | rfl)
        · exact ⟨⟨hV.1 (Or.inl rfl), rfl⟩, hU.1 (Or.inl rfl), rfl⟩
        · exact ⟨⟨hV.1 (Or.inr rfl), rfl⟩, hU.1 (Or.inr rfl), rfl⟩
    rw [he, image_pair]
  have hLZ : L ∩ Z ⊆ J := by
    rintro x ⟨⟨y, hy, rfl⟩, z, hz, hzy⟩
    have he := hi (htopI hVq hz) (hsubL hy) hzy
    have hy1 : y.2 = 1 := by simpa only [he, mem_singleton_iff] using hz.2
    rcases hy.1 with hya | hyb
    · exact Or.inl (congrArg f (Prod.ext hya hy1))
    · exact Or.inr (congrArg f (Prod.ext hyb hy1))
  have hVtop {x : E} (hx : x ∈ T ∪ Z) : x ∉ q := by
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := hx
      intro hq
      have h0 := (hproper y (htopI hUq hy)).mp hq
      exact zero_ne_one (h0.symm.trans hy.2)
    · obtain ⟨y, hy, rfl⟩ := hx
      intro hq
      have h0 := (hproper y (htopI hVq hy)).mp hq
      exact zero_ne_one (h0.symm.trans hy.2)
  have hBball : IsFinitePLBallPair (ℝ × ℝ) B ((L ∪ V) ∪ Z) := by
    have he : V ∪ (L ∪ Z) = (L ∪ V) ∪ Z := by
      ext x
      simp only [mem_union]
      tauto
    exact he ▸ hB.1
  have hU1rim : L ∪ V ⊆ W ∪ V := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hU1T : (L ∪ V) ∩ T ⊆ J := by
    rintro x ⟨hx | hx, hxT⟩
    · exact hLT.subset ⟨hx, hxT⟩
    · exact False.elim (hVtop (Or.inl hxT) (hVq hx))
  have hrim : (L ∪ V) ∪ T = W ∪ V := by
    ext x
    simp only [W, mem_union]
    tauto
  have hab1 : f (a, 1) ≠ f (b, 1) := by
    intro he
    exact hab (congrArg Prod.fst (hi ⟨ha, zero_le_one, le_rfl⟩
      ⟨hb, zero_le_one, le_rfl⟩ he))
  have hZproper : Z \ J ⊆ C \ (W ∪ V) := by
    intro x hx
    have hxB : x ∈ B := hBball.1 (Or.inr hx.1)
    refine ⟨hBC hxB, ?_⟩
    rintro ((hxL | hxT) | hxV)
    · exact hx.2 (hLZ ⟨hxL, hx.1⟩)
    · exact hx.2 (hZT.subset ⟨hx.1, hxT⟩)
    · exact hVtop (Or.inr hx.1) (hVq hxV)
  have hsecond := hC.boundary_attached_disk_complement hBball hBC hB.2.2.2 hA.2.2.1
    hB.2.2.1 hab1 hU1T hrim hZproper
  let C' := C \ (B \ Z)
  have hC' : IsFinitePLBallPair (ℝ × ℝ) C' (Z ∪ T) := hsecond.1
  have hBC' : B ∪ C' = C := hsecond.2.1
  have hBinter : B ∩ C' = Z := hsecond.2.2.1
  have hTC' : T ⊆ C' := by
    intro x hx
    refine ⟨hACinter.symm.subset (Or.inr hx) |>.2, ?_⟩
    rintro ⟨hxB, hxZ⟩
    have hxL := hAB.subset ⟨hA.1.1 (Or.inr (Or.inr hx)), hxB⟩
    have hxJ := hLT.subset ⟨hxL, hx⟩
    exact hxZ (hZT.symm.subset hxJ).1
  have hUnion : (A ∪ B) ∪ C' = s := by rw [union_assoc, hBC', hAC]
  have hInter : (A ∪ B) ∩ C' = T ∪ Z := by
    apply Subset.antisymm
    · rintro x ⟨hx | hx, hxC'⟩
      · have hxW := hACinter.subset ⟨hx, hxC'.1⟩
        rcases hxW with hxL | hxT
        · exact Or.inr (hBinter.subset ⟨hAB.symm.subset hxL |>.2, hxC'⟩)
        · exact Or.inl hxT
      · exact Or.inr (hBinter.subset ⟨hx, hxC'⟩)
    · rintro x (hx | hx)
      · exact ⟨Or.inl (hA.1.1 (Or.inr (Or.inr hx))), hTC' hx⟩
      · exact ⟨Or.inr (hBball.1 (Or.inr hx)), hBinter.symm.subset hx |>.2⟩
  have hband : A ∪ B = f '' (q ×ˢ I) := by
    rw [← image_union, ← union_prod, hUV]
  have htop : T ∪ Z = f '' (q ×ˢ ({1} : Set ℝ)) := by
    rw [← image_union, ← union_prod, hUV]
  have hactual : C' = s \ ((A ∪ B) \ (T ∪ Z)) := by
    ext x
    have hu := Set.ext_iff.mp hUnion x
    have hi' := Set.ext_iff.mp hInter x
    change ((x ∈ A ∨ x ∈ B) ∨ x ∈ C') ↔ x ∈ s at hu
    change ((x ∈ A ∨ x ∈ B) ∧ x ∈ C') ↔ x ∈ T ∪ Z at hi'
    change x ∈ C' ↔ x ∈ s ∧ ¬ (x ∈ A ∪ B ∧ x ∉ T ∪ Z)
    simp only [mem_union] at hi' ⊢
    tauto
  have hpair : IsFinitePLBallPair (ℝ × ℝ) C' (T ∪ Z) := by
    simpa only [union_comm] using hC'
  rwa [hactual, hband, htop] at hpair

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLDiskPrismExtension
section
/-!
# Extending a disk prism while retaining its whole side band

Construct the complete boundary disk opposite the base, remove the
actual assigned band, then extend across the remaining top disk and
the ball. Every bottom and side value is retained. See Hudson1969,
pp.15--19,58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The prescribed whole side band of an actual base disk extends
to a finite PL parametrization of the actual three-ball. The top
disk is constructed internally as a literal complement. Both the
whole base and every side value remain fixed. See derivation351. -/
theorem IsFinitePLBallPair.exists_disk_prism_extension
    {N S B q : Set E} (hN : IsFinitePLBallPair V N S)
    (hB : IsFinitePLBallPair P2 B q) (hBS : B ⊆ S) (hout : (S \ B).Nonempty)
    (F : E × ℝ → E) (hF : FinitePiecewiseAffineOn F (q ×ˢ I))
    (hi : InjOn F (q ×ˢ I)) (hinside : MapsTo F (q ×ˢ I) S)
    (hzero : ∀ x ∈ q, F (x, 0) = x)
    (hcontact : ∀ x ∈ q ×ˢ I, F x ∈ B ↔ x.2 = 0) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.IsFinitePL ∧
      (∀ (x : E) (hx : x ∈ B),
        (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x) ∧
      (∀ (x : E × ℝ) (hx : x ∈ q ×ˢ I),
        (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F x) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ B ↔ (x : E × ℝ).2 = 0) ∧
      ∀ x : (B ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ S ↔
          (x : E × ℝ).1 ∈ q ∨ (x : E × ℝ).2 ∈ ({0, 1} : Set ℝ) := by
  classical
  let U := S \ (B \ q)
  let band := F '' (q ×ˢ I)
  let top := F '' (q ×ˢ ({1} : Set ℝ))
  let cap := U \ (band \ top)
  let A : Set (E × ℝ) := (B ×ˢ {(0 : ℝ)}) ∪ (q ×ˢ I)
  have hU : IsFinitePLBallPair P2 U q :=
    hN.boundary_disk_complement (by simp [Module.finrank_prod]) hB hBS hout
  have hbandU : MapsTo F (q ×ˢ I) U := by
    intro x hx
    refine ⟨hinside hx, ?_⟩
    rintro ⟨hxB, hxq⟩
    have ht : x.2 = 0 := (hcontact x hx).mp hxB
    have he : x = (x.1, (0 : ℝ)) := Prod.ext rfl ht
    apply hxq
    rw [he, hzero x.1 hx.1]
    exact hx.1
  have hproper : ∀ x ∈ q ×ˢ I, F x ∈ q ↔ x.2 = 0 := by
    intro x hx
    constructor
    · exact fun hq => (hcontact x hx).mp (hB.1 hq)
    · intro ht
      have he : x = (x.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [he, hzero x.1 hx.1]
      exact hx.1
  obtain ⟨n, P, hPi, _, hPq⟩ := hB.exists_polygon_boundary
  have ha : P 0 ∈ q := hPq ▸ P.vertex_mem_boundary 0
  have hb : P 1 ∈ q := hPq ▸ P.vertex_mem_boundary 1
  have hab : P 0 ≠ P 1 := by
    intro he
    have h := congrArg Fin.val (hPi he)
    norm_num at h
  have hcap : IsFinitePLBallPair P2 cap top :=
    hU.boundary_band_complement ha hb hab F hF hi hbandU hzero hproper
  have htopside : q ×ˢ ({1} : Set ℝ) ⊆ q ×ˢ I := by
    intro x hx
    exact ⟨hx.1, by rw [show x.2 = 1 from hx.2]; exact ⟨zero_le_one, le_rfl⟩⟩
  have htopband : top ⊆ band := image_mono htopside
  have htopU : top ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    exact hbandU (htopside hy)
  have hqband : q ⊆ band := by
    intro x hx
    exact ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hzero x hx⟩
  have hbandS : band ⊆ S := by rintro x ⟨y, hy, rfl⟩; exact hinside hy
  have hwhole : cap ∪ (B ∪ band) = S := by
    apply Subset.antisymm
    · rintro x (hx | hx | hx)
      · exact hx.1.1
      · exact hBS hx
      · exact hbandS hx
    · intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inr (Or.inl hxB)
      by_cases hxband : x ∈ band
      · exact Or.inr (Or.inr hxband)
      exact Or.inl ⟨⟨hx, fun h => hxB h.1⟩, fun h => hxband h.1⟩
  have hmeet : cap ∩ (B ∪ band) = top := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxB | hxband⟩
      · have hxq : x ∈ q := by
          by_contra hn
          exact hxC.1.2 ⟨hxB, hn⟩
        by_contra hn
        exact hxC.2 ⟨hqband hxq, hn⟩
      · by_contra hn
        exact hxC.2 ⟨hxband, hn⟩
    · intro x hx
      exact ⟨⟨htopU hx, fun h => h.2 hx⟩, Or.inr (htopband hx)⟩
  obtain ⟨e, he, hezero, heside, herim⟩ :=
    hB.exists_disk_side_band_map F hF hi hzero hcontact
  have hsource0 := hB.prod (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one))
  have hsourceRim : (q ×ˢ I) ∪ (B ×ˢ ({0, 1} : Set ℝ)) =
      (B ×ˢ ({1} : Set ℝ)) ∪ A := by
    ext x
    simp only [A, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hsource : IsFinitePLBallPair V (B ×ˢ I)
      ((B ×ˢ ({1} : Set ℝ)) ∪ A) := by rwa [hsourceRim] at hsource0
  have htarget : IsFinitePLBallPair V N (cap ∪ (B ∪ band)) := hwhole.symm ▸ hN
  have hsourceMeet : (B ×ˢ ({1} : Set ℝ)) ∩ A = q ×ˢ ({1} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨hx, hy | hy⟩
      · exact False.elim (zero_ne_one (hy.2.symm.trans hx.2))
      · exact ⟨hy.1, hx.2⟩
    · intro hx
      exact ⟨⟨hB.1 hx.1, hx.2⟩, Or.inr (htopside hx)⟩
  obtain ⟨H, hH, hkeep, houter, hactive⟩ := hsource.exists_extension_of_boundary_piece
    htarget (hB.prod_singleton (1 : ℝ)) hcap hsourceMeet hmeet e he herim
  have hbottom (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x :=
    (congrArg Subtype.val (hkeep ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩)).trans (hezero x hx)
  have hside (x : E × ℝ) (hx : x ∈ q ×ˢ I) :
      (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F x :=
    (congrArg Subtype.val (hkeep ⟨x, Or.inr hx⟩)).trans (heside x hx)
  have hbaseiff (x : (B ×ˢ I : Set (E × ℝ))) :
      (H x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    constructor
    · intro hxB
      have heq : H ⟨((H x : E), 0), ⟨hxB, le_rfl, zero_le_one⟩⟩ = H x :=
        Subtype.ext (hbottom (H x) hxB)
      exact (congrArg (fun z : (B ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).2)
        (H.injective heq)).symm
    · intro ht
      have heq : x = ⟨((x : E × ℝ).1, 0), ⟨x.property.1, le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext (Prod.ext rfl ht)
      have hv : (H x : E) = (x : E × ℝ).1 := by
        rw [heq]
        exact hbottom _ x.property.1
      exact hv.symm ▸ x.property.1
  refine ⟨H, hH, hbottom, hside, hbaseiff, ?_⟩
  intro x
  have hHrim : (x : E × ℝ) ∈ ((B ×ˢ ({1} : Set ℝ)) ∪ A) ↔ (H x : E) ∈ S := by
    rw [← hwhole]
    exact (houter x).or (hactive x)
  rw [← hHrim, ← hsourceRim]
  simp only [mem_union, mem_prod, x.property.1, x.property.2, and_true, true_and]

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryVertexExtension
section
/-!
# Extend the same incident-edge maps across the original vertex block

Both whole boundary disks and the actual pasted side band are already
constructed. The extension fixes the complete base and every incident
edge product. See Hudson1969 pp.15--19 and PrimeReduction015, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]
  {T : BoundaryTriangleFibers K L}

local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)

/-- The actual half-ball and once-chosen edge family construct a
whole compact vertex product. Every original edge value is retained;
the complete old-boundary preimage is exactly time zero. -/
theorem BoundaryEdgeFamily.exists_vertex_extension (P : BoundaryEdgeFamily T)
    (hLK : L ≤ K) (hLcard : ∀ u ∈ L.faces, u.card ≤ 3)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {p : E} (hp : p ∈ L.vertices) (B : BoundaryVertexHalfBall K L p) :
    let W := (L.barycentricDualBlock {p}).space
    ∃ H : (W ×ˢ I : Set (E × ℝ)) ≃ₜ (K.barycentricDualBlock {p}).space,
      H.IsFinitePL ∧
      (∀ (x : E) (hx : x ∈ W), (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x) ∧
      (∀ x : (W ×ˢ I : Set (E × ℝ)), (H x : E) ∈ L.space ↔ (x : E × ℝ).2 = 0) ∧
      (∀ s ∈ L.faces, s.card = 2 → ∀ hps : p ∈ s,
        ∀ (x : E × ℝ) (hx : x ∈ (L.barycentricDualBlock s).space ×ˢ I),
          (H ⟨x, ⟨space_subset_of_le (L.barycentricDualBlock_antitone
            (Finset.singleton_subset_iff.mpr hps)) hx.1, hx.2⟩⟩ : E) = P.map s x) := by
  classical
  let N := (K.barycentricDualBlock {p}).space
  let W := (L.barycentricDualBlock {p}).space
  let Q := ((K.barycentricDualBlock {p}).link p).space
  let q := Q ∩ W
  obtain ⟨hQ, hW⟩ := B.boundary_disks
  let a : V3 ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have hN : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) N (Q ∪ W) := B.ball.model_equiv a
  have hout : ((Q ∪ W) \ W).Nonempty := by
    obtain ⟨_, C, _, _, hne, G, _, hGb⟩ := hQ
    obtain ⟨y, hy⟩ := hne
    let z := G.symm ⟨y, interior_subset hy⟩
    refine ⟨z, Or.inl z.property, ?_⟩
    intro hzW
    have hzq : (z : E) ∈ q := ⟨z.property, hzW⟩
    have hfront := (hGb z).mp hzq
    have hval : (G z : ℝ × ℝ) = y := congrArg Subtype.val (G.apply_symm_apply _)
    rw [hval] at hfront
    exact hfront.2 hy
  obtain ⟨f, hf, hi, hins, hzero, hcontact, hkeep⟩ :=
    P.exists_vertex_band hLK hLcard hfull hp
  obtain ⟨H, hH, hH0, hHside, hHb, _⟩ :=
    hN.exists_disk_prism_extension hW subset_union_right hout f hf hi
      (fun x hx => Or.inl (hins hx)) hzero hcontact
  refine ⟨H, hH, hH0, ?_, ?_⟩
  · intro x
    have hNW := K.barycentricDualBlock_space_inter_subcomplex L hLK {p}
    have hmem : (H x : E) ∈ L.space ↔ (H x : E) ∈ W := by
      constructor
      · exact fun h => hNW.subset ⟨(H x).property, h⟩
      · exact fun h => (hNW.symm.subset h).2
    exact hmem.trans (hHb x)
  · intro s hs hc hps x hx
    have hxQ : x.1 ∈ Q := K.boundary_edge_dual_subset_vertex_link L hLK hp hc hps
      (space_subset_of_le (K.barycentricDualBlock_mono_of_subcomplex L hLK s) hx.1)
    have hxW : x.1 ∈ W := space_subset_of_le
      (L.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hps)) hx.1
    exact (hHside x ⟨⟨hxQ, hxW⟩, hx.2⟩).trans (hkeep s hs hc hps x hx)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryVertexFamily
section
/-!
# One actual vertex family retaining the same lower products

Every vertex extension uses the single original edge family. The
finite assembly will use its complete retained-edge equations.
See PrimeReduction015, sections5--6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : BoundaryTriangleFibers K L}

local notation "I" => Icc (0 : ℝ) 1

/-- The whole original vertex products, all constructed against one
edge family. The next theorem supplies their existence. -/
structure BoundaryVertexFamily (P : BoundaryEdgeFamily T) where
  chart : ∀ p : L.vertices,
    ((L.barycentricDualBlock {(p : E)}).space ×ˢ I : Set (E × ℝ)) ≃ₜ
      (K.barycentricDualBlock {(p : E)}).space
  piecewiseAffine : ∀ p, (chart p).IsFinitePL
  central : ∀ (p : L.vertices) (x : E) (hx : x ∈ (L.barycentricDualBlock {(p : E)}).space),
    (chart p ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x
  boundary : ∀ (p : L.vertices)
    (x : ((L.barycentricDualBlock {(p : E)}).space ×ˢ I : Set (E × ℝ))),
    (chart p x : E) ∈ L.space ↔ (x : E × ℝ).2 = 0
  keep_edge : ∀ (p : L.vertices) (s : Finset E), s ∈ L.faces → s.card = 2 →
    ∀ hps : (p : E) ∈ s,
    ∀ (x : E × ℝ) (hx : x ∈ (L.barycentricDualBlock s).space ×ˢ I),
      (chart p ⟨x, ⟨space_subset_of_le (L.barycentricDualBlock_antitone
        (Finset.singleton_subset_iff.mpr hps)) hx.1, hx.2⟩⟩ : E) = P.map s x

/-- Choose each whole vertex product once from the actual half-balls.
No independent edge choices or vertex-product supplier are introduced.
See PrimeReduction015, sections5--6. -/
theorem BoundaryEdgeFamily.exists_vertex_family [FiniteDimensional ℝ E]
    (P : BoundaryEdgeFamily T) (hLK : L ≤ K)
    (hLcard : ∀ u ∈ L.faces, u.card ≤ 3)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    (hB : ∀ p : L.vertices, Nonempty (BoundaryVertexHalfBall K L p)) :
    Nonempty (BoundaryVertexFamily P) := by
  classical
  have hex (p : L.vertices) := P.exists_vertex_extension hLK hLcard hfull
    p.property (Classical.choice (hB p))
  choose H hH hcentral hboundary hkeep using hex
  exact ⟨⟨H, hH, hcentral, hboundary, hkeep⟩⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryVertexOverlap
section
/-!
# Exact overlaps of the original vertex extensions

Distinct vertex blocks meet in the whole original edge dual. Its
once-chosen edge product controls both agreement and the full inverse
image of that overlap. See PrimeReduction015, section6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : BoundaryTriangleFibers K L}
  {P : BoundaryEdgeFamily T}

local notation "I" => Icc (0 : ℝ) 1

/-- All original vertex extensions agree on their complete common
base products, by retaining the identical whole edge product. -/
theorem BoundaryVertexFamily.agrees (F : BoundaryVertexFamily P)
    (p q : L.vertices) (x : E × ℝ)
    (hx : x ∈ (L.barycentricDualBlock {(p : E)}).space ×ˢ I)
    (hy : x ∈ (L.barycentricDualBlock {(q : E)}).space ×ˢ I) :
    (F.chart p ⟨x, hx⟩ : E) = F.chart q ⟨x, hy⟩ := by
  classical
  by_cases hpq : p = q
  · subst q
    rfl
  have hpq' : (p : E) ≠ (q : E) := fun h => hpq (Subtype.ext h)
  let s : Finset E := {(p : E), (q : E)}
  have hmeet : (L.barycentricDualBlock {(p : E)}).space ∩
      (L.barycentricDualBlock {(q : E)}).space = (L.barycentricDualBlock s).space := by
    rw [L.barycentricDualBlock_space_inter]
    simp only [Finset.singleton_union, s]
  have hxS : x.1 ∈ (L.barycentricDualBlock s).space := hmeet.subset ⟨hx.1, hy.1⟩
  have hs : s ∈ L.faces := by
    by_contra hn
    rw [L.barycentricDualBlock_space_eq_empty_of_not_face
      ⟨p, Finset.mem_insert_self _ _⟩ hn] at hxS
    exact hxS
  have hc : s.card = 2 := by simp only [s, Finset.card_pair hpq']
  have hps : (p : E) ∈ s := Finset.mem_insert_self _ _
  have hqs : (q : E) ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (F.keep_edge p s hs hc hps x ⟨hxS, hx.2⟩).trans
    (F.keep_edge q s hs hc hqs x ⟨hxS, hx.2⟩).symm

/-- The inverse image of another whole vertex dual is exactly the
common base product. Thus different vertex pieces cannot collide.
See PrimeReduction015, section6. -/
theorem BoundaryVertexFamily.overlap_iff (F : BoundaryVertexFamily P)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    (p q : L.vertices)
    (x : ((L.barycentricDualBlock {(p : E)}).space ×ˢ I : Set (E × ℝ))) :
    (x : E × ℝ) ∈ (L.barycentricDualBlock {(q : E)}).space ×ˢ I ↔
      (F.chart p x : E) ∈ (K.barycentricDualBlock {(q : E)}).space := by
  classical
  by_cases hpq : p = q
  · subst q
    exact iff_of_true x.property (F.chart p x).property
  have hpq' : (p : E) ≠ (q : E) := fun h => hpq (Subtype.ext h)
  let s : Finset E := {(p : E), (q : E)}
  have hc : s.card = 2 := by simp only [s, Finset.card_pair hpq']
  have hps : (p : E) ∈ s := Finset.mem_insert_self _ _
  have hqs : (q : E) ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hmeet : (K.barycentricDualBlock {(p : E)}).space ∩
      (K.barycentricDualBlock {(q : E)}).space = (K.barycentricDualBlock s).space := by
    rw [K.barycentricDualBlock_space_inter]
    simp only [Finset.singleton_union, s]
  constructor
  · intro hxq
    rw [F.agrees p q x x.property hxq]
    exact (F.chart q ⟨x, hxq⟩).property
  · intro hyq
    have hyS : (F.chart p x : E) ∈ (K.barycentricDualBlock s).space :=
      hmeet.subset ⟨(F.chart p x).property, hyq⟩
    have hsK : s ∈ K.faces := by
      by_contra hn
      rw [K.barycentricDualBlock_space_eq_empty_of_not_face ⟨p, hps⟩ hn] at hyS
      exact hyS
    have hsL : s ∈ L.faces := hfull s hsK (by
      intro r hr
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact p.property
      · exact q.property)
    obtain ⟨y, hy, hyeq⟩ := (P.image_eq s hsL hc).symm.subset hyS
    have hyp : y.1 ∈ (L.barycentricDualBlock {(p : E)}).space :=
      space_subset_of_le (L.barycentricDualBlock_antitone
        (Finset.singleton_subset_iff.mpr hps)) hy.1
    have he : F.chart p ⟨y, ⟨hyp, hy.2⟩⟩ = F.chart p x :=
      Subtype.ext ((F.keep_edge p s hsL hc hps y hy).trans hyeq)
    have hyx : y = (x : E × ℝ) := congrArg Subtype.val ((F.chart p).injective he)
    exact hyx ▸ ⟨space_subset_of_le (L.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hqs)) hy.1, hy.2⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLFamilyGluing
section
/-!
# Gluing a finite family of PL carrier homeomorphisms

Exact overlap incidence and agreement give an injective finite
PL map on the whole source union. Its image is the exact target
union. See Hudson 1969, pp. 15--19, Alexander 1924, pp. 6--8
and M76 derivation 162.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

/-- A finite family of compatible finite PL homeomorphisms
glues with every restriction retained. The overlap equivalence
excludes cross-piece collisions. See M76 derivation 162. -/
theorem exists_iUnion_finitePL {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    (S : ι → Set E) (T : ι → Set F) (e : ∀ i, S i ≃ₜ T i)
    (he : ∀ i, (e i).IsFinitePL)
    (hoverlap : ∀ i j (x : S i), (x : E) ∈ S j ↔ (e i x : F) ∈ T j)
    (hagree : ∀ i j (x : E) (hi : x ∈ S i) (hj : x ∈ S j),
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.IsFinitePL ∧
      ∀ i (x : S i), (H ⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩ : F) = e i x := by
  classical
  let f : E → F := fun x => if hx : x ∈ ⋃ i, S i then
    e (mem_iUnion.mp hx).choose ⟨x, (mem_iUnion.mp hx).choose_spec⟩ else 0
  have hfval (i : ι) (x : S i) : f x = (e i x : F) := by
    have hx : (x : E) ∈ ⋃ i, S i := mem_iUnion.mpr ⟨i, x.property⟩
    dsimp only [f]
    rw [dif_pos hx]
    exact hagree _ i x _ x.property
  have hfPL (i : ι) : FinitePiecewiseAffineOn f (S i) := by
    obtain ⟨g, hg, hge⟩ := he i
    exact hg.congr fun x hx => (hge ⟨x, hx⟩).symm.trans (hfval i ⟨x, hx⟩).symm
  have hinj : InjOn f (⋃ i, S i) := by
    intro x hx y hy hxy
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
    have hxy' : (e i ⟨x, hxi⟩ : F) = e j ⟨y, hyj⟩ := by
      rw [← hfval, ← hfval]
      exact hxy
    have hxj : x ∈ S j := (hoverlap i j ⟨x, hxi⟩).mpr (hxy'.symm ▸ (e j ⟨y, hyj⟩).property)
    have heq : e j ⟨x, hxj⟩ = e j ⟨y, hyj⟩ :=
      Subtype.ext ((hagree i j x hxi hxj).symm.trans hxy')
    exact congrArg Subtype.val ((e j).injective heq)
  have himage : f '' (⋃ i, S i) = ⋃ i, T i := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [hfval i ⟨x, hxi⟩]
      exact mem_iUnion.mpr ⟨i, (e i ⟨x, hxi⟩).property⟩
    · intro hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      let x := (e i).symm ⟨y, hyi⟩
      refine ⟨x, mem_iUnion.mpr ⟨i, x.property⟩, ?_⟩
      rw [hfval]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyi⟩)
  have hex := (FinitePiecewiseAffineOn.iUnion hfPL).exists_homeomorph_image hinj
  rw [himage] at hex
  obtain ⟨H, hH, hHval⟩ := hex
  exact ⟨H, hH, fun i x => (hHval _).trans (hfval i x)⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryVertexGluing
section
/-!
# The whole finite compact boundary product on the original model

Exact vertex overlaps glue the same compact products onto the actual
derived neighborhood. The entire base and every original product are
retained. Relative collar openness is separate. See PrimeReduction015.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : BoundaryTriangleFibers K L}
  {P : BoundaryEdgeFamily T}

local notation "I" => Icc (0 : ℝ) 1

/-- The actual finite vertex products glue onto the complete original
derived neighborhood. The base is fixed pointwise, and the full
old-boundary preimage is exactly time zero. See015, section6. -/
theorem BoundaryVertexFamily.exists_whole_product (F : BoundaryVertexFamily P)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces) :
    ∃ H : (L.space ×ˢ I : Set (E × ℝ)) ≃ₜ (K.barycentricNeighborhood L).space,
      H.IsFinitePL ∧
      (∀ (x : E) (hx : x ∈ L.space),
        (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x) ∧
      (∀ x : (L.space ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ L.space ↔ (x : E × ℝ).2 = 0) ∧
      ∀ (p : L.vertices)
        (x : ((L.barycentricDualBlock {(p : E)}).space ×ˢ I : Set (E × ℝ))),
        (H ⟨x, ⟨L.barycentricSubdivision_isSubdivision.space_eq.subset
          (space_subset_of_le (L.barycentricDualBlock_le {(p : E)}) x.property.1),
          x.property.2⟩⟩ : E) = F.chart p x := by
  classical
  let : Finite L.vertices := (L.finite_vertices_of_finite_faces (Set.toFinite L.faces)).to_subtype
  let W : L.vertices → Set E := fun p => (L.barycentricDualBlock {(p : E)}).space
  let N : L.vertices → Set E := fun p => (K.barycentricDualBlock {(p : E)}).space
  have hW : (⋃ p : L.vertices, W p) = L.space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact L.barycentricSubdivision_isSubdivision.space_eq.subset
        (space_subset_of_le (L.barycentricDualBlock_le {(p : E)}) hp)
    · intro x hx
      have hxN := L.space_subset_barycentricNeighborhood (L := L) le_rfl hx
      rw [L.barycentricNeighborhood_space_eq_iUnion_dualBlocks L] at hxN
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxN
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  have hN : (⋃ p : L.vertices, N p) = (K.barycentricNeighborhood L).space := by
    rw [K.barycentricNeighborhood_space_eq_iUnion_dualBlocks L]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p, p.property, hp⟩
    · intro hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  have hWI : (⋃ p : L.vertices, W p ×ˢ I) = L.space ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact ⟨hW.subset (mem_iUnion.mpr ⟨p, hp.1⟩), hp.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hW.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨p, hp, hx.2⟩
  obtain ⟨H, hH, hkeep⟩ := Homeomorph.exists_iUnion_finitePL
    (fun p : L.vertices => W p ×ˢ I) N F.chart F.piecewiseAffine
    (F.overlap_iff hfull) F.agrees
  let G := (Homeomorph.setCongr hWI.symm).trans (H.trans (Homeomorph.setCongr hN))
  have hG : G.IsFinitePL := by
    obtain ⟨g, hg, hval⟩ := hH
    refine ⟨g, ?_, ?_⟩
    · rwa [hWI] at hg
    · intro x
      exact hval ((Homeomorph.setCongr hWI.symm) x)
  have hGkeep (p : L.vertices) (x : (W p ×ˢ I : Set (E × ℝ))) :
      (G ⟨x, hWI.subset (mem_iUnion.mpr ⟨p, x.property⟩)⟩ : E) = F.chart p x :=
    hkeep p x
  refine ⟨G, hG, ?_, ?_, hGkeep⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hW.symm.subset hx)
    exact (hGkeep p ⟨(x, 0), ⟨hp, le_rfl, zero_le_one⟩⟩).trans (F.central p x hp)
  · intro x
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hW.symm.subset x.property.1)
    have heq : (G x : E) = F.chart p ⟨x, ⟨hp, x.property.2⟩⟩ :=
      hGkeep p ⟨x, ⟨hp, x.property.2⟩⟩
    rw [heq]
    exact F.boundary p ⟨x, ⟨hp, x.property.2⟩⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Products.ProtectedBoundaryProduct
section
/-!
# The whole compact boundary product from the protected original input

The original PL domain and protected ball construct the finite model,
all lower products, each vertex extension and their complete gluing.
All original marked carriers and both coordinate directions remain.
This is a compact product, not yet an open collar. See015, section6.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1

open Classical in
/-- Construct the complete compact boundary product on the same
protected finite model. No edge, vertex, overlap or product supplier
occurs among the original hypotheses. See PrimeReduction015. -/
theorem exists_protected_boundary_product
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      ∃ C : ((A 0).space ×ˢ I : Set ((s → ℝ × V3) × ℝ)) ≃ₜ
          (K.barycentricNeighborhood (A 0)).space,
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      C.IsFinitePL ∧
      (∀ (x : s → ℝ × V3) (hx : x ∈ (A 0).space),
        (C ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : s → ℝ × V3) = x) ∧
      ∀ x : ((A 0).space ×ˢ I : Set ((s → ℝ × V3) × ℝ)),
        (C x : s → ℝ × V3) ∈ (A 0).space ↔ (x : (s → ℝ × V3) × ℝ).2 = 0 := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, _, _, _, hHB, hBpure, hBedge, _, hedge, _, hvertex⟩ :=
    exists_protected_boundary_vertex_model hR he hDR b
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := hL.fintype
  have hcard (u : Finset (s → ℝ × V3)) (hu : u ∈ (A 0).faces) : u.card ≤ 3 := by
    obtain ⟨v, _, huv, hvc⟩ := hBpure u hu
    have hle := Finset.card_le_card huv
    rwa [hvc] at hle
  obtain ⟨P⟩ := T.exists_edge_family (hA 0).1 hcard (hA 0).2.2 hBedge hedge
  obtain ⟨V⟩ := P.exists_vertex_family (hA 0).1 hcard (hA 0).2.2
    (fun p => hvertex p p.property)
  obtain ⟨C, hC, hC0, hCb, _⟩ := V.exists_whole_product (hA 0).2.2
  exact ⟨s, F, K, A, H, g, HB, hK, hL, C, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hHB, hC, hC0, hCb⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Arcs.Mathlib.CompactClosedStrip
section
/-!
# A uniform closed strip around an entire compact zero section

Continuity is required only on the actual closed product. The tube
lemma supplies one positive width for every base point, including
the whole boundary of the base. See rigidity035, section2.
-/

set_option autoImplicit false

open Set Metric

local notation "I" => Icc (-1 : ℝ) 1

variable {A X : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]

/-- The whole compact zero section has a positive closed strip in
any prescribed open neighborhood. See rigidity035, section2. -/
theorem Continuous.exists_closed_strip_subset {f : A × I → X} (hf : Continuous f)
    {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, by norm_num⟩) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (a : A) (t : I), |(t : ℝ)| ≤ δ → f (a, t) ∈ W := by
  let i0 : I := ⟨0, by norm_num⟩
  have hbase : (univ : Set A) ×ˢ {i0} ⊆ f ⁻¹' W := by
    rintro ⟨a, t⟩ ⟨_, ht⟩
    have ht' : t = i0 := ht
    subst t
    exact hzero a
  obtain ⟨u, v, _, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hW.preimage hf) hbase
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hv i0 (h0v (mem_singleton i0))
  let δ := min (r / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro a t ht
  have htv : t ∈ v := hrv (by
    change dist (t : ℝ) (0 : ℝ) < r
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt hδr)
  exact huv ⟨hu (mem_univ a), htv⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Topology.Mathlib.InducedOpenImage
section
/-!
# Open images inside an actual open part of an induced range

An open source subset has open ambient image when it is contained
in an ambient-open part of the range. This is the subspace-topology
step in rigidity035, section3.
-/

set_option autoImplicit false

open Set

namespace Topology.IsInducing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y}

/-- An actual open neighborhood inside the range promotes relative
openness of the complete image to ambient openness. See rigidity035. -/
theorem isOpen_image_of_subset_open (hf : IsInducing f)
    {S : Set X} (hS : IsOpen S) {W : Set Y} (hW : IsOpen W)
    (hSW : f '' S ⊆ W) (hWf : W ⊆ range f) : IsOpen (f '' S) := by
  obtain ⟨V, hV, hVS⟩ := hf.image_eq_isOpen_inter_range hS
  have heq : f '' S = V ∩ W := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨(hVS.subset hy).1, hSW hy⟩
    · intro y hy
      exact hVS.symm.subset ⟨hy.1, hWf hy.2⟩
  rw [heq]
  exact hV.inter hW

end Topology.IsInducing
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Collars.PositiveCollarStrips
section
/-!
# Uniform whole positive collar strips

The compact zero section gives a closed one-sided strip inside an
actual open part of the range. Every smaller half-open strip is open
in the target, including time zero. See PrimeReduction017, section2.
-/

set_option autoImplicit false

open Set

local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1

variable {A X : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]

/-- The entire compact zero section has a uniform closed positive
strip in its prescribed open neighborhood. See017, section2. -/
theorem Continuous.exists_closed_positive_strip_subset {f : A × I → X}
    (hf : Continuous f) {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, le_rfl, zero_le_one⟩) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (a : A) (t : I), (t : ℝ) ≤ δ → f (a, t) ∈ W := by
  let u : A × J → A × I := fun z =>
    (z.1, ⟨|(z.2 : ℝ)|, abs_nonneg _, abs_le.mpr z.2.property⟩)
  have hu : Continuous u := by
    apply Continuous.prodMk continuous_fst
    exact (continuous_abs.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hbase (a : A) : (f ∘ u) (a, ⟨0, by norm_num⟩) ∈ W := by
    simp only [Function.comp_apply,u,abs_zero]
    exact hzero a
  obtain ⟨δ, hδ, hδsmall, hstrip⟩ :=
    (hf.comp hu).exists_closed_strip_subset hW hbase
  refine ⟨δ, hδ, hδsmall, ?_⟩
  intro a t ht
  have htJ : (t : ℝ) ∈ J := ⟨by linarith [t.property.1], t.property.2⟩
  have htδ : |(t : ℝ)| ≤ δ := by rwa [abs_of_nonneg t.property.1]
  have h := hstrip a ⟨t, htJ⟩ htδ
  simpa [u, abs_of_nonneg t.property.1] using h

/-- A compact positive product whose range contains an actual open
neighborhood of its base has whole relatively open small strips.
The closed strip stays in that same neighborhood. See017, section2. -/
theorem Topology.IsEmbedding.exists_positive_collar_strips {f : A × I → X}
    (hf : Topology.IsEmbedding f) {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, le_rfl, zero_le_one⟩) ∈ W)
    (hWrange : W ⊆ range f) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ (a : A) (t : I), (t : ℝ) ≤ δ → f (a, t) ∈ W) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen (f '' {z : A × I | (z.2 : ℝ) < ε}) := by
  obtain ⟨δ, hδ, hδsmall, hstrip⟩ :=
    hf.continuous.exists_closed_positive_strip_subset hW hzero
  refine ⟨δ, hδ, hδsmall, hstrip, ?_⟩
  intro ε _ hεδ
  have hopen : IsOpen {z : A × I | (z.2 : ℝ) < ε} :=
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)
  apply hf.isInducing.isOpen_image_of_subset_open hopen hW _ hWrange
  rintro _ ⟨z, hz, rfl⟩
  exact hstrip z.1 z.2 (le_trans (le_of_lt hz) hεδ)
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Barycentric.DerivedBoundaryCollar
section
/-!
# Relative openness of the actual derived boundary product

The derived neighborhood supplies an open part of the range in the
original complex. Compactness then gives whole positive open strips
inside any prescribed base neighborhood. See PrimeReduction017.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Finite L.faces]

local notation "I" => Icc (0 : ℝ) 1

/-- The same actual compact boundary product has uniformly small
whole strips open in the original complex, including its complete
zero section. No ambient interior is used. See017, sections1--2. -/
theorem exists_small_relative_boundary_product (hLK : L ≤ K)
    (C : (L.space ×ˢ I : Set (E × ℝ)) ≃ₜ (K.barycentricNeighborhood L).space)
    (hzero : ∀ (x : E) (hx : x ∈ L.space),
      (C ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    {U : Set K.space} (hU : IsOpen U)
    (hLU : (Subtype.val : K.space → E) ⁻¹' L.space ⊆ U) :
    ∃ f : L.space × I → K.space,
      (∀ z, (f z : E) = C ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property⟩⟩) ∧
      Topology.IsEmbedding f ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ (x : L.space) (t : I), (t : ℝ) ≤ δ → f (x, t) ∈ U) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen (f '' {z : L.space × I | (z.2 : ℝ) < ε}) := by
  have hNK : (K.barycentricNeighborhood L).space ⊆ K.space :=
    (space_subset_of_le (K.barycentricNeighborhood_le L)).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  let e := (Homeomorph.Set.prod L.space I).symm
  let f : L.space × I → K.space := Set.inclusion hNK ∘ C ∘ e
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.inclusion hNK).comp (C.isEmbedding.comp e.isEmbedding)
  obtain ⟨O, hO, hLO, hON⟩ := K.exists_open_barycentricNeighborhood hLK
  let W : Set K.space := (Subtype.val : K.space → E) ⁻¹' O ∩ U
  have hW : IsOpen W := (hO.preimage continuous_subtype_val).inter hU
  have hbase (x : L.space) : f (x, ⟨0, le_rfl, zero_le_one⟩) ∈ W := by
    have heq : (f (x, ⟨0, le_rfl, zero_le_one⟩) : E) = x := hzero x x.property
    have hL : (f (x, ⟨0, le_rfl, zero_le_one⟩) : E) ∈ L.space := heq.symm ▸ x.property
    exact ⟨hLO hL, hLU hL⟩
  have hWrange : W ⊆ range f := by
    intro y hy
    have hyN := hON ⟨hy.1, y.property⟩
    obtain ⟨x, hx⟩ := C.surjective ⟨y, hyN⟩
    refine ⟨e.symm x, ?_⟩
    change Set.inclusion hNK (C (e (e.symm x))) = y
    rw [e.apply_symm_apply, hx]
  let : CompactSpace L.space :=
    isCompact_iff_compactSpace.mp (L.isCompact_space_of_finite (Set.toFinite L.faces))
  obtain ⟨δ, hδ, hδsmall, hstrip, hopen⟩ :=
    hf.exists_positive_collar_strips hW hbase hWrange
  exact ⟨f, fun _ => rfl, hf, δ, hδ, hδsmall,
    fun x t ht => (hstrip x t ht).2, hopen⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Collars.ProtectedBoundaryCollar
section
/-!
# A small full boundary collar in the original protected domain

The constructed compact product and its relative-open strips return
through the same original inverse. All boundary parameters and the
original atlas are retained. See PrimeReduction017, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1

open Classical in
/-- The original protected input constructs a full boundary collar
whose closed thin part lies in any prescribed open neighborhood.
Every smaller whole half-open strip is open in the original R.
No model, product or collar supplier is assumed. See017. -/
theorem exists_protected_small_boundary_collar
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D U : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X),
      L.faces.Finite ∧ PolyhedralPLInCharts e c (L.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (L.space ×ˢ I) R ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)),
        c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ MapsTo c (L.space ×ˢ Icc 0 δ) U ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε))) := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hL, C, _, _, hA, _, hBs, _, _, hHF,
    _, hg, hgPL, hHB, hC, hC0, hCb⟩ := exists_protected_boundary_product hR he hDR b
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := hL.fintype
  let E := s → ℝ × V3
  let L := A 0
  have hNK : (K.barycentricNeighborhood L).space ⊆ K.space :=
    (SimplicialComplex.space_subset_of_le (K.barycentricNeighborhood_le L)).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hfront (z : K.space) : (H.symm z : X) ∈ frontier R ↔ (z : E) ∈ L.space := by
    constructor
    · intro hz
      apply hBs.symm.subset
      have hval := hHF (H.symm z)
      rw [H.apply_symm_apply] at hval
      exact ⟨H.symm z, hz, hval.symm⟩
    · intro hz
      rw [← hg z, ← hHB ⟨z, hz⟩]
      exact (HB ⟨z, hz⟩).property
  let UK : Set K.space := (fun z : K.space => (H.symm z : X)) ⁻¹' U
  have hUK : IsOpen UK := hU.preimage (continuous_subtype_val.comp H.symm.continuous)
  have hLUK : (Subtype.val : K.space → E) ⁻¹' L.space ⊆ UK :=
    fun z hz => hBU ((hfront z).mpr hz)
  obtain ⟨f, hfval, hf, δ, hδ, hδsmall, hthin, hopen⟩ :=
    SimplicialComplex.exists_small_relative_boundary_product (hA 0).1 C hC0 hUK hLUK
  obtain ⟨cE, hcE, hcval⟩ := hC
  let c : E × ℝ → X := fun z => (g (cE z) : X)
  have hcF (z : L.space × I) : c ((z.1 : E), (z.2 : ℝ)) = (H.symm (f z) : X) := by
    change (g (cE ((z.1 : E), (z.2 : ℝ))) : X) = _
    rw [← hcval ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property⟩⟩, ← hfval z]
    exact hg (f z)
  have hcPL : PolyhedralPLInCharts e c (L.space ×ˢ I) := by
    obtain ⟨J, hJ, hJs, hJa⟩ := hcE
    have hcJ : FinitePiecewiseAffineOn cE J.space := ⟨J, hJ, rfl, hJa⟩
    have hmap : MapsTo cE J.space K.space := by
      intro z hz
      rw [← hcval ⟨z, hJs.subset hz⟩]
      exact hNK (C ⟨z, hJs.subset hz⟩).property
    have h := hgPL.comp_finitePiecewiseAffineOn J hJ hcJ hmap
    exact hJs ▸ h
  have hemb : Topology.IsEmbedding (fun z : L.space × I => c ((z.1 : E), (z.2 : ℝ))) := by
    have h := Topology.IsEmbedding.subtypeVal.comp (H.symm.isEmbedding.comp hf)
    convert h using 1
    funext z
    exact hcF z
  have hemb' : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z) :=
    hemb.comp (Homeomorph.Set.prod L.space I).isEmbedding
  refine ⟨s, L, HB, c, hL, hcPL, hemb', (fun z _ => (g (cE z)).property), ?_, ?_,
    δ, hδ, hδsmall, ?_, ?_⟩
  · intro x
    change (g (cE ((x : E), 0)) : X) = _
    rw [← hcval ⟨((x : E), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩, hC0 x x.property]
    exact (hHB x).symm
  · intro z
    have h := hcF ((Homeomorph.Set.prod L.space I) z)
    change c z = _ at h
    rw [h, hfront, hfval]
    exact hCb z
  · intro z hz
    have ht : z.2 ∈ I := ⟨hz.2.1, by linarith [hz.2.2]⟩
    rw [hcF (⟨z.1, hz.1⟩, ⟨z.2, ht⟩)]
    exact hthin ⟨z.1, hz.1⟩ ⟨z.2, ht⟩ hz.2.2
  · intro ε hε hεδ
    have heq : H ⁻¹' (f '' {z : L.space × I | (z.2 : ℝ) < ε}) =
        (Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε)) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        refine ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property.1, hz⟩, ?_⟩
        rw [hcF z, hzy, H.symm_apply_apply]
      · rintro ⟨z, hz, hzy⟩
        have ht : z.2 ∈ I := ⟨hz.2.1, by linarith [hz.2.2]⟩
        let w : L.space × I := (⟨z.1, hz.1⟩, ⟨z.2, ht⟩)
        have hval : (H.symm (f w) : X) = y := (hcF w).symm.trans hzy
        have hsub : H.symm (f w) = y := Subtype.ext hval
        refine ⟨w, hz.2.2, ?_⟩
        exact H.symm.injective (hsub.trans (H.symm_apply_apply y).symm)
    rw [← heq]
    exact (hopen ε hε hεδ).preimage H.continuous

end PoincareMT.M76
end
