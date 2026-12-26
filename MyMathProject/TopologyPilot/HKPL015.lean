-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Finset.Max
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.MetricSpace.HausdorffDimension
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.OriginalChartConnectedLinks
section
/-!
# Connected links in the same original three-dimensional chart model

The full original boundary mark selects an actual interior chart point
or a complete halfspace patch. Their actual finite face-link retractions
give connected vertex and edge links without a connectivity supplier.
See Cairns pp. 799--800, Hudson pp. 15--17 and Dehn derivation 013.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- A small face with an original interior vertex has a connected
complete link, obtained from its actual chart-star image.
See Dehn derivation 013. -/
theorem isConnected_faceLink_of_original_interior_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card < 3)
    {p : E} (hps : p ∈ s) (hpfront : (g p : X) ∉ frontier R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    IsConnected (K.faceLink s).space := by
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
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := hface.embeddedImage_finite hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hcardJ : (s.image a).card = s.card :=
    Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS))
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hps⟩
  have hdim : Module.finrank ℝ (affineSpan ℝ (s.image a : Set V3)).direction =
      s.card - 1 := J.finrank_faceDirection_of_card hsJ (by omega)
  have hcodim : Module.finrank ℝ (affineSpan ℝ (s.image a : Set V3)).direction + 1 <
      Module.finrank ℝ V3 := by
    have hdimV : Module.finrank ℝ V3 = 3 := by simp
    rw [hdim, hdimV]
    omega
  have hintJ : a p ∈ interior J.space := by
    rw [hface.embeddedImage_space hinj]
    exact hint
  have hlink := J.isConnected_faceLink_of_hull_meets_interior hJ hsJ hcodim
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  have hsourceLink := hface.isConnected_faceLink_of_embeddedImage hinj hS hsS hlink
  have hSl : S.faceLink s = K.faceLink s := by
    change (K.closedStar p).faceLink s = K.faceLink s
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at hsourceLink

/-- An original boundary face has a connected complete link in its
actual halfspace chart. The image retains every zero-height direction.
See Dehn derivation 013. -/
theorem isConnected_faceLink_of_original_boundary_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces)
    (hsfront : ∀ q ∈ s, (g q : X) ∈ frontier R)
    {p : E} (hps : p ∈ s) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    IsConnected (K.faceLink s).space := by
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
  obtain ⟨hinj, O, hO, hpO, hOB, hOR⟩ :=
    K.exists_original_open_neighborhood_of_closedStar hK H g hg hp B hsource
  let J := hface.embeddedImage hinj
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := hface.embeddedImage_finite hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hfront := B.isImage_frontier_of_affine_nonneg ell hell hhalf
  have hzero : ∀ z ∈ affineSpan ℝ (s.image a : Set V3), ell z = 0 := by
    have hvert : EqOn ell.toAffineMap (AffineMap.const ℝ V3 0) (s.image a : Set V3) := by
      rintro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact (hfront.apply_mem_iff (hsource (S.subset_space hsS hq))).mpr (hsfront q hq)
    exact fun z hz => AffineMap.eqOn_affineSpan hvert hz
  have hlink : IsConnected (J.faceLink (s.image a)).space := by
    apply J.isConnected_faceLink_of_halfspace_patch hJ hsJ ell hell
      (V := B '' O)
    · rw [hface.embeddedImage_space hinj]
      rintro _ ⟨z, hz, rfl⟩
      exact (hhalf (g z) (hsource hz)).mp (g z).property
    · exact hzero
    · exact B.isOpen_image_of_subset_source hO hOB
    · rw [hface.embeddedImage_space hinj]
      rintro z ⟨⟨x, hxO, rfl⟩, hxell⟩
      obtain ⟨y, hy, hyx⟩ := hOR ⟨hxO, (hhalf x (hOB hxO)).mpr hxell⟩
      exact ⟨y, hy, congrArg B hyx⟩
    · exact ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩),
        mem_image_of_mem B hpO⟩
  have hsourceLink := hface.isConnected_faceLink_of_embeddedImage hinj hS hsS hlink
  have hSl : S.faceLink s = K.faceLink s := by
    change (K.closedStar p).faceLink s = K.faceLink s
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at hsourceLink

/-- Whole original chart stars and the full original frontier mark
produce connected vertex and edge links on the same finite model.
No separate link-connectivity hypothesis is consumed.
See Dehn derivation 013. -/
theorem original_chart_stars_connected_links
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ s ∈ K.faces, s.card < 3 → IsConnected (K.faceLink s).space := by
  intro s hs hscard
  by_cases hsA : s ∈ A.faces
  · obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, hface, hregion⟩ := hstars p hp
    exact isConnected_faceLink_of_original_boundary_chart K hK H g hg hs
      (fun q hq => (hboundary q (K.subset_space hs hq)).mpr (A.subset_space hsA hq))
      hps B hsource hface hregion
  · obtain ⟨p, hps, hpA⟩ :=
      SimplicialComplex.exists_vertex_off_full_subcomplex hAK hfull hs hsA
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, hface, hregion⟩ := hstars p hp
    exact isConnected_faceLink_of_original_interior_chart K hK H g hg hs hscard hps
      (fun h => hpA ((hboundary p (K.subset_space hs hps)).mp h)) B hsource hface hregion

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.General.LocalHalfspaceDensity
section
/-!
# Interior density in an actual local affine halfspace

A nonconstant affine halfspace is the closure of its strict halfspace.
Intersecting with the actual open chart neighborhood retains this
density inside any carrier containing that local halfspace. This is
the boundary-face step of PrimeReduction derivation004, section4.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A point of the actual nonnegative local halfspace is approached
by interior points of the same carrier, including at its zero slice.
See PrimeReduction004, section4. -/
theorem mem_closure_interior_of_affine_halfspace_patch
    {C V : Set E} (hV : IsOpen V) (ell : E →ᴬ[ℝ] ℝ)
    (v : E) (hv : ell.contLinear v = 1)
    (hpatch : V ∩ {z | 0 ≤ ell z} ⊆ C) {x : E}
    (hxV : x ∈ V) (hxell : 0 ≤ ell x) : x ∈ closure (interior C) := by
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hopen : IsOpenMap (ell : E → ℝ) :=
    ell.toAffineMap.isOpenMap ell.continuous
      (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hlin))
  have hclosure : closure {z : E | 0 < ell z} = {z : E | 0 ≤ ell z} := by
    change closure ((ell : E → ℝ) ⁻¹' Ioi 0) = (ell : E → ℝ) ⁻¹' Ici 0
    rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have hstrict : V ∩ {z : E | 0 < ell z} ⊆ interior C :=
    interior_maximal (fun z hz => hpatch ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
      (hV.inter (isOpen_lt continuous_const ell.continuous))
  exact closure_mono hstrict (hV.inter_closure ⟨hxV, hclosure.symm ▸ hxell⟩)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.OriginalChartStarPurity
section
/-!
# Tetrahedral purity from the original region-chart stars

An intrinsic-interior point of each charted face lies in the closure
of the actual star-image interior, also in boundary halfspace charts.
The checked full-face theorem and injective face correspondence give
an original tetrahedral coface. See PrimeReduction004, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- Actual whole original interior/halfspace chart stars imply
tetrahedral purity, including faces on the old boundary. No abstract
manifold link or purity premise is used. See PrimeReduction004. -/
theorem exists_tetrahedral_coface_of_original_chart_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 := by
  classical
  intro s hs
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : p ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨B, hsource, hface, hregion⟩ := hstars p hp
  obtain ⟨hinj, V, hV, hpV, hcase⟩ :=
    exists_original_closedStar_image_neighborhood K hK H g hg hp B hsource hregion
  let a : E → V3 := fun z => B (g z)
  let S := K.closedStar p
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := hface.embeddedImage hinj
  have hJ : J.faces.Finite := hface.embeddedImage_finite hinj hS
  have hJs : J.space = a '' S.space := hface.embeddedImage_space hinj
  have hsJ : s.image a ∈ J.faces :=
    (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
  obtain ⟨z, hzs, hzV⟩ :=
    (convex_convexHull ℝ (s.image a : Set V3)).intrinsicInterior_inter_open_nonempty
      hV ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hpV⟩
  have hzJ : z ∈ J.space := J.convexHull_subset_space hsJ (intrinsicInterior_subset hzs)
  have hzcl : z ∈ closure (interior J.space) := by
    rw [hJs]
    rcases hcase with hinside | ⟨ell, v, hv, hpatch, hhalf, _⟩
    · exact subset_closure (interior_maximal hinside hV hzV)
    · exact mem_closure_interior_of_affine_halfspace_patch hV ell v hv hpatch hzV
        (hhalf (hJs.subset hzJ))
  obtain ⟨t, ht, htcard, hzt⟩ := J.exists_full_face_of_mem_closure_interior hJ hzcl
  have hst := J.subset_of_mem_intrinsicInterior_face hsJ ht hzs hzt
  rw [hface.embeddedImage_faces hinj] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu.1, ?_, ?_⟩
  · intro v hvs
    obtain ⟨w, hwu, hwv⟩ := Finset.mem_image.mp
      (hst (Finset.mem_image.mpr ⟨v, hvs, rfl⟩))
    have hwveq := hinj (S.subset_space hu hwu) (S.subset_space hsS hvs) hwv
    exact hwveq ▸ hwu
  · have hcard := (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hu))).symm.trans htcard
    simpa using hcard

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalVertexLinkIncidence
section
/-!
# Actual triangle geometry of the original full vertex links

The same original chart stars supply every purity, incidence and
connectedness fact. A boundary vertex's one-coface edge comes from an
actual triangle of the entire boundary mark. See Dehn derivation 016.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

open Classical in
/-- All triangle geometry is constructed on the full link of the
original vertex. No purity, adjacency or boundary-edge witness is
supplied to this original-chart consumer. See derivation 016. -/
theorem original_chart_stars_vertex_link_incidence
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)))
    {p : E} (hp : p ∈ K.vertices) :
    let Q := K.faceLink {p}
    (∀ s ∈ Q.faces, ∃ t ∈ Q.faces, s ⊆ t ∧ t.card = 3) ∧
      IsConnected Q.space ∧
      (∀ q ∈ Q.vertices, IsConnected (Q.faceLink {q}).space) ∧
      (∀ e ∈ Q.faces, e.card = 2 →
        {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard =
          if insert p e ∈ A.faces then 1 else 2) ∧
      (p ∈ A.vertices → ∃ e ∈ Q.faces, e.card = 2 ∧
        {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 1) ∧
      (p ∉ A.vertices → ∀ e ∈ Q.faces, e.card = 2 →
        {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) := by
  classical
  let Q := K.faceLink {p}
  have hpure := exists_tetrahedral_coface_of_original_chart_stars K hK H g hg hstars
  have hfac := original_chart_stars_facet_incidence
    K hK A hAK hfull H g hg hboundary hpure hstars
  have hlinks := original_chart_stars_connected_links
    K hK A hAK hfull H g hg hboundary hstars
  have hcount (e : Finset E) (he : e ∈ Q.faces) (hec : e.card = 2) :
      {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard =
        if insert p e ∈ A.faces then 1 else 2 := by
    rw [K.vertexLink_triangle_cofaces_ncard he hec]
    have hjoin : insert p e ∈ K.faces := by
      simpa only [Finset.singleton_union] using he.2.2
    have hcard : (insert p e).card = 3 := by
      rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp he.2.1), hec]
    by_cases hb : insert p e ∈ A.faces
    · rw [if_pos hb]
      exact (hfac _ hjoin hcard).1 hb
    · rw [if_neg hb]
      exact (hfac _ hjoin hcard).2 hb
  refine ⟨K.faceLink_singleton_triangular_pure hpure p,
    hlinks {p} hp (by simp), ?_, hcount, ?_, ?_⟩
  · intro q hq
    rw [K.faceLink_faceLink _ _ hq.2.1]
    apply hlinks _ hq.2.2
    have hpq : p ≠ q := by
      simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using hq.2.1
    rw [Finset.singleton_union, Finset.card_pair hpq]
    omega
  · intro hpA
    have hsurface := original_boundary_surface_incidence
      K A hK hAK hFR H g hg hboundary hstars
    obtain ⟨e, he, hec, heA⟩ := K.exists_vertexLink_edge_in_subcomplex A hAK hsurface.1 hpA
    refine ⟨e, he, hec, ?_⟩
    rw [hcount e he hec, if_pos heA]
  · intro hpA e he hec
    rw [hcount e he hec, if_neg
      (SimplicialComplex.insert_notMem_faces_of_vertex_off_subcomplex A hpA e)]

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ContractibleRetraction
section
/-!
# Contractibility from an actual continuous retraction

Compose the actual nullhomotopy with the section and retraction.
Only the retraction identity is used; see Dehn derivation 015.
-/

set_option autoImplicit false

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An actual continuous retract of a contractible space is contractible.
No local path connectedness or second inverse identity is required. -/
theorem contractibleSpace_of_retract [ContractibleSpace X]
    (r : C(X, Y)) (s : C(Y, X)) (h : Function.LeftInverse r s) :
    ContractibleSpace Y := by
  apply (contractible_iff_id_nullhomotopic Y).mpr
  have hn := ((id_nullhomotopic X).comp_left s).comp_right r
  have heq : r.comp ((ContinuousMap.id X).comp s) = ContinuousMap.id Y := by
    ext y
    exact h y
  exact heq ▸ hn

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.HalfspacePunctureContractible
section
/-!
# A full halfball punctured at its boundary center

A positive-height point is a star center for the entire punctured
nonnegative halfball, including its zero-height part. The actual
linear contraction is used in Dehn derivation 015.
-/

set_option autoImplicit false

open Set

namespace ContinuousAffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The full nonnegative halfball with its boundary center removed is
contractible. The complete zero-plane part is retained. -/
theorem contractibleSpace_halfspace_punctured_ball
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    {p : E} (hzero : ell p = 0) {ε : ℝ} (hε : 0 < ε) :
    ContractibleSpace ((Metric.ball p ε ∩ {x | 0 ≤ ell x}) \ {p} : Set E) := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hclosure : closure {x | 0 < ell x} = {x | 0 ≤ ell x} := by
    change closure ((ell : E → ℝ) ⁻¹' Ioi 0) = (ell : E → ℝ) ⁻¹' Ici 0
    rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have hpclosure : p ∈ closure (Metric.ball p ε ∩ {x | 0 < ell x}) := by
    apply Metric.isOpen_ball.inter_closure
    refine ⟨Metric.mem_ball_self hε, ?_⟩
    rw [hclosure]
    change 0 ≤ ell p
    rw [hzero]
  obtain ⟨b, hbball, hbpos⟩ := (Set.nonempty_of_mem hpclosure).of_closure
  have hbpositive : 0 < ell b := hbpos
  have hb : b ∈ (Metric.ball p ε ∩ {x | 0 ≤ ell x}) \ {p} := by
    refine ⟨⟨hbball, hbpositive.le⟩, ?_⟩
    intro hbp
    have hbp' : b = p := Set.mem_singleton_iff.mp hbp
    exact (ne_of_gt hbpositive) (by simpa only [hbp'] using hzero)
  have hconv : Convex ℝ (Metric.ball p ε ∩ {x | 0 ≤ ell x}) :=
    (convex_ball p ε).inter ((convex_Ici (0 : ℝ)).affine_preimage ell.toAffineMap)
  have hstar : StarConvex ℝ b ((Metric.ball p ε ∩ {x | 0 ≤ ell x}) \ {p}) := by
    intro x hx a c ha hc hac
    refine ⟨hconv hb.1 hx.1 ha hc hac, ?_⟩
    by_cases ha0 : a = 0
    · have hc1 : c = 1 := by linarith
      simpa only [ha0, hc1, zero_smul, one_smul, zero_add] using hx.2
    · intro hmem
      have heq : a • b + c • x = p := Set.mem_singleton_iff.mp hmem
      have hac' : 1 - c = a := by linarith
      have hmap := ell.toAffineMap.apply_lineMap b x c
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, hac'] at hmap
      have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hpos : 0 < a * ell b := mul_pos ha' hbpositive
      have hnonneg : 0 ≤ c * ell x := mul_nonneg hc hx.1.2
      have hval : ell (a • b + c • x) = 0 := by rw [heq, hzero]
      change ell (a • b + c • x) = a * ell b + c * ell x at hmap
      linarith
  exact hstar.contractibleSpace ⟨b, hb⟩

end ContinuousAffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.HalfspaceContractibleLinks
section
/-!
# Contractible complete vertex links in a full halfspace patch

The actual face-link retraction has a continuous section obtained by
uniformly scaling the entire compact link into a small halfball. This
includes every zero-height direction. See Cairns pp. 799--800, Hudson
pp. 15--17 and Dehn derivation 015.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- The complete link of a boundary vertex in an actual full local
halfspace is a retract of a constructed punctured halfball, hence is
contractible. Neither link nonemptiness nor a contraction is supplied.
See Dehn derivation 015. -/
theorem contractibleSpace_faceLink_singleton_of_halfspace_patch
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (hzero : ell p = 0) (hhalf : K.space ⊆ {z | 0 ≤ ell z})
    {V : Set E} (hV : IsOpen V) (hpV : p ∈ V)
    (hpatch : V ∩ {z | 0 ≤ ell z} ⊆ K.space) :
    ContractibleSpace (K.faceLink {p}).space := by
  let pK : K.space := ⟨p, K.vertices_subset_space hp⟩
  have hstar : (K.closedFaceStar {p}).space ∈ 𝓝[K.space] p := by
    rw [← map_nhds_subtype_val pK]
    apply K.closedFaceStar_mem_nhds_of_intrinsicInterior hK hp pK
    simp [pK, intrinsicInterior_singleton]
  obtain ⟨η, hη, hηstar⟩ := Metric.mem_nhdsWithin_iff.mp hstar
  have hsmall : V ∩ Metric.ball p η ∈ 𝓝 p :=
    inter_mem (hV.mem_nhds hpV) (Metric.ball_mem_nhds p hη)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  have hballstar : Metric.ball p ε ∩ {z | 0 ≤ ell z} ⊆
      (K.closedFaceStar {p}).space := by
    intro z hz
    exact hηstar ⟨(hball hz.1).2, hpatch ⟨(hball hz.1).1, hz.2⟩⟩
  let B : Set E := (Metric.ball p ε ∩ {z | 0 ≤ ell z}) \ {p}
  let D : Set E := (K.closedFaceStar {p}).space \
    (affineSpan ℝ (({p} : Finset E) : Set E) : Set E)
  have hspan : (affineSpan ℝ (({p} : Finset E) : Set E) : Set E) = {p} := by
    simp only [Finset.coe_singleton, AffineSubspace.coe_affineSpan_singleton]
  have hBD : B ⊆ D := by
    intro z hz
    exact ⟨hballstar hz.1, hspan.symm ▸ hz.2⟩
  obtain ⟨R, hRcont, hRmap, hRline⟩ := K.exists_continuous_faceLink_retraction hK {p}
  have hpHull : p ∈ convexHull ℝ (({p} : Finset E) : Set E) := by simp
  have hcompact : IsCompact (K.faceLink {p}).space :=
    (K.faceLink {p}).isCompact_space_of_finite (finite_faceLink_faces hK {p})
  obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.subset_ball_lt 0 p
  let δ : ℝ := min (1 / 2) (ε / (2 * M))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδone : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδM : δ * M < ε := by
    have hle : δ ≤ ε / (2 * M) := min_le_right _ _
    have hle' : δ * (2 * M) ≤ ε := (le_div_iff₀ (by positivity)).mp hle
    nlinarith
  have hline (y : E) (hy : y ∈ (K.faceLink {p}).space) :
      AffineMap.lineMap p y δ ∈ B := by
    obtain ⟨hD, _⟩ := hRline p hpHull y hy δ ⟨hδpos, hδone⟩
    have hstarle : K.closedFaceStar {p} ≤ K := fun _ ht => ht.1
    refine ⟨⟨?_, hhalf (space_subset_of_le hstarle hD.1)⟩, ?_⟩
    · rw [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs,
        abs_of_pos hδpos, dist_comm]
      exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp (hbound hy)) hδpos).trans hδM
    · exact hspan ▸ hD.2
  let ρ : C(B, (K.faceLink {p}).space) :=
    ⟨fun z => ⟨R z, hRmap (hBD z.property)⟩,
      (hRcont.mono hBD).domRestrict.subtype_mk _⟩
  let σ : C((K.faceLink {p}).space, B) :=
    ⟨fun y => ⟨AffineMap.lineMap p (y : E) δ, hline y y.property⟩, by
      apply Continuous.subtype_mk
      simp only [AffineMap.lineMap_apply_module]
      exact continuous_const.add (continuous_const.smul continuous_subtype_val)⟩
  have hinverse : Function.LeftInverse ρ σ := by
    intro y
    apply Subtype.ext
    exact (hRline p hpHull y y.property δ ⟨hδpos, hδone⟩).2
  let : ContractibleSpace B :=
    ell.contractibleSpace_halfspace_punctured_ball hell hzero hε
  exact ρ.contractibleSpace_of_retract σ hinverse

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineLinkHomeomorph
section
/-!
# The actual homeomorphism on an entire embedded face link

The exact image-face correspondence and compact carrier map give the
homeomorphism with its original pointwise values. See Cairns
pp. 799--800 and Dehn derivation 015.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- The actual finite face-affine embedding identifies the whole
source face link with the whole image face link. See derivation 015. -/
noncomputable def AffineOnFaces.faceLinkHomeomorphEmbeddedImage
    (hf : K.AffineOnFaces f) (hinj : InjOn f K.space)
    (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces) :
    (K.faceLink s).space ≃ₜ ((hf.embeddedImage hinj).faceLink (s.image f)).space := by
  let hfL : (K.faceLink s).AffineOnFaces f := fun t ht => hf t ht.1
  have hle : K.faceLink s ≤ K := fun _ ht => ht.1
  let hinjL : InjOn f (K.faceLink s).space := hinj.mono (space_subset_of_le hle)
  exact (hfL.homeomorphImage (finite_faceLink_faces hK s) hinjL).trans
    (Homeomorph.setCongr (hf.embeddedImage_faceLink_carrier_vertices hinj hs).1.symm)

/-- Every forward value is the original map, on the complete link.
See Dehn derivation 015. -/
theorem AffineOnFaces.faceLinkHomeomorphEmbeddedImage_apply
    (hf : K.AffineOnFaces f) (hinj : InjOn f K.space)
    (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    (x : (K.faceLink s).space) :
    (hf.faceLinkHomeomorphEmbeddedImage hinj hK hs x : F) = f x := rfl

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.OriginalBoundaryLinkContraction
section
/-!
# Contract the entire original boundary vertex link

The unchanged inverse model and original chart produce the actual
full halfspace patch. Its complete link contraction transports through
the actual original face-affine embedding. See Cairns pp. 799--800,
Hudson pp. 15--17 and Dehn derivation 015.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- An original boundary vertex has a contractible full link in the
same finite model. The actual original halfspace supplies the contraction;
no local link property is assumed. See Dehn derivation 015. -/
theorem contractibleSpace_faceLink_of_original_boundary_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpfront : (g p : X) ∈ frontier R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ContractibleSpace (K.faceLink {p}).space := by
  classical
  let a : E → V3 := fun z => B (g z)
  let S := K.closedStar p
  have hpface : {p} ∈ K.faces := K.mem_vertices.mp hp
  have hsS : {p} ∈ S.faces := ⟨hpface, by simpa using hpface⟩
  have hpS : p ∈ S.space := S.subset_space hsS (Finset.mem_singleton_self p)
  rcases hregion with hinterior | ⟨ell, v, hv, hhalf⟩
  · exact False.elim (hpfront.2
      (interior_maximal hinterior B.open_source (hsource hpS)))
  obtain ⟨hinj, O, hO, hpO, hOB, hOR⟩ :=
    K.exists_original_open_neighborhood_of_closedStar hK H g hg hp B hsource
  let J := hface.embeddedImage hinj
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := hface.embeddedImage_finite hinj hS
  have hpJ : a p ∈ J.vertices := by
    apply J.mem_vertices.mpr
    have hsJ := (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
    simpa only [Finset.image_singleton] using hsJ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hfront := B.isImage_frontier_of_affine_nonneg ell hell hhalf
  have hzero : ell (a p) = 0 :=
    (hfront.apply_mem_iff (hsource hpS)).mpr hpfront
  have hcontract : ContractibleSpace (J.faceLink {a p}).space := by
    apply J.contractibleSpace_faceLink_singleton_of_halfspace_patch hJ hpJ ell hell hzero
      (V := B '' O)
    · rw [hface.embeddedImage_space hinj]
      rintro _ ⟨z, hz, rfl⟩
      exact (hhalf (g z) (hsource hz)).mp (g z).property
    · exact B.isOpen_image_of_subset_source hO hOB
    · exact mem_image_of_mem B hpO
    · rw [hface.embeddedImage_space hinj]
      rintro z ⟨⟨x, hxO, rfl⟩, hxell⟩
      obtain ⟨y, hy, hyx⟩ := hOR ⟨hxO, (hhalf x (hOB hxO)).mpr hxell⟩
      exact ⟨y, hy, congrArg B hyx⟩
  let : ContractibleSpace (J.faceLink (({p} : Finset E).image a)).space := by
    rw [Finset.image_singleton]
    exact hcontract
  have hsourceLink :=
    (hface.faceLinkHomeomorphEmbeddedImage hinj hS hsS).contractibleSpace
  have hSl : S.faceLink {p} = K.faceLink {p} := by
    change (K.closedStar p).faceLink {p} = K.faceLink {p}
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.Subset.refl _)
  rwa [hSl] at hsourceLink

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.LinearIndependentFaceRefinement
section
/-!
# Position-vector independence under face refinement

An independent radial simplex lies on a linear functional's
level one. Every affine simplex contained in it consequently
has independent position vectors. This retains the radial
cone hypotheses under subdivision. See Cairns 1940, p. 802,
Hudson 1969, pp. 12--14 and M76 derivation 248.
-/

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Refining a simplex with independent position vectors
preserves position-vector independence. See Cairns p. 802
and M76 derivation 248. -/
theorem AffineIndependent.linearIndependent_of_convexHull_subset
    {s t : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (ht : LinearIndependent ℝ ((↑) : t → E))
    (hsub : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    LinearIndependent ℝ ((↑) : s → E) := by
  obtain ⟨L, hL⟩ := ht.exists_eq_one_on_convexHull
  exact hs.linearIndependent_of_linear_level L one_ne_zero
    (fun v => hL v (hsub (subset_convexHull ℝ _ v.property)))

namespace Geometry.SimplicialComplex

/-- Face containment in radial simplices preserves all the
linear-independence hypotheses for coning at zero. See
Cairns p. 802 and M76 derivation 248. -/
theorem linearIndependent_faces_of_face_containment
    (J K : SimplicialComplex ℝ E)
    (hK : ∀ t ∈ K.faces, LinearIndependent ℝ ((↑) : t → E))
    (hfaces : ∀ s ∈ J.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    ∀ s ∈ J.faces, LinearIndependent ℝ ((↑) : s → E) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hfaces s hs
  exact (J.indep hs).linearIndependent_of_convexHull_subset (hK t ht) hst

/-- Subdivision retains position-vector independence of
every face. See Hudson pp. 12--14 and derivation 248. -/
theorem IsSubdivision.linearIndependent_faces
    {J K : SimplicialComplex ℝ E} (hJK : J.IsSubdivision K)
    (hK : ∀ t ∈ K.faces, LinearIndependent ℝ ((↑) : t → E)) :
    ∀ s ∈ J.faces, LinearIndependent ℝ ((↑) : s → E) :=
  J.linearIndependent_faces_of_face_containment K hK hJK.face_subset

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.AlexanderBaseConeCarriers
section
/-!
# Actual cone carriers at Alexander's extreme planes

On a nonzero linear height plane, a finite geometric complex is
radially embedded. Its simplicial cone has exactly the union of
the segments from the apex to the original carrier. See Alexander
1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in the union of the segments from zero to a set
retains the actual base point and its closed radial parameter.
See Alexander p. 7 and M76 derivation 248. -/
theorem mem_convexJoin_zero_iff (s : Set E) (x : E) :
    x ∈ convexJoin ℝ {0} s ↔ ∃ y ∈ s, ∃ r ∈ Icc (0 : ℝ) 1, x = r • y := by
  rw [mem_convexJoin]
  constructor
  · rintro ⟨z, hz, y, hy, a, b, ha, hb, hab, he⟩
    rw [mem_singleton_iff] at hz
    subst z
    refine ⟨y, hy, b, ⟨hb, by linarith⟩, ?_⟩
    simpa only [smul_zero, zero_add] using he.symm
  · rintro ⟨y, hy, r, hr, rfl⟩
    exact ⟨0, mem_singleton 0, y, hy, 1 - r, r,
      sub_nonneg.mpr hr.2, hr.1, by ring, by simp⟩

/-- Central projection is injective on every nonzero linear
level, regardless of convexity or dimension of the subset.
See the cone construction in M76 derivation 248. -/
theorem LinearMap.injOn_normalize_of_level (L : E →ₗ[ℝ] ℝ) {s : Set E}
    {c : ℝ} (hc : c ≠ 0) (hL : ∀ x ∈ s, L x = c) :
    InjOn (normalize : E → E) s := by
  intro x hx y hy hxy
  have h := congrArg L hxy
  simp only [NormedSpace.normalize, map_smul, hL x hx, hL y hy, smul_eq_mul] at h
  have hnorm : ‖x‖ = ‖y‖ := inv_injective (mul_right_cancel₀ hc h)
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = ‖y‖ • normalize y := by rw [hnorm, hxy]
    _ = y := norm_smul_normalize y

namespace Geometry.SimplicialComplex

/-- An actual simplicial complex on a nonzero linear level has
linearly independent position vectors on each face. See
Alexander p. 7 and M76 derivation 248. -/
theorem linearIndependent_faces_of_linear_level (K : SimplicialComplex ℝ E)
    (L : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ x ∈ K.space, L x = c) :
    ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E) := by
  intro s hs
  exact (K.indep hs).linearIndependent_of_linear_level L hc
    (fun x => hL x (K.subset_space hs x.property))

/-- The geometric cone of a nonempty radial complex is exactly
the union of the segments from zero to its original carrier.
The nonempty hypothesis accounts for the center of an empty
geometric cone. See Alexander p. 7 and M76 derivation 248. -/
theorem coneAtZero_space_eq_convexJoin [DecidableEq E] (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hrad : InjOn (normalize : E → E) K.space) (hne : K.space.Nonempty) :
    (K.coneAtZero hlin hrad).space = convexJoin ℝ {0} K.space := by
  ext x
  rw [mem_convexJoin_zero_iff]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      have hsub : (s : Set E) ⊆ insert (0 : E) (s.erase 0 : Set E) := by
        intro y hy
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · exact Or.inr (Finset.mem_erase.mpr ⟨hy0, hy⟩)
      obtain ⟨y, hy, r, hr, hxr⟩ :=
        exists_pos_smul_of_mem_convexHull_insert_zero (convexHull_mono hsub hxs) hx0
      have hsK : s.erase 0 ∈ K.faces := hs.2.resolve_left (fun he => by simp [he] at hy)
      exact ⟨y, K.convexHull_subset_space hsK hy, r, ⟨hr.1.le, hr.2⟩, hxr⟩
  · rintro ⟨y, hy, r, hr, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    apply convexHull_subset_space (insert_zero_mem_coneAtZero_faces hlin hrad hs)
    rw [Finset.coe_insert]
    exact smul_mem_convexHull_insert_zero hys hr

/-- The cone from an extreme point to a triangulated transverse
section has an actual finite triangulation of its entire swept
carrier. No convexity of that section is needed. See Alexander
p. 7 and M76 derivation 248. -/
theorem exists_finite_cone_of_linear_level (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hne : K.space.Nonempty) (L : E →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : c ≠ 0) (hL : ∀ x ∈ K.space, L x = c) :
    ∃ C : SimplicialComplex ℝ E, C.faces.Finite ∧
      C.space = convexJoin ℝ {0} K.space := by
  classical
  let hlin := K.linearIndependent_faces_of_linear_level L hc hL
  let hrad := L.injOn_normalize_of_level hc hL
  exact ⟨K.coneAtZero hlin hrad, finite_coneAtZero_faces hK hlin hrad,
    K.coneAtZero_space_eq_convexJoin hlin hrad hne⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.RadialConeBoundary
section
/-!
# Exact radial formulas and complete cone boundaries

Affine cone maps retain every radial parameter. On a base
with injective radial normalization, the disk and its rim cone
have the exact expected membership formula. See Alexander
1924, pp. 6--7, Hudson 1969, pp. 15--19 and derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a radially embedded base, the specified cone boundary
consists exactly of the apex, the whole top and the rays over
the base rim. See Alexander pp. 6--7 and derivation 248. -/
theorem mem_base_union_convexJoin_iff_of_radial
    {s b : Set E} (hb : b ⊆ s) (hbne : b.Nonempty)
    (hs0 : (0 : E) ∉ s) (hrad : InjOn (normalize : E → E) s)
    {y : E} (hy : y ∈ s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • y ∈ s ∪ convexJoin ℝ {0} b ↔ r = 0 ∨ r = 1 ∨ y ∈ b := by
  have hy0 : y ≠ 0 := fun he => hs0 (he ▸ hy)
  constructor
  · intro h
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rcases h with hs | hs
    · have heq : r • y = y := hrad hs hy (normalize_smul_of_pos hrpos y)
      exact Or.inr (Or.inl (smul_left_injective ℝ hy0
        (by simpa only [one_smul] using heq)))
    · obtain ⟨z, hz, t, ht, heq⟩ := (mem_convexJoin_zero_iff b _).mp hs
      have ht0 : t ≠ 0 := by
        intro he
        rw [he, zero_smul] at heq
        exact hy0 ((smul_eq_zero.mp heq).resolve_left hr0)
      have htpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
      have hyz : y = z := hrad hy (hb hz) (by
        have h := congrArg (NormedSpace.normalize : E → E) heq
        rwa [normalize_smul_of_pos hrpos, normalize_smul_of_pos htpos] at h)
      exact Or.inr (Or.inr (hyz.symm ▸ hz))
  · rintro (hr0 | hr1 | hyb)
    · right
      obtain ⟨z, hz⟩ := hbne
      exact (mem_convexJoin_zero_iff b _).mpr
        ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simp [hr0]⟩
    · left
      simpa only [hr1, one_smul] using hy
    · right
      exact (mem_convexJoin_zero_iff b _).mpr ⟨y, hyb, r, hr, rfl⟩

namespace Geometry.SimplicialComplex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {f g : E → F}

/-- A face-affine cone extension fixing zero has the exact
radial formula on every base ray. No global linear functional
on the base is needed. See Hudson pp. 15--19 and derivation 248. -/
theorem AffineOnFaces.cone_extension_smul
    {hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E)}
    {hrad : InjOn (normalize : E → E) K.space}
    (hg : (K.coneAtZero hlin hrad).AffineOnFaces g)
    (hg0 : g 0 = 0) (hbase : EqOn g f K.space)
    {y : E} (hy : y ∈ K.space) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    g (r • y) = r • f y := by
  obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
  obtain ⟨a, ha⟩ := hg _ (insert_zero_mem_coneAtZero_faces hlin hrad hs)
  have hz : (0 : E) ∈ convexHull ℝ (insert 0 s : Finset E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  have hy' : y ∈ convexHull ℝ (insert 0 s : Finset E) :=
    convexHull_mono (by simp only [Finset.coe_insert]; exact subset_insert _ _) hys
  have hray : r • y ∈ convexHull ℝ (insert 0 s : Finset E) := by
    rw [Finset.coe_insert]
    exact smul_mem_convexHull_insert_zero hys hr
  have ha0 : a 0 = 0 := (ha hz).symm.trans hg0
  have hay : a y = f y := (ha hy').symm.trans (hbase hy)
  have hline : r • y = AffineMap.lineMap 0 y r := by
    simp [AffineMap.lineMap_apply]
  rw [ha hray, hline]
  change a.toAffineMap (AffineMap.lineMap 0 y r) = _
  rw [AffineMap.apply_lineMap]
  change AffineMap.lineMap (a 0) (a y) r = _
  rw [ha0, hay]
  simp [AffineMap.lineMap_apply]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ClosedStarBoundaryExtension
section
/-!
# Extending the entire link map over an actual closed star

Refine the prescribed finite PL link map into the original radial
link complex and cone its same affine formulas. The source is exactly
the geometric closed star, without a convexity assumption on that star.
See Hudson 1969, pp.15--19, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq E]

/-- A prescribed finite PL map of the whole actual link extends over
the literal closed star with its exact affine radial formula. Thus
every complete marked subcone uses the same map and center.
See Hudson pp.15--19 and derivation351. -/
theorem IsFinitePL.exists_closedStar_extension_radial
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {T : Set F} {e : (K.link 0).space ≃ₜ frontier T} (he : e.IsFinitePL)
    (hT : IsCompact T) (hcv : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    ∃ (g : E → F) (H : (K.closedStar 0).space ≃ₜ T), H.IsFinitePL ∧
      (∀ x, (H x : F) = g x) ∧ g 0 = 0 ∧
      (∀ x : (K.link 0).space, g x = e x) ∧
      ∀ (x : (K.link 0).space) (r : ℝ), r ∈ Icc 0 1 →
        g (r • (x : E)) = r • (e x : F) := by
  classical
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he
  obtain ⟨R, hR, hRJ, hRK⟩ := J.exists_finite_refinement_of_space_subset
    (K.link 0) hJ (SimplicialComplex.finite_link_faces hK 0) hJs.subset
  have hRs : R.space = (K.link 0).space := hRJ.space_eq.trans hJs
  have hfR := hRJ.affineOnFaces hf
  have hinj : InjOn f R.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hRs ▸ hx⟩ = e ⟨y, hRs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hfR.embeddedImage hinj
  have hLs : L.space = frontier T := by
    rw [hfR.embeddedImage_space, hRs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have hlinR := R.linearIndependent_faces_of_face_containment (K.link 0)
    (fun _ hs => SimplicialComplex.linearIndependent_of_mem_link_zero hs) hRK
  have hradR : InjOn (NormedSpace.normalize : E → E) R.space :=
    hRs.symm ▸ K.injOn_normalize_link
  have hlinL := L.linearIndependent_faces_of_space_subset_frontier hcv hT0 hLs.subset
  have hradL : InjOn (NormedSpace.normalize : F → F) L.space :=
    hLs.symm ▸ hcv.injOn_normalize_frontier hT0
  have hconeR : (R.coneAtZero hlinR hradR).space = (K.closedStar 0).space := by
    rw [R.coneAtZero_space_eq_convexJoin hlinR hradR (hRs.symm ▸ hne), hRs,
      ← SimplicialComplex.coneAtZero_link_eq_closedStar K hzero]
    exact ((K.link 0).coneAtZero_space_eq_convexJoin
      (fun _ hs => SimplicialComplex.linearIndependent_of_mem_link_zero hs)
      K.injOn_normalize_link hne).symm
  have hconeL := L.coneAtZero_space_of_frontier hlinL hradL hT hcv hT0 hLs
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hfR.exists_cone_extension_affine hinj hR hlinR hradR hlinL hradL
  have hHPL : H.IsFinitePL :=
    ⟨g, hg.finitePiecewiseAffineOn
      (SimplicialComplex.finite_coneAtZero_faces hR hlinR hradR), hH⟩
  let G := (Homeomorph.setCongr hconeR.symm).trans
    (H.trans (Homeomorph.setCongr hconeL))
  refine ⟨g, G, hHPL.setCongr hconeR hconeL, ?_, hg0, ?_, ?_⟩
  · intro x
    exact hH ⟨x, hconeR.symm.subset x.property⟩
  · intro x
    exact (hbase (hRs.symm.subset x.property)).trans (hef x).symm
  · intro x r hr
    rw [hg.cone_extension_smul hg0 hbase (hRs.symm.subset x.property) hr, ← hef x]

/-- A prescribed finite PL map of the whole actual vertex link onto
a convex frontier extends over the literal closed star. Every link
value is retained. See Hudson pp.15--19 and derivation351. -/
theorem IsFinitePL.exists_closedStar_extension
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {T : Set F} {e : (K.link 0).space ≃ₜ frontier T} (he : e.IsFinitePL)
    (hT : IsCompact T) (hcv : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    ∃ H : (K.closedStar 0).space ≃ₜ T, H.IsFinitePL ∧
      ∀ x : (K.link 0).space,
        H ⟨x, SimplicialComplex.space_subset_of_le (K.link_le_closedStar 0) x.property⟩ =
          ⟨e x, hT.isClosed.frontier_subset (e x).property⟩ := by
  obtain ⟨g, H, hH, hHg, _, hbase, _⟩ :=
    he.exists_closedStar_extension_radial K hK hzero hne hT hcv hT0
  refine ⟨H, hH, fun x => ?_⟩
  apply Subtype.ext
  exact (hHg ⟨x,
    SimplicialComplex.space_subset_of_le (K.link_le_closedStar 0) x.property⟩).trans (hbase x)

/-- An actual closed star whose complete link has a finite PL convex
frontier model is a finite PL ball with precisely that link as rim.
See Hudson pp.58--63 and derivation351. -/
theorem IsFinitePL.isFinitePLBallPair_closedStar
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {T : Set F} {e : (K.link 0).space ≃ₜ frontier T} (he : e.IsFinitePL)
    (hT : IsCompact T) (hcv : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    IsFinitePLBallPair F (K.closedStar 0).space (K.link 0).space := by
  obtain ⟨H, hH, hkeep⟩ := he.exists_closedStar_extension K hK hzero hne hT hcv hT0
  have hsub := SimplicialComplex.space_subset_of_le (K.link_le_closedStar 0)
  exact ⟨hsub, T, hT, hcv, ⟨0, hT0⟩, H, hH,
    H.mem_subset_iff_of_extension e hsub hT.isClosed.frontier_subset hkeep⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.SmallConvexHalfspaceNeighborhood
section
/-!
# Small convex neighborhoods with their exact radial halfspaces

An inverse coordinate cube fits inside any prescribed open
neighborhood of zero. Its normalized signed coordinates give
nonzero homogeneous halfspaces, and their finite triangulation
gives the whole frontier complex. See Cairns 1940, pp. 801--802,
Hudson 1969, pp. 12--19 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]

/-- Every open neighborhood of zero contains an actual compact
convex homogeneous halfspace neighborhood with a finite complex
covering its entire frontier. The nonzero target forms and the
whole neighborhood carrier are produced internally.
See Cairns pp. 801--802 and derivation 248. -/
theorem IsOpen.exists_small_convex_halfspace_frontier
    {U : Set E} (hU : IsOpen U) (hzero : (0 : E) ∈ U)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (K : SimplicialComplex ℝ E),
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ U ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      K.faces.Finite ∧ K.space = frontier C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hV : IsOpen (c '' U) := c.toHomeomorph.isOpenMap U hU
  have h0V : (0 : ι → ℝ) ∈ c '' U := ⟨0, hzero, map_zero c⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let C : Set E := c ⁻¹' closedBall (0 : ι → ℝ) r
  have hC : IsCompact C := c.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hcv : Convex ℝ C := (convex_closedBall (0 : ι → ℝ) r).linear_preimage c.toLinearMap
  have h0C : (0 : E) ∈ interior C := by
    change (0 : E) ∈ interior (c.toHomeomorph ⁻¹' closedBall (0 : ι → ℝ) r)
    rw [← c.toHomeomorph.preimage_interior]
    change c 0 ∈ interior (closedBall (0 : ι → ℝ) r)
    simpa only [map_zero] using
      (ball_subset_interior_closedBall (Metric.mem_ball_self (x := (0 : ι → ℝ)) hr))
  have hCU : C ⊆ U := by
    intro x hx
    have hnorm : ‖c x‖ ≤ r := by
      change c x ∈ closedBall (0 : ι → ℝ) r at hx
      simpa only [mem_closedBall, dist_zero_right] using hx
    have hnear : c x ∈ ball (0 : ι → ℝ) ε := by
      rw [mem_ball, dist_zero_right]
      exact hnorm.trans_lt (half_lt_self hε)
    obtain ⟨y, hy, hyx⟩ := hball hnear
    exact (c.injective hyx) ▸ hy
  let L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ := fun i =>
    r⁻¹ • (signedCubeCoordinate i).comp c.toLinearMap
  have hL (i : ι ⊕ ι) : L i ≠ 0 := by
    intro he
    apply signedCubeCoordinate_ne_zero i
    apply LinearMap.ext
    intro y
    have h := congrArg (fun f : E →ₗ[ℝ] ℝ => f (c.symm y)) he
    change r⁻¹ * signedCubeCoordinate i (c (c.symm y)) = 0 at h
    rw [c.apply_symm_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hr.ne')
  have hrep : C = {x | ∀ i, L i x ≤ 1} := by
    ext x
    change ‖c x - 0‖ ≤ r ↔ ∀ i, L i x ≤ 1
    rw [sub_zero]
    have hform (i : ι ⊕ ι) : L i x ≤ 1 ↔ signedCubeCoordinate i (c x) ≤ r := by
      change r⁻¹ * signedCubeCoordinate i (c x) ≤ 1 ↔ _
      rw [← div_eq_inv_mul, div_le_one hr]
    simp_rw [hform]
    constructor
    · exact fun hx i => (signedCubeCoordinate_le_norm i (c x)).trans hx
    · intro hx
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      have hp : c x i ≤ r := hx (.inl i)
      have hn : -c x i ≤ r := hx (.inr i)
      exact abs_le.mpr ⟨by linarith, hp⟩
  let A : (ι ⊕ ι) → E →ᵃ[ℝ] ℝ := fun i =>
    (L i).toAffineMap - AffineMap.const ℝ E 1
  let H := Finset.univ.image A
  have hrepA : C = {x | ∀ a ∈ H, a x ≤ 0} := by
    rw [hrep]
    ext x
    simp only [H, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, A, AffineMap.coe_sub, Pi.sub_apply,
      LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
  obtain ⟨J, hJ, hJC⟩ := hC.exists_finite_triangulation_of_halfspaces H hrepA
  exact ⟨C, L, J.frontierSubcomplex C, hC, hcv, h0C, hCU, hL, hrep,
    J.frontierSubcomplex_finite C hJ,
    J.frontierSubcomplex_space hC.isClosed hcv ⟨0, h0C⟩ hJC⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.FinitePositiveHeightGap
section
/-!
# Positive gaps below finite vertex heights

Insert a prescribed positive bound into the positive height set
and take half its minimum. This chooses an actual exceptional
slab avoiding every other vertex. See Alexander 1924, pp. 6--8
and M76 derivation 195.
-/

set_option autoImplicit false

open Set Geometry

/-- A finite family of real values has a positive lower gap
below all its positive members and below any prescribed positive
bound. Empty positive families are allowed. See Alexander
pp. 6--8 and M76 derivation 195. -/
theorem Set.Finite.exists_pos_lt_positive_values {ι : Type*} {s : Set ι}
    (hs : s.Finite) (f : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, β ∈ Ioo 0 δ ∧ ∀ i ∈ s, 0 < f i → β < f i := by
  classical
  let t : Finset ℝ := insert δ ((hs.toFinset.image f).filter (0 < ·))
  have ht : t.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
  have hpos : ∀ x ∈ t, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hδ
    · exact (Finset.mem_filter.mp hx).2
  have hm : 0 < t.min' ht := hpos _ (t.min'_mem ht)
  refine ⟨t.min' ht / 2, ⟨half_pos hm, ?_⟩, fun i hi hfi => ?_⟩
  · exact (half_lt_self hm).trans_le (t.min'_le δ (Finset.mem_insert_self _ _))
  · apply (half_lt_self hm).trans_le
    exact t.min'_le (f i) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i, hs.mem_toFinset.mpr hi, rfl⟩, hfi⟩))

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unique zero-height vertex of a finite complex has an
arbitrarily narrow positive closed slab containing no other
vertex. See Alexander pp. 6--8 and M76 derivation 195. -/
theorem exists_singleVertex_slab_width (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) {q : E}
    (hzero : ∀ z ∈ K.vertices, A z = 0 → z = q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, β ∈ Ioo 0 δ ∧ ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z := by
  obtain ⟨β, hβ, hgap⟩ :=
    (K.finite_vertices_of_finite_faces hK).exists_pos_lt_positive_values A hδ
  refine ⟨β, hβ, fun z hz hzq => ?_⟩
  have hAz : A z ≠ 0 := fun h => hzq (hzero z hz h)
  rcases lt_or_gt_of_ne hAz with hneg | hpos
  · exact Or.inl hneg
  · exact Or.inr (hgap z hz hpos)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.AlexanderRecursiveBirthStar
section
/-!
# The actual local star at an ordinary cap birth

A cap minimum separated from the other carrier is a vertex
of a subordinate union triangulation. Its whole closed star
lies in the cap and every other star vertex is strictly higher.
This is local geometry and imposes no genericity on the rest
of the surface. See Alexander 1924, p. 7, Hudson pp. 12--19
and M76 derivation 256.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite closed vertex star contains the whole carrier
in a sufficiently small ambient ball about its vertex.
This specializes the existing closed-face-star neighborhood
theorem. See Hudson pp. 12--19 and M76 derivation 256. -/
theorem exists_ball_inter_space_subset_closedStar [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E} (hq : q ∈ K.vertices) :
    ∃ η : ℝ, 0 < η ∧ K.space ∩ Metric.ball q η ⊆ (K.closedStar q).space := by
  let a : K.space := ⟨q, K.vertices_subset_space hq⟩
  have hstars : K.closedFaceStar {q} = K.closedStar q := by
    ext s
    change (s ∈ K.faces ∧ {q} ∪ s ∈ K.faces) ↔
      (s ∈ K.faces ∧ insert q s ∈ K.faces)
    rw [Finset.singleton_union]
  have hnh : (Subtype.val ⁻¹' (K.closedStar q).space : Set K.space) ∈ 𝓝 a := by
    rw [← hstars]
    apply K.closedFaceStar_mem_nhds_of_intrinsicInterior hK hq a
    simp [a, intrinsicInterior_singleton]
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnh
  refine ⟨η, hη, fun x hx => ?_⟩
  exact hball (show (⟨x, hx.1⟩ : K.space) ∈ Metric.ball a η from hx.2)

variable [FiniteDimensional ℝ E]

/-- A unique affine minimum on one finite carrier, outside
the other, is an actual vertex of a common triangulation.
Its closed star lies in the first carrier and has a positive
height gap at every other vertex. The star contains a full
carrier neighborhood. See Alexander p. 7 and derivation 256. -/
theorem exists_local_minimum_union_triangulation [DecidableEq E]
    (Kd Ks : SimplicialComplex ℝ E) (hd : Kd.faces.Finite) (hs : Ks.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqd : q ∈ Kd.space) (hqs : q ∉ Ks.space)
    (hmin : ∀ x ∈ Kd.space, A q ≤ A x)
    (hunique : ∀ x ∈ Kd.space, A x = A q → x = q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = Kd.space ∪ Ks.space ∧
      q ∈ L.vertices ∧ (L.closedStar q).space ⊆ Kd.space ∧
      (∃ η : ℝ, 0 < η ∧ L.space ∩ Metric.ball q η ⊆ (L.closedStar q).space) ∧
      ∃ β : ℝ, β ∈ Ioo 0 δ ∧
        ∀ v ∈ (L.closedStar q).vertices, v ≠ q → β < A v - A q := by
  classical
  let C : Bool → SimplicialComplex ℝ E := fun i => if i then Kd else Ks
  have hC (i : Bool) : (C i).faces.Finite := by cases i <;> assumption
  obtain ⟨L, hL, hLs, hfaces⟩ := exists_finite_triangulation_iUnion C hC
  have hspace : L.space = Kd.space ∪ Ks.space := by
    rw [hLs]
    ext x
    simp only [mem_iUnion, Bool.exists_bool, C, Bool.false_eq_true, if_false,
      if_true, mem_union]
    exact or_comm
  have hfaceCap (s : Finset E) (hsL : s ∈ L.faces)
      (hqsHull : q ∈ convexHull ℝ (s : Set E)) : convexHull ℝ (s : Set E) ⊆ Kd.space := by
    obtain ⟨i, r, hr, hsr⟩ := hfaces s hsL
    cases i with
    | false => exact (hqs ((C false).convexHull_subset_space hr (hsr hqsHull))).elim
    | true => exact hsr.trans ((C true).convexHull_subset_space hr)
  have hqL : q ∈ L.vertices := by
    obtain ⟨s, hsL, hqsHull⟩ := mem_space_iff.mp (hspace.symm.subset (Or.inl hqd))
    have hscap := hfaceCap s hsL hqsHull
    have hqsFace : q ∈ s := by
      by_contra hnot
      have hstrict : (s : Set E) ⊆ {x | A q < A x} := by
        intro x hx
        have hxd : x ∈ Kd.space := hscap (subset_convexHull ℝ _ hx)
        exact lt_of_le_of_ne (hmin x hxd) (fun heq =>
          hnot ((hunique x hxd heq.symm) ▸ hx))
      have hqq : A q < A q :=
        convexHull_min hstrict ((convex_Ioi (A q)).affine_preimage A) hqsHull
      exact (lt_irrefl _ hqq).elim
    exact L.down_closed hsL (Finset.singleton_subset_iff.mpr hqsFace)
      (Finset.singleton_nonempty q)
  have hstarCap : (L.closedStar q).space ⊆ Kd.space := by
    intro x hx
    obtain ⟨s, hsL, hxs⟩ := mem_space_iff.mp hx
    have hqinsert : q ∈ convexHull ℝ ((insert q s : Finset E) : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_insert_self q s)
    exact hfaceCap (insert q s) hsL.2 hqinsert
      (convexHull_mono (Finset.subset_insert q s) hxs)
  have hpositive (v : E) (hv : v ∈ (L.closedStar q).vertices) (hvq : v ≠ q) :
      0 < A v - A q := by
    have hvd := hstarCap ((L.closedStar q).vertices_subset_space hv)
    exact sub_pos.mpr (lt_of_le_of_ne (hmin v hvd)
      (fun heq => hvq (hunique v hvd heq.symm)))
  have hvertices :=
    (L.closedStar q).finite_vertices_of_finite_faces (finite_closedStar_faces hL q)
  obtain ⟨β, hβ, hgap⟩ := hvertices.exists_pos_lt_positive_values (fun x => A x - A q) hδ
  exact ⟨L, hL, hspace, hqL, hstarCap,
    L.exists_ball_inter_space_subset_closedStar hL hqL, β, hβ,
    fun v hv hvq => hgap v hv (hpositive v hv hvq)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.RadialComplexFrontierChart
section
/-!
# Finite PL charts onto the exact radial frontier section

Subdivide an arbitrary finite radial source by maximal target
halfspaces and rescale its vertices to the convex frontier.
Affine interpolation preserves the whole direction set, giving
the exact target section. See Cairns 1940, pp. 801--802,
Hudson 1969, pp. 12--19 and M76 derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite radial complex has a finite PL chart onto exactly
the points of a convex halfspace frontier in its radial directions.
The source need not be a convex body's whole frontier. See Cairns
pp. 801--802 and derivation 248. -/
theorem exists_finitePL_radial_frontier_section
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hradK : InjOn (NormedSpace.normalize : E → E) K.space)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : K.space ≃ₜ
        (frontier C ∩ (NormedSpace.normalize ⁻¹'
          (NormedSpace.normalize '' K.space)) : Set E), e.IsFinitePL := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.exists_finite_subdivision_min_affine hK
    (fun i => -(L i).toAffineMap)
  have hlin := hDK.linearIndependent_faces hlinK
  have hrad : InjOn (NormedSpace.normalize : E → E) D.space :=
    hradK.mono hDK.space_eq.subset
  have hDzero : (0 : E) ∉ D.space := by
    intro hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    exact (hlin s hs).zero_notMem_convexHull hzs
  let r : E → ℝ := fun x => (gauge C x)⁻¹
  have hfront (x : E) (hx : x ∈ D.space) :
      0 < r x ∧ r x • x ∈ frontier C :=
    hC.gauge_inv_smul_mem_frontier hcv hzero (fun he => hDzero (he ▸ hx))
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (hfront x (D.vertices_subset_space hx)).1
  let R := D.radialRescale hlin hrad r hr
  have hRsub : R.space ⊆ frontier C := by
    intro y hy
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hys
    obtain ⟨i, hi⟩ := hmin s hs
    have hvertices (v : E) (hv : v ∈ s) : L i (r v • v) = 1 := by
      apply linear_maximum_eq_one_of_radial_frontier L hL
        (hr v (D.face_subset_vertices hs hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (hfront v (D.subset_space hs hv)).2
    have hyC : y ∈ C := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hC.isClosed.frontier_subset (hfront v (D.subset_space hs hv)).2) hcv hys
    have hyi : L i y = 1 := (L i).eqOn_const_convexHull (by
      rintro _ ⟨v, hv, rfl⟩
      exact hvertices v hv) y hys
    rw [hrep, frontier_finite_linear_unit_halfspaces L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyC, i, hyi⟩
  have hdirections : NormedSpace.normalize '' R.space =
      NormedSpace.normalize '' K.space := by
    rw [D.normalize_image_radialRescale_space hlin hrad r hr, hDK.space_eq]
  have hRs : R.space = (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' K.space)) : Set E) := by
    apply Subset.antisymm
    · exact fun y hy => ⟨hRsub hy, hdirections ▸ mem_image_of_mem _ hy⟩
    · rintro y ⟨hyC, hydir⟩
      have hym : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space :=
        hdirections.symm ▸ hydir
      obtain ⟨z, hz, hzy⟩ := hym
      exact (hcv.injOn_normalize_frontier hzero (hRsub hz) hyC hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, _, hef, _⟩ :=
    D.exists_radialRescale_homeomorph hD hlin hrad r hr
  have he : e.IsFinitePL := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  exact ⟨(Homeomorph.setCongr hDK.space_eq.symm).trans
    (e.trans (Homeomorph.setCongr hRs)), he.setCongr hDK.space_eq hRs⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.TruncatedStarRadialBoundary
section
/-!
# Radial uniqueness on a height-truncated closed star

The two endpoint sections and the retained original link form
the radial boundary of a closed star cut between a negative and
a positive height. A strict radial shortening cannot remain on
this boundary. See Alexander 1924, pp. 6--7, Cairns 1940, p. 802
and M76 derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- The actual radial boundary of a height-truncated closed
star consists of its two full endpoint sections and its retained
original link. See Alexander pp. 6--7 and derivation 248. -/
def truncatedStarBoundary (K : SimplicialComplex ℝ E) (L : E →ₗ[ℝ] ℝ)
    (α β : ℝ) : Set E :=
  ((K.closedStar 0).space ∩ {x | L x = α}) ∪
    ((K.closedStar 0).space ∩ {x | L x = β}) ∪
    ((K.link 0).space ∩ {x | L x ∈ Icc α β})

/-- Every truncated boundary point lies in the actual closed
star and in the closed height band. See derivation 248. -/
theorem truncatedStarBoundary_subset_band (K : SimplicialComplex ℝ E)
    (L : E →ₗ[ℝ] ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    K.truncatedStarBoundary L α β ⊆
      (K.closedStar 0).space ∩ {x | L x ∈ Icc α β} := by
  rintro x ((hx | hx) | hx)
  · refine ⟨hx.1, ?_⟩
    change α ≤ L x ∧ L x ≤ β
    rw [show L x = α from hx.2]
    exact ⟨le_rfl, hαβ⟩
  · refine ⟨hx.1, ?_⟩
    change α ≤ L x ∧ L x ≤ β
    rw [show L x = β from hx.2]
    exact ⟨hαβ, le_rfl⟩
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
    exact ⟨convexHull_subset_space (K.link_le_closedStar 0 hs) hxs, hx.2⟩

/-- Zero is not on the radial boundary when the two cutting
planes have strict opposite signs. See derivation 248. -/
theorem zero_notMem_truncatedStarBoundary (K : SimplicialComplex ℝ E)
    (L : E →ₗ[ℝ] ℝ) {α β : ℝ} (hα : α < 0) (hβ : 0 < β) :
    (0 : E) ∉ K.truncatedStarBoundary L α β := by
  rintro ((h | h) | h)
  · exact hα.ne (by simpa only [map_zero] using (show L 0 = α from h.2).symm)
  · exact hβ.ne (by simpa only [map_zero] using (show L 0 = β from h.2))
  · exact K.zero_notMem_link_space h.1

/-- No radial shortening of a point in the truncated star
lies on its radial boundary, unless the factor is one.
The original link gives the exact outer radial endpoint.
See Alexander pp. 6--7 and derivation 248. -/
theorem eq_one_of_smul_mem_truncatedStarBoundary
    (K : SimplicialComplex ℝ E) (L : E →ₗ[ℝ] ℝ) {α β : ℝ}
    (hα : α < 0) (hβ : 0 < β) {x : E}
    (hx : x ∈ (K.closedStar 0).space ∩ {x | L x ∈ Icc α β})
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrx : r • x ∈ K.truncatedStarBoundary L α β) : r = 1 := by
  rcases hrx with (hlo | hhi) | hlink
  · have heq : r * L x = α := by
      simpa only [map_smul, smul_eq_mul] using (show L (r • x) = α from hlo.2)
    have hmul : 0 ≤ r * (L x - α) := mul_nonneg hr.1.le (sub_nonneg.mpr hx.2.1)
    nlinarith [hr.2]
  · have heq : r * L x = β := by
      simpa only [map_smul, smul_eq_mul] using (show L (r • x) = β from hhi.2)
    have hmul : 0 ≤ r * (β - L x) := mul_nonneg hr.1.le (sub_nonneg.mpr hx.2.2)
    nlinarith [hr.2]
  · have hx0 : x ≠ 0 := by
      intro h
      exact K.zero_notMem_link_space (by simpa only [h, smul_zero] using hlink.1)
    obtain ⟨y, hy, a, ha, hxy⟩ := exists_linkPoint_smul hx.1 hx0
    have hy0 : y ≠ 0 := fun h => K.zero_notMem_link_space (h ▸ hy)
    have heq : r • x = y := by
      apply K.injOn_normalize_link hlink.1 hy
      rw [normalize_smul_of_pos hr.1, hxy, normalize_smul_of_pos ha.1]
    have hprod : r * a = 1 := by
      apply smul_left_injective ℝ hy0
      simpa only [hxy, smul_smul, one_smul] using heq
    have hbound : r * a ≤ r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hr.1.le
    exact le_antisymm hr.2 (hprod ▸ hbound)

/-- Normalization is injective on the whole truncated radial
boundary, including the corners where link and plane pieces
meet. See Cairns p. 802 and M76 derivation 248. -/
theorem injOn_normalize_truncatedStarBoundary (K : SimplicialComplex ℝ E)
    (L : E →ₗ[ℝ] ℝ) {α β : ℝ} (hα : α < 0) (hβ : 0 < β) :
    InjOn (normalize : E → E) (K.truncatedStarBoundary L α β) := by
  have hband := K.truncatedStarBoundary_subset_band L (hα.trans hβ).le
  have hzero := K.zero_notMem_truncatedStarBoundary L hα hβ
  have hcase (x y : E) (hx : x ∈ K.truncatedStarBoundary L α β)
      (hy : y ∈ K.truncatedStarBoundary L α β)
      (hxy : normalize x = normalize y) (hle : ‖x‖ ≤ ‖y‖) : x = y := by
    have hx0 : x ≠ 0 := fun h => hzero (h ▸ hx)
    have hy0 : y ≠ 0 := fun h => hzero (h ▸ hy)
    have hratio : ‖x‖ / ‖y‖ ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0),
        (div_le_one (norm_pos_iff.mpr hy0)).mpr hle⟩
    have heq : (‖x‖ / ‖y‖) • y = x := by
      calc
        (‖x‖ / ‖y‖) • y = ‖x‖ • normalize y := by
          rw [NormedSpace.normalize, smul_smul, div_eq_mul_inv]
        _ = ‖x‖ • normalize x := by rw [hxy]
        _ = x := norm_smul_normalize x
    have hone := K.eq_one_of_smul_mem_truncatedStarBoundary L hα hβ (hband hy)
      hratio (heq.symm ▸ hx)
    simpa only [hone, one_smul] using heq.symm
  intro x hx y hy hxy
  rcases le_total ‖x‖ ‖y‖ with hle | hle
  · exact hcase x y hx hy hxy hle
  · exact (hcase y x hy hx hxy.symm hle).symm

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.TruncatedStarConeCarrier
section
/-!
# The actual cone carrier of a truncated star

Every ray through the original link meets the truncated radial
boundary at its maximal allowed parameter. The resulting union
of segments is exactly the complete closed star in the height
band. See Alexander 1924, pp. 6--7, Cairns 1940, p. 802 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- A closed star at zero contains the whole segment from zero
to each of its points. See Cairns p. 802 and derivation 248. -/
theorem smul_mem_closedStar_zero (K : SimplicialComplex ℝ E)
    {x : E} (hx : x ∈ (K.closedStar 0).space)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • x ∈ (K.closedStar 0).space := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have his : insert (0 : E) s ∈ (K.closedStar 0).faces :=
    ⟨hs.2, by simpa only [Finset.insert_idem] using hs.2⟩
  apply convexHull_subset_space his
  rw [Finset.coe_insert]
  exact smul_mem_convexHull_insert_zero hxs hr

/-- Every original link ray has an actual boundary endpoint
with maximal parameter in the closed truncated star. The
quotients occur only on strict nonzero height levels.
See Alexander pp. 6--7 and derivation 248. -/
theorem exists_truncatedStarBoundary_rayEndpoint
    (K : SimplicialComplex ℝ E) (L : E →ₗ[ℝ] ℝ)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    {y : E} (hy : y ∈ (K.link 0).space) :
    ∃ r ∈ Ioc (0 : ℝ) 1, r • y ∈ K.truncatedStarBoundary L α β ∧
      ∀ t ∈ Icc (0 : ℝ) 1, L (t • y) ∈ Icc α β → t ≤ r := by
  have hys : y ∈ (K.closedStar 0).space := by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    exact convexHull_subset_space (K.link_le_closedStar 0 hs) hys
  by_cases hlo : L y < α
  · have hyneg : L y < 0 := hlo.trans hα
    have hr : α / L y ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos_of_neg_of_neg hα hyneg, (div_le_one_of_neg hyneg).mpr hlo.le⟩
    have hlevel : L ((α / L y) • y) = α := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hyneg.ne]
    refine ⟨α / L y, hr, Or.inl (Or.inl
      ⟨K.smul_mem_closedStar_zero hys ⟨hr.1.le, hr.2⟩, hlevel⟩), ?_⟩
    intro t _ ht
    apply (le_div_iff_of_neg hyneg).mpr
    simpa only [map_smul, smul_eq_mul] using ht.1
  · by_cases hhi : β < L y
    · have hypos : 0 < L y := hβ.trans hhi
      have hr : β / L y ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hβ hypos, (div_le_one hypos).mpr hhi.le⟩
      have hlevel : L ((β / L y) • y) = β := by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hypos.ne']
      refine ⟨β / L y, hr, Or.inl (Or.inr
        ⟨K.smul_mem_closedStar_zero hys ⟨hr.1.le, hr.2⟩, hlevel⟩), ?_⟩
      intro t _ ht
      apply (le_div_iff₀ hypos).mpr
      simpa only [map_smul, smul_eq_mul] using ht.2
    · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_, fun _ ht _ => ht.2⟩
      rw [one_smul]
      change (y ∈ (K.closedStar 0).space ∩ {x | L x = α} ∪
        (K.closedStar 0).space ∩ {x | L x = β}) ∨
          y ∈ (K.link 0).space ∩ {x | L x ∈ Icc α β}
      exact Or.inr ⟨hy, not_lt.mp hlo, not_lt.mp hhi⟩

/-- A nonempty original link gives a nonempty truncated radial
boundary. See the zero case in M76 derivation 248. -/
theorem truncatedStarBoundary_nonempty (K : SimplicialComplex ℝ E)
    (L : E →ₗ[ℝ] ℝ) {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hne : (K.link 0).space.Nonempty) :
    (K.truncatedStarBoundary L α β).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, _, hr, _⟩ := K.exists_truncatedStarBoundary_rayEndpoint L hα hβ hy
  exact ⟨r • y, hr⟩

/-- The radial cone over the complete truncated boundary is
the entire closed star in the height band, without any
convexity assumption on that star. Nonemptiness supplies the
cone center. See Alexander pp. 6--7 and derivation 248. -/
theorem convexJoin_truncatedStarBoundary_eq_band
    (K : SimplicialComplex ℝ E) (L : E →ₗ[ℝ] ℝ)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hne : (K.link 0).space.Nonempty) :
    convexJoin ℝ {0} (K.truncatedStarBoundary L α β) =
      (K.closedStar 0).space ∩ {x | L x ∈ Icc α β} := by
  ext x
  rw [mem_convexJoin_zero_iff]
  constructor
  · rintro ⟨y, hy, r, hr, rfl⟩
    have hyband := K.truncatedStarBoundary_subset_band L (hα.trans hβ).le hy
    refine ⟨K.smul_mem_closedStar_zero hyband.1 hr, ?_⟩
    have hh := (convex_Icc α β).smul_mem_of_zero_mem
      (show (0 : ℝ) ∈ Icc α β from ⟨hα.le, hβ.le⟩) hyband.2 hr
    change L (r • y) ∈ Icc α β
    simpa only [map_smul, smul_eq_mul] using hh
  · intro hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := K.truncatedStarBoundary_nonempty L hα hβ hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨y, hy, a, ha, hxy⟩ := exists_linkPoint_smul hx.1 hx0
      obtain ⟨r, hr, hrb, hrmax⟩ :=
        K.exists_truncatedStarBoundary_rayEndpoint L hα hβ hy
      have har : a ≤ r := hrmax a ⟨ha.1.le, ha.2⟩ (hxy ▸ hx.2)
      refine ⟨r • y, hrb, a / r,
        ⟨div_nonneg ha.1.le hr.1.le, (div_le_one hr.1).mpr har⟩, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ hr.1.ne']
      exact hxy

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.CommonAffineSegmentPartition
section
/-!
# Common affine partitions for finite segment families

Unite finite PL breakpoint sets and enumerate them increasingly.
Every segment in the family has one affine formula on each
consecutive closed interval. See Hudson 1969, pp. 15--16 and
M76 derivation 138.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finitely many affine segments in a finite PL domain have
one strictly increasing parameter partition on which every
composed segment map is affine. Empty families and constant
segments are allowed. See M76 derivation 138. -/
theorem FinitePiecewiseAffineOn.exists_common_affine_segment_partition
    {f : E → F} {s : Set E} (hf : FinitePiecewiseAffineOn f s)
    {ι : Type*} [Finite ι] (a : ι → ℝ →ᴬ[ℝ] E)
    (ha : ∀ i, MapsTo (a i) (Icc (0 : ℝ) 1) s) :
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      t (Fin.last (n + 1)) = 1 ∧
      ∀ (i : ι) (j : Fin (n + 1)), ∃ A : ℝ →ᴬ[ℝ] F,
        EqOn (f ∘ a i) A (Icc (t j.castSucc) (t j.succ)) := by
  classical
  let := Fintype.ofFinite ι
  choose B hB hB0 hB1 hformula using fun i => hf.exists_affine_segment_breakpoints (a i) (ha i)
  let T := Finset.univ.biUnion B ∪ {0, 1}
  have hBT (i : ι) : (B i : Set ℝ) ⊆ T := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hB i hxi
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨n, t, ht, ht0, ht1, hrange, hgap⟩ := T.exists_ordered_partition zero_lt_one hT
    (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine ⟨n, t, ht, ht0, ht1, fun i j => ?_⟩
  have hmem (k : Fin (n + 2)) : t k ∈ Icc (0 : ℝ) 1 :=
    hT (hrange ▸ mem_range_self k)
  exact hformula i _ _ (hmem j.castSucc).1 (hmem j.succ).2
    (ht Fin.castSucc_lt_succ) ((hgap j).mono_right (hBT i))

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.FinProductRotation
section
/-!
# Cyclic indexing of uniformly subdivided polygon edges

The product enumeration increments the subdivision index until
its last value, then moves to the next original edge. This is the
index calculation for Hudson's PL subdivision, pp. 15--16.
See M76 derivation 138.
-/

set_option autoImplicit false

/-- A nonfinal product index rotates to the next inner index.
See the polygon subdivision indexing in M76 derivation 138. -/
theorem finRotate_finProdFinEquiv_castSucc {n m : ℕ} (i : Fin n) (j : Fin m) :
    finRotate (n * (m + 1)) (finProdFinEquiv (i, j.castSucc)) =
      finProdFinEquiv (i, j.succ) := by
  let := i.neZero
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', finProdFinEquiv_apply_val,
    Fin.val_castSucc, Fin.val_succ]
  rw [Nat.add_mod_mod]
  have hb := (finProdFinEquiv (i, j.succ)).isLt
  change j.val + 1 + (m + 1) * i.val < n * (m + 1) at hb
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The last inner product index rotates to the first index of
the next cyclic block, including the final-to-first transition.
See the polygon subdivision indexing in M76 derivation 138. -/
theorem finRotate_finProdFinEquiv_last {n m : ℕ} (i : Fin n) :
    finRotate (n * (m + 1)) (finProdFinEquiv (i, Fin.last m)) =
      finProdFinEquiv (finRotate n i, (0 : Fin (m + 1))) := by
  let := i.neZero
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', finProdFinEquiv_apply_val,
    Fin.val_last, Fin.val_zero, zero_add, Nat.add_mod_mod]
  calc
    (m + (m + 1) * i.val + 1) % (n * (m + 1)) =
        ((m + 1) * (i.val + 1)) % ((m + 1) * n) := by
      congr 1 <;> ring
    _ = (m + 1) * ((i.val + 1) % n) := Nat.mul_mod_mul_left _ _ _
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.UniformPolygonSubdivision
section
/-!
# Common parameter subdivisions of polygon edges

Subdivide every polygon edge at one increasing parameter sequence,
omitting each final endpoint from the vertex list. The resulting
polygon has the same boundary and exact subinterval edge formulas.
See Hudson 1969, pp. 12--16 and M76 derivation 138.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}

/-- Subdivide each polygon edge at a common list of parameters.
The final parameter is omitted from each block of vertices;
the next block supplies that shared endpoint. See derivation 138. -/
def subdivide (P : Polygon E n) (t : Fin (m + 2) → ℝ) : Polygon E (n * (m + 1)) :=
  ⟨fun k => let ij := finProdFinEquiv.symm k
    AffineMap.lineMap (P ij.1) (P (finRotate n ij.1)) (t ij.2.castSucc)⟩

/-- Product indices recover the prescribed point on each
original edge. See the subdivision calculation in derivation 138. -/
theorem subdivide_apply (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (i : Fin n) (j : Fin (m + 1)) :
    P.subdivide t (finProdFinEquiv (i, j)) =
      AffineMap.lineMap (P i) (P (finRotate n i)) (t j.castSucc) := by
  exact congrArg (fun ij : Fin n × Fin (m + 1) =>
    AffineMap.lineMap (P ij.1) (P (finRotate n ij.1)) (t ij.2.castSucc))
      (finProdFinEquiv.symm_apply_apply (i, j))

/-- The next subdivided vertex is the next parameter point on
the same edge, including block transitions and the cyclic closing
edge. See M76 derivation 138. -/
theorem subdivide_rotate_apply (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1)
    (i : Fin n) (j : Fin (m + 1)) :
    P.subdivide t (finRotate (n * (m + 1)) (finProdFinEquiv (i, j))) =
      AffineMap.lineMap (P i) (P (finRotate n i)) (t j.succ) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [finRotate_finProdFinEquiv_last, subdivide_apply]
    change AffineMap.lineMap _ _ (t 0) = AffineMap.lineMap _ _ (t (Fin.last (m + 1)))
    rw [ht0, ht1, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  · rw [finRotate_finProdFinEquiv_castSucc, subdivide_apply]
    rfl

/-- Each subdivided edge is precisely the affine image of its
closed parameter interval. See Hudson pp. 15--16 and derivation 138. -/
theorem subdivide_edgeSet (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1)
    (i : Fin n) (j : Fin (m + 1)) :
    (P.subdivide t).edgeSet ℝ (finProdFinEquiv (i, j)) =
      AffineMap.lineMap (P i) (P (finRotate n i)) '' Icc (t j.castSucc) (t j.succ) := by
  rw [edgeSet, subdivide_apply, subdivide_rotate_apply P t ht0 ht1]
  rw [← affineSegment_image, affineSegment_eq_segment, segment_eq_Icc (ht Fin.castSucc_lt_succ).le]

/-- Subdividing all edges at a common strictly increasing
partition preserves the entire polygon boundary. No simplicity
or nondegeneracy is needed here. See M76 derivation 138. -/
theorem subdivide_boundary (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1) :
    (P.subdivide t).boundary ℝ = P.boundary ℝ := by
  have hmem (j : Fin (m + 2)) : t j ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [P.subdivide_edgeSet t ht ht0 ht1] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    exact mem_iUnion.mpr ⟨i, r, ⟨(hmem _).1.trans hr.1, hr.2.trans (hmem _).2⟩, rfl⟩
  · intro hx
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.mp hx
    have hr' : r ∈ Icc (t 0) (t (Fin.last (m + 1))) := by rwa [ht0, ht1]
    obtain ⟨j, hj⟩ := ht.monotone.exists_mem_consecutive_Icc hr'
    apply mem_iUnion.mpr
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    rw [P.subdivide_edgeSet t ht ht0 ht1]
    exact ⟨r, hj, rfl⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonHalfOpenParameters
section
/-!
# Unique half-open edge parameters on a simple polygon

Assign every polygon vertex to its outgoing edge and exclude
the incoming edge's final parameter. The resulting edge and
parameter labels are unique. See Hudson 1969, pp. 15--16 and
the subdivision construction in M76 derivation 138.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Distinct labelled vertices in a polygon with at least three
vertices give distinct endpoints on every edge.
See the subdivision checks in M76 derivation 138. -/
theorem edge_endpoints_ne_of_injective (P : Polygon E (n + 3))
    (hinj : Function.Injective P) (i : Fin (n + 3)) :
    P i ≠ P (finRotate (n + 3) i) := by
  intro h
  have hi := (hinj h).symm
  rw [finRotate_apply] at hi
  have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
    (show i + 1 = i + 0 by simpa only [add_zero] using hi)
  have hv := congrArg Fin.val h1
  norm_num at hv

/-- On a simple simplicial polygon, parameters in `[0,1)`
uniquely determine both the edge and the parameter of a point.
The omitted right endpoint belongs to the next edge.
See M76 derivation 138. -/
theorem eq_of_halfOpen_edge_parameters (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {i j : Fin (n + 3)} {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (he : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) a =
      AffineMap.lineMap (P j) (P (finRotate (n + 3) j)) b) : i = j ∧ a = b := by
  let x := AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) a
  have hxi : x ∈ P.edgeSet ℝ i := ⟨a, ⟨ha.1, ha.2.le⟩, rfl⟩
  have hxj : x ∈ P.edgeSet ℝ j := ⟨b, ⟨hb.1, hb.2.le⟩, he.symm⟩
  have hfirst (k l : Fin (n + 3)) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
      (hkt : P k = AffineMap.lineMap (P l) (P (finRotate (n + 3) l)) t) : k = l := by
    have hkl := (P.vertex_mem_edgeSet_iff hP hinj k l).mp
      (show P k ∈ P.edgeSet ℝ l from ⟨t, ⟨ht.1, ht.2.le⟩, hkt.symm⟩)
    apply hkl.resolve_right
    intro hk
    have ht1 : t = 1 := AffineMap.lineMap_injective ℝ (P.edge_endpoints_ne_of_injective hinj l)
      (by rw [AffineMap.lineMap_apply_one]; exact hkt.symm.trans (congrArg P hk))
    exact ht.2.ne ht1
  have hij : i = j := by
    by_cases hxv : x ∈ range P
    · obtain ⟨k, hk⟩ := hxv
      exact (hfirst k i a ha hk).symm.trans (hfirst k j b hb (hk.trans he))
    · exact P.eq_of_mem_edgeSets_of_not_vertex hP hinj hxv hxi hxj
  subst j
  exact ⟨rfl, AffineMap.lineMap_injective ℝ (P.edge_endpoints_ne_of_injective hinj i) he⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.UniformPolygonSimplicity
section
/-!
# Simplicity of common parameter polygon subdivisions

Half-open edge coordinates give distinct subdivided vertices.
Consecutive parameter intervals and original edge incidence
preserve the exact simplicial intersection law. See Hudson 1969,
pp. 12--16 and M76 derivation 138.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}

/-- Subdividing a simple simplicial polygon at strictly increasing
common parameters preserves distinct vertices, including the cyclic
closing edge. See M76 derivation 138. -/
theorem injective_subdivide (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (t : Fin (m + 2) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1) :
    Function.Injective (P.subdivide t) := by
  have hparam (j : Fin (m + 1)) : t j.castSucc ∈ Ico (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      apply ht
      change j.val < m + 1
      exact j.isLt
  intro k l he
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [P.subdivide_apply, P.subdivide_apply] at he
  obtain ⟨hi, hj⟩ := P.eq_of_halfOpen_edge_parameters hP hinj (hparam j) (hparam j') he
  exact congrArg finProdFinEquiv (Prod.ext hi (Fin.castSucc_injective (m + 1) (ht.injective hj)))

/-- Common parameter subdivision preserves the simplicial
edge-intersection law of a simple polygon. Collinear successive
edges are allowed. See M76 derivation 138. -/
theorem hasSimplicialEdges_subdivide (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (t : Fin (m + 2) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1) :
    (P.subdivide t).HasSimplicialEdges := by
  have hparam (j : Fin (m + 2)) : t j ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
  have hend (i : Fin (n + 3)) (j : Fin (m + 1)) (r : ℝ) :
      AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) r ∈
        ((P.subdivide t).edgeVertices (finProdFinEquiv (i, j)) : Set E) ↔
      r = t j.castSucc ∨ r = t j.succ := by
    simp only [edgeVertices, Finset.coe_pair, mem_insert_iff, mem_singleton_iff,
      P.subdivide_apply, P.subdivide_rotate_apply t ht0 ht1,
      (AffineMap.lineMap_injective ℝ (P.edge_endpoints_ne_of_injective hinj i)).eq_iff]
  have hold (i : Fin (n + 3)) (j : Fin (m + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ)) : r ∈ Icc (0 : ℝ) 1 :=
    ⟨(hparam _).1.trans hr.1, hr.2.trans (hparam _).2⟩
  have hvertex (i : Fin (n + 3)) (j : Fin (m + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ))
      (hv : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) r ∈ range P) :
      r = t j.castSucc ∨ r = t j.succ := by
    obtain ⟨v, hv⟩ := hv
    have hvend := (P.vertex_mem_edgeSet_iff hP hinj v i).mp
      (show P v ∈ P.edgeSet ℝ i from ⟨r, hold i j hr, hv.symm⟩)
    rcases hvend with hvend | hvend
    · have hr0 : r = 0 := AffineMap.lineMap_injective ℝ (P.edge_endpoints_ne_of_injective hinj i)
        (by rw [AffineMap.lineMap_apply_zero]; exact hv.symm.trans (congrArg P hvend))
      exact Or.inl (le_antisymm (by linarith [(hparam j.castSucc).1]) hr.1)
    · have hr1 : r = 1 := AffineMap.lineMap_injective ℝ (P.edge_endpoints_ne_of_injective hinj i)
        (by rw [AffineMap.lineMap_apply_one]; exact hv.symm.trans (congrArg P hvend))
      exact Or.inr (le_antisymm hr.2 (by linarith [(hparam j.succ).2]))
  intro k l x hx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective l
  by_cases hi : i = i'
  · subst i'
    by_cases hj : j = j'
    · subst j'
      rw [inter_self, ← edgeSet_eq_convexHull]
      exact hx.1
    · obtain ⟨r, hr, hrx⟩ := (P.subdivide_edgeSet t ht ht0 ht1 i j) ▸ hx.1
      obtain ⟨s, hs, hsx⟩ := (P.subdivide_edgeSet t ht ht0 ht1 i j') ▸ hx.2
      have hrs : r = s := AffineMap.lineMap_injective ℝ
        (P.edge_endpoints_ne_of_injective hinj i) (hrx.trans hsx.symm)
      subst s
      obtain ⟨hjr, hjr'⟩ := ht.eq_endpoints_of_mem_consecutive_Icc hj hr hs
      apply subset_convexHull ℝ _
      exact hrx ▸ ⟨(hend i j r).mpr hjr, (hend i j' r).mpr hjr'⟩
  · obtain ⟨r, hr, hrx⟩ := (P.subdivide_edgeSet t ht ht0 ht1 i j) ▸ hx.1
    obtain ⟨s, hs, hsx⟩ := (P.subdivide_edgeSet t ht ht0 ht1 i' j') ▸ hx.2
    have hxi : x ∈ P.edgeSet ℝ i := ⟨r, hold i j hr, hrx⟩
    have hxi' : x ∈ P.edgeSet ℝ i' := ⟨s, hold i' j' hs, hsx⟩
    have hxv : x ∈ range P := by
      by_contra h
      exact hi (P.eq_of_mem_edgeSets_of_not_vertex hP hinj h hxi hxi')
    apply subset_convexHull ℝ _
    exact ⟨hrx ▸ (hend i j r).mpr (hvertex i j hr (hrx.symm ▸ hxv)),
      hsx ▸ (hend i' j' s).mpr (hvertex i' j' hs (hsx.symm ▸ hxv))⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonEdgeImages
section
/-!
# Polygon incidence under injective edge images

An injective boundary map carrying every whole edge to the segment
between the mapped vertices preserves the simplicial intersection
law. See Hudson 1969, pp. 15--16 and M76 derivation 138.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Exact straight-edge images under an injective boundary map
preserve the polygon's simplicial edge incidence. The image map
need not be affine away from each edge. See M76 derivation 138. -/
theorem hasSimplicialEdges_of_injective_edge_images (P : Polygon E n) (Q : Polygon F n)
    (hn : 3 ≤ n) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (f : E → F) (hf : InjOn f (P.boundary ℝ)) (hQ : ∀ i, Q i = f (P i))
    (hedge : ∀ i, Q.edgeSet ℝ i = f '' P.edgeSet ℝ i) : Q.HasSimplicialEdges := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hend (v i : Fin (k + 3)) (hvi : P v ∈ P.edgeSet ℝ i) :
      f (P v) ∈ (Q.edgeVertices i : Set F) := by
    rcases (P.vertex_mem_edgeSet_iff hP hinj v i).mp hvi with h | h
    · rw [h]
      simp [edgeVertices, hQ]
    · rw [h]
      simp [edgeVertices, hQ]
  intro i j x hx
  by_cases hij : i = j
  · subst j
    rw [inter_self, ← Q.edgeSet_eq_convexHull]
    exact hx.1
  · obtain ⟨y, hy, hyx⟩ := (hedge i) ▸ hx.1
    obtain ⟨z, hz, hzx⟩ := (hedge j) ▸ hx.2
    have hzy : z = y := hf (mem_iUnion.mpr ⟨j, hz⟩) (mem_iUnion.mpr ⟨i, hy⟩)
      (hzx.trans hyx.symm)
    subst z
    have hyv : y ∈ range P := by
      by_contra h
      exact hij (P.eq_of_mem_edgeSets_of_not_vertex hP hinj h hy hz)
    obtain ⟨v, rfl⟩ := hyv
    exact hyx ▸ subset_convexHull ℝ _ ⟨hend v i hy, hend v j hz⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonFinitePLImage
section
/-!
# Simple polygon images under finite PL embeddings

Subdivide every source edge at a common finite affine partition.
The mapped vertices then form a simple simplicial polygon with
exactly the image boundary. See Hudson 1969, pp. 15--16 and
M76 derivation 138.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- An injective finite PL image of a simple simplicial polygon
is the exact boundary of another simple simplicial polygon.
The number of vertices may increase. See M76 derivation 138. -/
theorem exists_polygon_finitePL_image (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {f : E → F} {s : Set E} (hf : FinitePiecewiseAffineOn f s)
    (hsub : P.boundary ℝ ⊆ s) (hfi : InjOn f (P.boundary ℝ)) :
    ∃ (N : ℕ) (Q : Polygon F (N + 3)), Function.Injective Q ∧ Q.HasSimplicialEdges ∧
      Q.boundary ℝ = f '' P.boundary ℝ := by
  let a (i : Fin (n + 3)) : ℝ →ᴬ[ℝ] E :=
    ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)),
      (AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) :
        ℝ →ᵃ[ℝ] E).continuous_of_finiteDimensional⟩
  obtain ⟨m, t, ht, ht0, ht1, hformula⟩ := hf.exists_common_affine_segment_partition a
    (fun i r hr => hsub (mem_iUnion.mpr ⟨i, r, hr, rfl⟩))
  let R := P.subdivide t
  have hRi : Function.Injective R := P.injective_subdivide hP hinj t ht ht0 ht1
  have hRs : R.HasSimplicialEdges := P.hasSimplicialEdges_subdivide hP hinj t ht ht0 ht1
  have hRb : R.boundary ℝ = P.boundary ℝ := P.subdivide_boundary t ht ht0 ht1
  let Q : Polygon F ((n + 3) * (m + 1)) := ⟨f ∘ R⟩
  have hQi : Function.Injective Q := by
    intro i j hij
    apply hRi
    apply hfi
    · rw [← hRb]
      exact mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩
    · rw [← hRb]
      exact mem_iUnion.mpr ⟨j, left_mem_affineSegment ℝ _ _⟩
    · exact hij
  have hedge (k : Fin ((n + 3) * (m + 1))) : Q.edgeSet ℝ k = f '' R.edgeSet ℝ k := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨A, hA⟩ := hformula i j
    have hle : t j.castSucc ≤ t j.succ := (ht Fin.castSucc_lt_succ).le
    have hleft := hA (left_mem_Icc.mpr hle)
    have hright := hA (right_mem_Icc.mpr hle)
    change f (a i (t j.castSucc)) = A (t j.castSucc) at hleft
    change f (a i (t j.succ)) = A (t j.succ) at hright
    change affineSegment ℝ (f (P.subdivide t (finProdFinEquiv (i, j))))
      (f (P.subdivide t (finRotate _ (finProdFinEquiv (i, j))))) =
        f '' (P.subdivide t).edgeSet ℝ (finProdFinEquiv (i, j))
    rw [P.subdivide_apply, P.subdivide_rotate_apply t ht0 ht1,
      P.subdivide_edgeSet t ht ht0 ht1]
    change affineSegment ℝ (f (a i (t j.castSucc))) (f (a i (t j.succ))) =
      f '' (a i '' Icc (t j.castSucc) (t j.succ))
    have hseg : A '' affineSegment ℝ (t j.castSucc) (t j.succ) =
        affineSegment ℝ (A (t j.castSucc)) (A (t j.succ)) :=
      affineSegment_image A.toAffineMap _ _
    rw [hleft, hright, ← hseg, affineSegment_eq_segment, segment_eq_Icc hle, image_image]
    exact hA.image_eq.symm
  have hsize : 3 ≤ (n + 3) * (m + 1) :=
    (by omega : 3 ≤ n + 3).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
  have hQs : Q.HasSimplicialEdges := R.hasSimplicialEdges_of_injective_edge_images Q hsize
    hRs hRi f (hRb ▸ hfi) (fun _ => rfl) hedge
  have hQb : Q.boundary ℝ = f '' P.boundary ℝ := by
    rw [← hRb]
    simp only [boundary, hedge, image_iUnion]
  refine ⟨(n + 3) * (m + 1) - 3, ?_⟩
  rw [Nat.sub_add_cancel hsize]
  exact ⟨Q, hQi, hQs, hQb⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ClosedStarConvexFrontier
section
/-!
# The actual link polygon on a small convex frontier

A convex neighborhood disjoint from the original link meets
its rays strictly before the link. The radial frontier chart
therefore parametrizes exactly the original star's frontier
section, and finite PL polygon transport retains that whole
section. See Cairns 1940, pp. 801--802, Alexander 1924,
pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- A convex neighborhood disjoint from the actual link meets
each link ray before its original endpoint. Its radial section
is exactly the complete closed-star frontier section.
See Cairns pp. 801--802 and derivation 248. -/
theorem radial_frontier_section_eq_closedStar_inter
    (K : SimplicialComplex ℝ E) {C : Set E}
    (hC : IsClosed C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    (hdisj : Disjoint C (K.link 0).space) :
    (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' (K.link 0).space)) : Set E) =
        (K.closedStar 0).space ∩ frontier C := by
  ext z
  constructor
  · rintro ⟨hzC, y, hy, hdir⟩
    have hz0 : z ≠ 0 := fun he => hzC.2 (he ▸ hzero)
    have hy0 : y ≠ 0 := fun he => K.zero_notMem_link_space (he ▸ hy)
    let r := ‖z‖ / ‖y‖
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr hy0)
    have hzy : z = r • y := by
      calc
        z = ‖z‖ • NormedSpace.normalize z := (norm_smul_normalize z).symm
        _ = ‖z‖ • NormedSpace.normalize y := by rw [hdir]
        _ = r • y := by rw [NormedSpace.normalize, smul_smul]; rfl
    have hrlt : r < 1 := by
      by_contra hn
      have hrinv : r⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr hr.le, (inv_le_one₀ hr).mpr (le_of_not_gt hn)⟩
      have hyC := hcv.smul_mem_of_zero_mem (interior_subset hzero)
        (hC.frontier_subset hzC) hrinv
      rw [hzy, inv_smul_smul₀ hr.ne'] at hyC
      exact disjoint_left.mp hdisj hyC hy
    have hys : y ∈ (K.closedStar 0).space :=
      space_subset_of_le (K.link_le_closedStar 0) hy
    exact ⟨hzy.symm ▸ K.smul_mem_closedStar_zero hys ⟨hr.le, hrlt.le⟩, hzC⟩
  · rintro ⟨hzstar, hzC⟩
    have hz0 : z ≠ 0 := fun he => hzC.2 (he ▸ hzero)
    obtain ⟨y, hy, r, hr, hzy⟩ := exists_linkPoint_smul hzstar hz0
    refine ⟨hzC, y, hy, ?_⟩
    rw [hzy, normalize_smul_of_pos hr.1]

variable [FiniteDimensional ℝ E]

/-- The actual link admits a finite PL chart onto the entire
closed-star section on a disjoint convex halfspace frontier.
See Cairns pp. 801--802 and derivation 248. -/
theorem exists_finitePL_link_convex_frontier_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : (K.link 0).space ≃ₜ ((K.closedStar 0).space ∩ frontier C : Set E),
      e.IsFinitePL := by
  obtain ⟨e, he⟩ := (K.link 0).exists_finitePL_radial_frontier_section
    (finite_link_faces hK 0) (fun _ hs => linearIndependent_of_mem_link_zero hs)
    (K.injOn_normalize_link) hC hcv hzero L hL hrep
  have heq := K.radial_frontier_section_eq_closedStar_inter hC.isClosed hcv hzero hdisj
  exact ⟨e.trans (Homeomorph.setCongr heq), he.setCongr rfl heq⟩

/-- A simple polygon realizing the whole original link gives
an actual simple polygon equal to the complete star section
on the small convex frontier. See Alexander pp. 6--7 and
M76 derivation 248. -/
theorem exists_polygon_closedStar_convex_frontier
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (hPspace : P.boundary ℝ = (K.link 0).space)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Function.Injective Q ∧ Q.HasSimplicialEdges ∧
      Q.boundary ℝ = (K.closedStar 0).space ∩ frontier C := by
  obtain ⟨e, ⟨f, hf, hef⟩⟩ :=
    K.exists_finitePL_link_convex_frontier_chart hK hC hcv hzero hdisj L hL hrep
  have hfi : InjOn f (K.link 0).space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  obtain ⟨N, Q, hQi, hQe, hQb⟩ :=
    P.exists_polygon_finitePL_image hP hinj hf hPspace.subset (hfi.mono hPspace.subset)
  refine ⟨N, Q, hQi, hQe, hQb.trans ?_⟩
  rw [hPspace]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hef ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro hy
    refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [← hef, e.apply_symm_apply]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ClosedStarConvexCone
section
/-!
# The whole local star as a cone inside a convex neighborhood

The radial frontier section cones to exactly the original star
inside the body. A carrier with no full-dimensional face has
empty ambient interior, supplying a frontier pole outside the
star. See Alexander 1924, pp. 6--7, Cairns 1940, pp. 801--802
and M76 derivation 248.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- The complete star section on a link-disjoint convex
frontier cones to exactly the star inside that body. Section
nonemptiness supplies the cone center. See Alexander pp. 6--7,
Cairns pp. 801--802 and derivation 248. -/
theorem convexJoin_closedStar_frontier_eq_inter
    (K : SimplicialComplex ℝ E) {C : Set E}
    (hC : IsCompact C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    (hdisj : Disjoint C (K.link 0).space)
    (hne : ((K.closedStar 0).space ∩ frontier C).Nonempty) :
    convexJoin ℝ {0} ((K.closedStar 0).space ∩ frontier C) =
      (K.closedStar 0).space ∩ C := by
  ext x
  rw [mem_convexJoin_zero_iff]
  constructor
  · rintro ⟨y, hy, r, hr, rfl⟩
    exact ⟨K.smul_mem_closedStar_zero hy.1 hr,
      hcv.smul_mem_of_zero_mem (interior_subset hzero)
        (hC.isClosed.frontier_subset hy.2) hr⟩
  · rintro ⟨hxstar, hxC⟩
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    obtain ⟨z, hzC, r, hr, hxz⟩ := hC.exists_frontier_pos_smul hcv hzero hxC hx0
    obtain ⟨y, hy, t, ht, hxy⟩ := exists_linkPoint_smul hxstar hx0
    have hdir : normalize y = normalize z := by
      have he := congrArg (normalize : E → E) (hxy.symm.trans hxz)
      simpa only [normalize_smul_of_pos ht.1, normalize_smul_of_pos hr.1] using he
    have hzstar : z ∈ (K.closedStar 0).space ∩ frontier C := by
      rw [← K.radial_frontier_section_eq_closedStar_inter hC.isClosed hcv hzero hdisj]
      exact ⟨hzC, y, hy, hdir⟩
    exact ⟨z, hzstar, r, ⟨hr.1.le, hr.2⟩, hxz⟩

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
/-- A finite geometric carrier with no full-dimensional face
has empty ambient interior. No purity or convexity is needed.
See Hudson 1969, p. 5 and M76 derivation 248. -/
theorem interior_space_eq_empty_of_card_le
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ E) :
    interior K.space = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s, hs, hscard, _⟩ := K.exists_full_face_of_mem_interior hK hx
  have hle := hcard s hs
  omega

omit [FiniteDimensional ℝ E] in
/-- A convex neighborhood of a vertex has an actual frontier
point outside its star when the complete carrier has empty
ambient interior. See Alexander pp. 6--7 and derivation 248. -/
theorem exists_frontier_notMem_closedStar
    (K : SimplicialComplex ℝ E) (hint : interior K.space = ∅)
    (hzeroK : (0 : E) ∈ K.space) {C : Set E}
    (hC : IsCompact C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C) :
    ∃ p : frontier C, (p : E) ∉ (K.closedStar 0).space := by
  have hnot : ¬ interior C ⊆ K.space := by
    intro hs
    have hsub : interior C ⊆ interior K.space :=
      interior_maximal hs isOpen_interior
    exact Set.notMem_empty 0 (hint ▸ hsub hzero)
  obtain ⟨x, hxC, hxK⟩ := Set.not_subset.mp hnot
  have hx0 : x ≠ 0 := fun he => hxK (he.symm ▸ hzeroK)
  obtain ⟨p, hp, r, hr, hxp⟩ :=
    hC.exists_frontier_pos_smul hcv hzero (interior_subset hxC) hx0
  refine ⟨⟨p, hp⟩, fun hpstar => hxK ?_⟩
  rw [hxp]
  exact space_subset_of_le (show K.closedStar 0 ≤ K from fun _ hs => hs.1)
    (K.smul_mem_closedStar_zero hpstar ⟨hr.1.le, hr.2⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.SmallClosedStarNeighborhood
section
/-!
# Small convex neighborhoods of an actual surface star

A coordinate cube lies in both the carrier-star neighborhood
and the complement of the original link. Its complete carrier
section is therefore the original star section. See Alexander
1924, pp. 6--7, Cairns 1940, pp. 801--802 and derivation 248.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {ι : Type*} [Finite ι]

/-- Every vertex has arbitrarily small actual convex
halfspace neighborhoods disjoint from the original link and
meeting the complete carrier in just its star. The whole
frontier triangulation is supplied. See Alexander pp. 6--7,
Cairns pp. 801--802 and derivation 248. -/
theorem exists_small_closedStar_halfspace_neighborhood
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzeroK : (0 : E) ∈ K.vertices) {U : Set E} (hU : IsOpen U)
    (hzeroU : (0 : E) ∈ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (J : SimplicialComplex ℝ E),
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ U ∧
      Disjoint C (K.link 0).space ∧
      K.space ∩ C = (K.closedStar 0).space ∩ C ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C := by
  obtain ⟨η, hη, hstar⟩ := K.exists_ball_inter_space_subset_closedStar hK hzeroK
  have hlink : IsClosed (K.link 0).space :=
    ((K.link 0).isCompact_space_of_finite (finite_link_faces hK 0)).isClosed
  let V := U ∩ ball (0 : E) η ∩ (K.link 0).spaceᶜ
  have hV : IsOpen V := (hU.inter isOpen_ball).inter hlink.isOpen_compl
  have hzeroV : (0 : E) ∈ V :=
    ⟨⟨hzeroU, mem_ball_self hη⟩, K.zero_notMem_link_space⟩
  obtain ⟨C, L, J, hC, hcv, h0C, hCV, hL, hrep, hJ, hJC⟩ :=
    hV.exists_small_convex_halfspace_frontier hzeroV c
  have hlocal : K.space ∩ C = (K.closedStar 0).space ∩ C := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨hstar ⟨hx.1, (hCV hx.2).1.2⟩, hx.2⟩
    · exact fun _ hx =>
        ⟨space_subset_of_le (show K.closedStar 0 ≤ K from fun _ hs => hs.1) hx.1, hx.2⟩
  exact ⟨C, L, J, hC, hcv, h0C, fun _ hx => (hCV hx).1.1,
    disjoint_left.mpr (fun _ hx hy => (hCV hx).2 hy), hlocal,
    hL, hrep, hJ, hJC⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ClosedStarInteriorBall
section
/-!
# Interior geometric vertex stars are actual PL balls

Choose a small convex frontier inside the actual carrier, disjoint
from the original link. The link chart covers that entire frontier,
and its conical extension identifies the original closed star and
its whole link. See Cairns 1940, pp.801--802, Hudson 1969, pp.58--63
and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- A vertex at zero in the interior of a finite carrier has an
actual finite PL closed-star ball with precisely its original link
as rim. No sphere or ball certificate is assumed. See derivation351. -/
theorem isFinitePLBallPair_closedStar_zero_of_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    IsFinitePLBallPair E (K.closedStar 0).space (K.link 0).space := by
  obtain ⟨C, L, _, hC, hcv, hC0, hCU, hdisj, hlocal, hL, hrep, _, _⟩ :=
    K.exists_small_closedStar_halfspace_neighborhood hK hz isOpen_interior hint c
  have hwhole : (K.closedStar 0).space ∩ frontier C = frontier C := by
    apply inter_eq_right.mpr
    intro x hx
    have hxC := hC.isClosed.frontier_subset hx
    exact (hlocal.subset ⟨interior_subset (hCU hxC), hxC⟩).1
  obtain ⟨e, he⟩ := K.exists_finitePL_link_convex_frontier_chart
    hK hC hcv hC0 hdisj L hL hrep
  let d := e.trans (Homeomorph.setCongr hwhole)
  have hd : d.IsFinitePL := he.setCongr rfl hwhole
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
    ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
  have hne : (K.link 0).space.Nonempty := ⟨d.symm ⟨x, hx⟩, (d.symm ⟨x, hx⟩).property⟩
  exact hd.isFinitePLBallPair_closedStar K hK hz hne hC hcv hC0

/-- Every actual interior vertex of a finite geometric carrier has
a closed-star PL ball with its complete original link as boundary.
Translation changes neither retained carrier. See derivation351. -/
theorem isFinitePLBallPair_closedStar_of_interior
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) (hint : p ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    IsFinitePLBallPair E (K.closedStar p).space (K.link p).space := by
  classical
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hap : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  let hf := K.affineOnFaces_affine a.toContinuousAffineMap
  have hinj : InjOn (a.toContinuousAffineMap : E → E) K.space :=
    fun _ _ _ _ h => a.injective h
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hK
  have hJstar : (J.closedStar 0).space = a '' (K.closedStar p).space := by
    have h := hf.embeddedImage_closedStar_space hinj hp
    change (J.closedStar (a p)).space = a '' (K.closedStar p).space at h
    simpa only [hap] using h
  have hJlink : (J.link 0).space = a '' (K.link p).space := by
    have h := hf.embeddedImage_link_space hinj hp
    change (J.link (a p)).space = a '' (K.link p).space at h
    simpa only [hap] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices hinj]
    exact ⟨p, hp, hap⟩
  have hJint : (0 : E) ∈ interior J.space := by
    change (0 : E) ∈ interior (hf.embeddedImage hinj).space
    rw [hf.embeddedImage_space hinj]
    change (0 : E) ∈ interior (a.toHomeomorph '' K.space)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hint, hap⟩
  have hball := J.isFinitePLBallPair_closedStar_zero_of_interior hJ hzJ hJint c
  have hback (S : Set E) : a.symm '' (a '' S) = S := by simp
  have himage := hball.affine_image a.symm.toContinuousAffineMap a.symm.injective.injOn
  change IsFinitePLBallPair E
    (a.symm '' (J.closedStar 0).space) (a.symm '' (J.link 0).space) at himage
  simpa only [hJstar, hJlink, hback] using himage

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Homotopy.Sphere.SphereConnectivity
section
/-!
# Low homotopy groups of spheres

Support-controlled smooth approximation preserves the cube boundary. A
dimension bound supplies a point omitted by its normalized range, and
stereographic projection then contracts the loop relative to its boundary.
-/

set_option autoImplicit false

open Set Metric Topology
open scoped unitInterval ContDiff

namespace Poincare.Topology

/-- Smooth approximation can fix the full inverse image of a chosen vector. -/
theorem exists_contDiff_approx_preserving_value
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (hf : Continuous f) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : V → E, ContDiff ℝ ∞ h ∧ (∀ z, dist (h z) (f z) < ε) ∧
      ∀ z, f z = x → h z = x := by
  have hf' : Continuous (fun z => f z - x) := hf.sub continuous_const
  obtain ⟨g, hg, hdist, hsupp⟩ := hf'.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨fun z => g z + x, hg.add contDiff_const, ?_, ?_⟩
  · intro z
    calc
      dist (g z + x) (f z) = dist (g z + x) ((f z - x) + x) := by
        rw [sub_add_cancel]
      _ = dist (g z) (f z - x) := dist_add_right _ _ _
      _ < ε := hdist z
  · intro z hz
    have hgz : g z = 0 := by
      by_contra hne
      have hmem := hsupp (show z ∈ Function.support g from hne)
      exact hmem (sub_eq_zero.mpr hz)
    simp only [hgz, zero_add]

/-- A smooth map with a lower-dimensional cone omits a normalized direction. -/
theorem exists_sphere_point_not_normalized_range
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : V → E) (hh : ContDiff ℝ 1 h)
    (hdim : Module.finrank ℝ V + 1 < Module.finrank ℝ E) :
    ∃ v : sphere (0 : E) 1, ∀ z, NormedSpace.normalize (h z) ≠ (v : E) := by
  let F : ℝ × V → E := fun z => z.1 • h z.2
  have hF : ContDiff ℝ 1 F := contDiff_fst.smul (hh.comp contDiff_snd)
  have hdim' : Module.finrank ℝ (ℝ × V) < Module.finrank ℝ E := by
    simpa only [Module.finrank_prod, Module.finrank_self, Nat.add_comm 1] using hdim
  obtain ⟨w, hw⟩ := (hF.dense_compl_range_of_finrank_lt_finrank hdim').nonempty
  have hwzero : w ≠ 0 := by
    intro hzero
    apply hw
    exact ⟨(0, 0), by simp only [F, zero_smul, hzero]⟩
  refine ⟨⟨NormedSpace.normalize w, ?_⟩, ?_⟩
  · exact mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hwzero)
  · intro z hz
    apply hw
    refine ⟨(‖w‖ * ‖h z‖⁻¹, z), ?_⟩
    change (‖w‖ * ‖h z‖⁻¹) • h z = w
    calc
      (‖w‖ * ‖h z‖⁻¹) • h z = ‖w‖ • NormedSpace.normalize (h z) := by
        rw [NormedSpace.normalize, mul_smul]
      _ = ‖w‖ • NormedSpace.normalize w := congrArg (fun a => ‖w‖ • a) hz
      _ = w := NormedSpace.norm_smul_normalize w

/-- A sphere loop omitting a point contracts through that point's
stereographic chart, with the entire cube boundary fixed. -/
theorem sphere_genLoop_homotopic_const_of_avoids
    {N E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : sphere (0 : E) 1} (v : sphere (0 : E) 1) (hx : x ≠ v)
    (p : GenLoop N (sphere (0 : E) 1) x) (hp : ∀ t, p t ≠ v) :
    GenLoop.Homotopic p GenLoop.const := by
  let e := stereographic (norm_eq_of_mem_sphere v)
  have htarget : e.target = univ := stereographic_target _
  have hxsource : x ∈ e.source := by
    simpa only [e, stereographic_source, mem_compl_iff, mem_singleton_iff] using hx
  have hpsource (t : I^N) : p t ∈ e.source := by
    simpa only [e, stereographic_source, mem_compl_iff, mem_singleton_iff] using hp t
  let f : C(I^N, (ℝ ∙ (v : E))ᗮ) :=
    ⟨fun t => e (p t), e.continuousOn.comp_continuous p.val.continuous hpsource⟩
  let H := ContinuousMap.Homotopy.affine f (ContinuousMap.const _ (e x))
  have hinverse : Continuous e.symm := by
    have he := e.continuousOn_symm
    rw [htarget] at he
    exact continuousOn_univ.mp he
  refine ⟨{
    toFun := fun z => e.symm (H z)
    continuous_toFun := hinverse.comp H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change e.symm (H (0, t)) = p t
    rw [H.apply_zero]
    exact e.left_inv (hpsource t)
  · intro t
    change e.symm (H (1, t)) = x
    rw [H.apply_one]
    exact e.left_inv hxsource
  · intro t a ha
    change e.symm (AffineMap.lineMap (e (p a)) (e x) (t : ℝ)) = p a
    rw [GenLoop.boundary p a ha, AffineMap.lineMap_same_apply]
    exact e.left_inv hxsource

/-- Every positive-dimensional cube loop below the sphere dimension has
an actual nullhomotopy relative to its coordinate boundary. -/
theorem sphere_genLoop_homotopic_const_of_dim_lt
    {N E : Type*} [Fintype N] [Nonempty N]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Fintype.card N + 1 < Module.finrank ℝ E)
    {x : sphere (0 : E) 1} (p : GenLoop N (sphere (0 : E) 1) x) :
    GenLoop.Homotopic p GenLoop.const := by
  let r : (N → ℝ) → I^N := fun z i => projIcc 0 1 zero_le_one (z i)
  have hr : Continuous r :=
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hret (t : I^N) : r (fun i => (t i : ℝ)) = t := by
    funext i
    exact projIcc_val zero_le_one (t i)
  let f : (N → ℝ) → E := fun z => p (r z)
  have hf : Continuous f := continuous_subtype_val.comp (p.val.continuous.comp hr)
  obtain ⟨h, hh, hdist, hfix⟩ :=
    exists_contDiff_approx_preserving_value hf (x : E) (ε := 1 / 2) (by norm_num)
  let hc : C(I^N, E) :=
    ⟨fun t => h (fun i => (t i : ℝ)),
      hh.continuous.comp (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i))⟩
  have hboundary (t : I^N) (ht : t ∈ Cube.boundary N) : hc t = (x : E) := by
    apply hfix
    change (p (r (fun i => (t i : ℝ))) : E) = (x : E)
    rw [hret, GenLoop.boundary p t ht]
  have hclose (t : I^N) : dist (hc t) (p t : E) < 1 := by
    have hd := hdist (fun i => (t i : ℝ))
    change dist (hc t) (p (r (fun i => (t i : ℝ))) : E) < 1 / 2 at hd
    rw [hret] at hd
    exact hd.trans (by norm_num)
  let pE : C(I^N, E) :=
    ⟨fun t => (p t : E), continuous_subtype_val.comp p.val.continuous⟩
  let H := ContinuousMap.Homotopy.affine pE hc
  have hH (z : unitInterval × I^N) : H z ≠ 0 := by
    have hd : dist (H z) (p z.2 : E) < 1 := by
      change dist (AffineMap.lineMap (p z.2 : E) (hc z.2) (z.1 : ℝ)) (p z.2 : E) < 1
      rw [dist_lineMap_left, Real.norm_of_nonneg z.1.2.1, dist_comm (p z.2 : E) (hc z.2)]
      exact (mul_le_of_le_one_left dist_nonneg z.1.2.2).trans_lt (hclose z.2)
    intro hzero
    simp only [hzero, dist_zero_left, norm_eq_of_mem_sphere, lt_self_iff_false] at hd
  have hhc (t : I^N) : hc t ≠ 0 := by
    simpa only [H.apply_one] using hH (1, t)
  have hunit (t : I^N) : NormedSpace.normalize (hc t) ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hhc t))
  have hunitH (z : unitInterval × I^N) :
      NormedSpace.normalize (H z) ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hH z))
  have hcont : Continuous (fun t => NormedSpace.normalize (hc t)) :=
    (hc.continuous.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hhc t))).smul hc.continuous
  have hcontH : Continuous (fun z => NormedSpace.normalize (H z)) :=
    (H.continuous.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hH z))).smul H.continuous
  let q : GenLoop N (sphere (0 : E) 1) x :=
    ⟨⟨fun t => ⟨NormedSpace.normalize (hc t), hunit t⟩, hcont.subtype_mk hunit⟩, by
      intro t ht
      apply Subtype.ext
      change NormedSpace.normalize (hc t) = (x : E)
      rw [hboundary t ht]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)⟩
  have hpq : GenLoop.Homotopic p q := by
    refine ⟨{
      toFun := fun z => ⟨NormedSpace.normalize (H z), hunitH z⟩
      continuous_toFun := hcontH.subtype_mk hunitH
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      apply Subtype.ext
      change NormedSpace.normalize (H (0, t)) = (p t : E)
      rw [H.apply_zero]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (p t))
    · intro t
      apply Subtype.ext
      change NormedSpace.normalize (H (1, t)) = NormedSpace.normalize (hc t)
      rw [H.apply_one]
    · intro t a ha
      apply Subtype.ext
      change NormedSpace.normalize (AffineMap.lineMap (p a : E) (hc a) (t : ℝ)) = (p a : E)
      rw [hboundary a ha, GenLoop.boundary p a ha, AffineMap.lineMap_same_apply]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)
  obtain ⟨v, hv⟩ := exists_sphere_point_not_normalized_range h (hh.of_le (by simp))
    (by simpa only [Module.finrank_fintype_fun_eq_card] using hdim)
  have havoid (t : I^N) : q t ≠ v := by
    intro heq
    exact hv (fun i => (t i : ℝ)) (congrArg Subtype.val heq)
  have hx : x ≠ v := by
    intro heq
    apply havoid (fun _ => 0)
    exact (GenLoop.boundary q _
      ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩).trans heq
  exact hpq.trans (sphere_genLoop_homotopic_const_of_avoids v hx q havoid)

/-- Positive sphere homotopy groups below the sphere dimension are trivial. -/
theorem sphere_homotopyGroup_subsingleton_of_dim_lt
    {N E : Type*} [Fintype N] [Nonempty N]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Fintype.card N + 1 < Module.finrank ℝ E)
    (x : sphere (0 : E) 1) :
    Subsingleton (HomotopyGroup N (sphere (0 : E) 1) x) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
  intro p q
  exact Quotient.sound ((sphere_genLoop_homotopic_const_of_dim_lt hdim p).trans
    (sphere_genLoop_homotopic_const_of_dim_lt hdim q).symm)

/-- A finite-dimensional real unit sphere of dimension at least two is
simply connected in the pinned fundamental-groupoid API. -/
theorem sphere_simplyConnectedSpace_of_two_lt_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨?_, ?_⟩
  · exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by omega)) (0 : E) zero_le_one)
  · intro x p
    let : Subsingleton (HomotopyGroup.Pi 1 (sphere (0 : E) 1) x) :=
      sphere_homotopyGroup_subsingleton_of_dim_lt (N := Fin 1)
        (by simpa only [Fintype.card_fin] using hdim) x
    let e := HomotopyGroup.pi1EquivFundamentalGroup (X := sphere (0 : E) 1) (x := x)
    have heq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
      e.symm.injective (Subsingleton.elim _ _)
    exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath heq)

end Poincare.Topology
end
