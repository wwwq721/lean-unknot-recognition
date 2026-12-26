-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL034
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL049

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.SubdivisionVertices
section
set_option maxHeartbeats 1200000
/-!
# Original vertices survive every geometric subdivision

An original vertex is extreme in every original simplex
containing it. Restriction to a fine simplex therefore
forces it to be one of that simplex's actual vertices.
See Hudson 1969, p. 5 and M76 derivation 248c.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A subdivision retains all original vertices. Finiteness
of the complexes and purity are not needed. See Hudson p. 5
and M76 derivation 248c. -/
theorem IsSubdivision.vertices_subset {K L : SimplicialComplex ℝ E}
    (hLK : L.IsSubdivision K) : K.vertices ⊆ L.vertices := by
  classical
  intro p hp
  obtain ⟨s, hs, hps⟩ := mem_space_iff.mp
    (hLK.space_eq.symm.subset (K.vertices_subset_space hp))
  obtain ⟨t, ht, hst⟩ := hLK.face_subset s hs
  have hpt : p ∈ t := (K.vertex_mem_convexHull_iff hp ht).mp (hst hps)
  have hext : IsExtreme ℝ (convexHull ℝ (t : Set E)) ({p} : Set E) := by
    simpa only [Finset.coe_singleton, convexHull_singleton] using
      (K.indep ht).isExtreme_convexHull_finset_subset (Finset.singleton_subset_iff.mpr hpt)
  have hpext : p ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ :=
    (hext.mono hst (singleton_subset_iff.mpr hps)).mem_extremePoints
  have hpsv : p ∈ s := extremePoints_convexHull_subset hpext
  exact L.down_closed hs (Finset.singleton_subset_iff.mpr hpsv)
    (Finset.singleton_nonempty p)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.OriginalInteriorVertexDual
section
set_option maxHeartbeats 1200000
/-!
# Actual original interior vertex-dual balls

The literal barycentric dual of an original vertex is its star in
the same barycentric subdivision. Every dual face lies in an original
star face, retaining the actual chart formula. The original interior
star theorem therefore constructs the whole dual ball and its complete
centroid link. See Wall013, section 4, Hudson 1969, pp. 8--9, 58--63.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- An original interior vertex has an actual barycentric dual
three-ball with its entire vertex link as boundary. Its inherited
chart and original model construct the ball; no ball certificate or
graph-interior hypothesis is assumed. See Wall013, section 4. -/
theorem isFinitePLBallPair_original_interior_vertex_dual
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpR : (g p : X) ∈ interior R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z))) :
    IsFinitePLBallPair V3 (K.barycentricDualBlock {p}).space
      ((K.barycentricDualBlock {p}).link p).space := by
  let J := K.barycentricSubdivision
  have hJs : J.space = K.space := K.barycentricSubdivision_isSubdivision.space_eq
  let H' : R ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) :=
    hg ⟨z, hJs.subset z.property⟩
  have hpJ : p ∈ J.vertices := K.barycentricSubdivision_isSubdivision.vertices_subset hp
  have hdual : K.barycentricDualBlock {p} = J.closedStar p :=
    K.barycentricDualBlock_singleton_eq_closedStar hp
  have hsource' : MapsTo (fun z => (g z : X)) (J.closedStar p).space B.source := by
    rw [← hdual]
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := K.exists_original_star_face_of_vertex_dual_face hp hs
    exact hsource ((K.closedStar p).convexHull_subset_space ht (hst hzs))
  have hface' : (J.closedStar p).AffineOnFaces (fun z => B (g z)) := by
    rw [← hdual]
    intro s hs
    obtain ⟨t, ht, hst⟩ := K.exists_original_star_face_of_vertex_dual_face hp hs
    obtain ⟨a, ha⟩ := hface t ht
    exact ⟨a, fun _ hx => ha (hst hx)⟩
  have hball := isFinitePLBallPair_original_interior_star J
    K.barycentricSubdivision_finite H' g hg' hpJ hpR B hsource' hface'
  rwa [← hdual] at hball

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLConicalHalfBlocks
section
set_option maxHeartbeats 1200000
/-!
# Actual half-blocks in a face-affine pair chart

Recognize the embedded image of the entire conical block, cut its
literal linear halfspaces and pull back through the original carrier
inverse. The original link and every active face are retained.
See Hudson 1969, pp.15--19, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] [DecidableEq E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]

/-- A concrete face-affine ambient chart certifies the actual closed
half-blocks, with the full original link and active cut planes as rim.
No chosen half-ball model or aligned subdivision is assumed.
See Hudson pp.58--63 and derivation351. -/
theorem AffineOnFaces.isFinitePLBallPair_conical_halfspaces
    {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.AffineOnFaces f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hstar : K.closedStar p = K)
    (hfp : f p = 0) (hint : (0 : F) ∈ interior (f '' K.space))
    (c : F ≃L[ℝ] (ι → ℝ)) (A : κ → F →ₗ[ℝ] ℝ)
    (hpositive : ∃ v : F, ∀ j, 0 < A j v) :
    IsFinitePLBallPair F (K.space ∩ {x | ∀ j, 0 ≤ A j (f x)})
      {x | x ∈ K.space ∧ (∀ j, 0 ≤ A j (f x)) ∧
        (x ∈ (K.link p).space ∨ ∃ j, A j (f x) = 0)} := by
  classical
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hK
  have hJs : J.space = f '' K.space := hf.embeddedImage_space hinj
  have hJstar : (J.closedStar 0).space = J.space := by
    have h := hf.embeddedImage_closedStar_space hinj hp
    change (J.closedStar (f p)).space = f '' (K.closedStar p).space at h
    simpa only [hfp, hstar, ← hJs] using h
  have hJlink : (J.link 0).space = f '' (K.link p).space := by
    have h := hf.embeddedImage_link_space hinj hp
    change (J.link (f p)).space = f '' (K.link p).space at h
    simpa only [hfp] using h
  have hzJ : (0 : F) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices hinj]
    exact ⟨p, hp, hfp⟩
  have hball := J.isFinitePLBallPair_closedStar_halfspace_cuts hJ hzJ
    (hJs.symm ▸ hint) c A hpositive
  rw [hJstar] at hball
  let Q : Set F := {x | ∀ j, 0 ≤ A j x}
  let T := J.space ∩ Q
  let g : F → E := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  have hback (x : F) (hx : x ∈ J.space) : g x ∈ K.space ∧ f (g x) = x := by
    obtain ⟨y, hy, rfl⟩ := hJs.subset hx
    rw [hleft hy]
    exact ⟨hy, rfl⟩
  have hg : FinitePiecewiseAffineOn g J.space :=
    (hf.invFunOn_embeddedImage hinj).finitePiecewiseAffineOn hJ
  have hginj : InjOn g J.space := by
    intro x hx y hy hxy
    exact (hback x hx).2.symm.trans ((congrArg f hxy).trans (hback y hy).2)
  have hsource : g '' (J.space ∩ {x | ∀ j, 0 ≤ A j x}) =
      K.space ∩ {x | ∀ j, 0 ≤ A j (f x)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(hback y hy.1).1, ?_⟩
      intro j
      rw [(hback y hy.1).2]
      exact hy.2 j
    · intro hx
      refine ⟨f x, ⟨hJs.symm.subset (mem_image_of_mem f hx.1), hx.2⟩, hleft hx.1⟩
  have hlinksub : (K.link p).space ⊆ K.space :=
    space_subset_of_le (fun _ hs => hs.1)
  have hrim : g '' {x | x ∈ J.space ∧ (∀ j, 0 ≤ A j x) ∧
      (x ∈ (J.link 0).space ∨ ∃ j, A j x = 0)} =
      {x | x ∈ K.space ∧ (∀ j, 0 ≤ A j (f x)) ∧
        (x ∈ (K.link p).space ∨ ∃ j, A j (f x) = 0)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hgy := hback y hy.1
      refine ⟨hgy.1, ?_, ?_⟩
      · intro j
        simpa only [hgy.2] using hy.2.1 j
      · rcases hy.2.2 with hylink | ⟨j, hj⟩
        · obtain ⟨z, hz, hzy⟩ := hJlink.subset hylink
          left
          rw [← hzy, hleft (hlinksub hz)]
          exact hz
        · exact Or.inr ⟨j, by simpa only [hgy.2] using hj⟩
    · rintro ⟨hxK, hxQ, hxr⟩
      refine ⟨f x, ⟨hJs.symm.subset (mem_image_of_mem f hxK), hxQ, ?_⟩, hleft hxK⟩
      rcases hxr with hxlink | hxplane
      · exact Or.inl (hJlink.symm.subset (mem_image_of_mem f hxlink))
      · exact Or.inr hxplane
  have hresult := hball.image_of_subset hg (show T ⊆ J.space from inter_subset_left) hginj
  simpa only [hsource, hrim] using hresult

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeFaces
section
set_option maxHeartbeats 1200000
/-!
# Actual half-faces of the single marked signed-tube model

Use the same selected ordinary chart and the literal original inverse.
One internally constructed convex parameter gives all four sheet
half-faces, their whole axis and outer arcs, and the endpoint foot
quarters. The same finite convex parameter and every cut equation are
retained. No disk, interval, ordering or map is supplied.
See the approved signed-tube B4 application, sections1--2, Hudson
pp.12--19,58--63 and Alexander pp.6--8. Joint assembly follows separately.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Construct every actual sheet half-face and endpoint foot quarter
of an original arc vertex, retaining the whole axis, outer arcs and
specified rims. The input chart is the same chart retained by the block
producer. See signed-tube B4, sections1--2. -/
theorem exists_original_signed_tube_faces
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0) :
    let V := K.barycentricDualBlock {(p : E)}
    let D := (M reg).barycentricDualBlock {(p : E)}
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.IsFinitePL ∧ theta.symm.IsFinitePL ∧
      (∀ z : V.space, (z : E) ∈ (V.link p).space ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g p)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g p)) j)) ∧
      IsFinitePLBallPair ℝ Z bZ ∧
      (∀ (i : Fin 2) (sign : Bool),
        let F := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
          if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := {z | z ∈ F ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
        IsFinitePLBallPair P2 F (Z ∪ O) ∧ IsFinitePLBallPair ℝ O bZ) ∧
      ((g p : X) ∈ frontier R → ∀ signs : Fin 2 → Bool,
        let F := {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
          if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
        IsFinitePLBallPair P2 F
          {z | z ∈ F ∧ (z ∈ (V.link p).space ∨
            z ∈ (M (sheet 0)).space ∨ z ∈ (M (sheet 1)).space)}) := by
  classical
  let V := K.barycentricDualBlock {(p : E)}
  let D := (M reg).barycentricDualBlock {(p : E)}
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hpA : (g p : X) ∈ A :=
    (harc p (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space p.property)
  have hpstar : (p : E) ∈ (K.closedStar p).space := by
    apply (K.closedStar p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hpzero := ((haxis (g p) (hsource hpstar)).mp hpA).2
  let J := K.barycentricSubdivision
  have hJs : J.space = K.space := K.barycentricSubdivision_isSubdivision.space_eq
  let HJ : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hgJ (z : J.space) : (g z : X) = (HJ.symm z : X) := hg ⟨z, hJs.subset z.property⟩
  have hpJ : (p : E) ∈ J.vertices := K.barycentricSubdivision_isSubdivision.vertices_subset hpK
  have hVeq : V = J.closedStar p := K.barycentricDualBlock_singleton_eq_closedStar hpK
  have hVfin : V.faces.Finite :=
    K.barycentricSubdivision_finite.subset (K.barycentricDualBlock_le {(p : E)})
  have hVK : V.space ⊆ K.space := fun _ hz =>
    hJs.subset (space_subset_of_le (K.barycentricDualBlock_le {(p : E)}) hz)
  have hcontain : ∀ s ∈ V.faces, ∃ t ∈ (K.closedStar p).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.exists_original_star_face_of_vertex_dual_face hpK hs
  have hVsource : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := hcontain s hs
    exact hsource ((K.closedStar p).convexHull_subset_space ht (hst hzs))
  have hVp : (p : E) ∈ V.vertices := by
    rw [hVeq]
    change {(p : E)} ∈ J.faces ∧ insert (p : E) {(p : E)} ∈ J.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ J.faces from hpJ)
  have hVself : V.closedStar p = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert (p : E) s ∈ J.faces) ∧
      insert (p : E) s ∈ J.faces ∧ insert (p : E) (insert (p : E) s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert (p : E) s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hnb := J.exists_original_open_neighborhood_inside_closedStar
    K.barycentricSubdivision_finite HJ g hgJ hpJ (hAC hpA) B (hVeq ▸ hVsource)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  let f : E → V3 := fun z => B (g z) - B (g p)
  let shift : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.id ℝ V3 - ContinuousAffineMap.const ℝ V3 (B (g p))
  have hf : V.AffineOnFaces f := (hface.of_face_containment hcontain).postcomp shift
  have hfi : InjOn f V.space := by
    intro x hx y hy hxy
    apply hinj hx hy
    simpa only [f, sub_add_cancel] using congrArg (fun v : V3 => v + B (g p)) hxy
  have hfp : f p = 0 := sub_self _
  have hfint : (0 : V3) ∈ interior (f '' V.space) := by
    have himage : f '' V.space = (Homeomorph.subRight (B (g p))) ''
        ((fun z => B (g z)) '' V.space) := by rw [image_image]; rfl
    rw [himage, ← Homeomorph.image_interior]
    exact ⟨B (g p), hint, sub_self _⟩
  have hcoord (z : E) (i : Fin 2) : f z i.castSucc = B (g z) i.castSucc := by
    fin_cases i <;> simp [f, hpzero.1, hpzero.2]
  have hcoord0 (z : E) : f z 0 = B (g z) 0 := hcoord z 0
  have hcoord1 (z : E) : f z 1 = B (g z) 1 := hcoord z 1
  let endpoint : Bool := decide ((g p : X) ∈ frontier R)
  have hregions (z : E) (hz : z ∈ V.space) :
      (z ∈ (M reg).space ↔ (endpoint = true → 0 ≤ f z 2)) ∧
      (z ∈ (M fr).space ↔ endpoint = true ∧ f z 2 = 0) := by
    by_cases hpF : (g p : X) ∈ frontier R
    · obtain ⟨hhalf, hfront⟩ := hregion.resolve_left
        (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource hpstar)) hpF)
      have hp2 : B (g p) 2 = 0 := (hfront _ (hsource hpstar)).mp hpF
      simp only [hreg z (hVK hz), hfr z (hVK hz), hhalf _ (hVsource hz),
        hfront _ (hVsource hz), endpoint, hpF, decide_true, true_implies, true_and]
      simp [f, hp2]
    · have hpnot : (p : E) ∉ (M fr).vertices := fun h => hpF
        ((hfr p (K.vertices_subset_space hpK)).mp ((M fr).vertices_subset_space h))
      have hfoot : V.space ∩ (M fr).space = ∅ := by
        rw [K.barycentricDualBlock_space_inter_subcomplex (M fr) (hMK fr) {(p : E)}]
        exact (M fr).barycentricDualBlock_space_eq_empty_of_not_face
          (Finset.singleton_nonempty (p : E)) hpnot
      have hball := isFinitePLBallPair_original_interior_vertex_dual K H g hg
        hpK (hAC hpA) B hsource hface
      have hconn := hball.isConnected.isPreconnected.image
        (fun z => (g z : X)) (hgPL.continuousOn.mono hVK)
      have hdis : Disjoint (frontier (interior R)) ((fun z => (g z : X)) '' V.space) := by
        apply disjoint_left.mpr
        rintro _ hfront ⟨w, hw, rfl⟩
        exact (hfoot.subset ⟨hw, (hfr w (hVK hw)).mpr (frontier_interior_subset hfront)⟩).elim
      have hpR : (g p : X) ∈ interior R := by
        by_contra hn
        exact hpF ⟨subset_closure (hAR hpA), hn⟩
      have hzR := hconn.m76_subset_of_disjoint_frontier isOpen_interior hdis
        ⟨g p, mem_image_of_mem _ (V.vertices_subset_space hVp), hpR⟩ (mem_image_of_mem _ hz)
      have hzreg := (hreg z (hVK hz)).mpr (interior_subset hzR)
      have hzfr : z ∉ (M fr).space := fun h =>
        disjoint_left.mp disjoint_interior_frontier hzR ((hfr z (hVK hz)).mp h)
      simp [endpoint, hpF, hzreg, hzfr]
  have hsheetf (i : Fin 2) (z : E) (hz : z ∈ V.space) :
      z ∈ (M (sheet i)).space ↔ (endpoint = true → 0 ≤ f z 2) ∧ f z i.castSucc = 0 := by
    rw [hsheet i z (hVK hz), hsheets i (g z) (hVsource hz),
      ← hreg z (hVK hz), (hregions z hz).1, hcoord]
  have harcf (z : E) (hz : z ∈ V.space) : z ∈ (M arc).space ↔
      (endpoint = true → 0 ≤ f z 2) ∧ f z 0 = 0 ∧ f z 1 = 0 := by
    rw [harc z (hVK hz), haxis (g z) (hVsource hz),
      ← hreg z (hVK hz), (hregions z hz).1]
    simp only [f, Pi.sub_apply, hpzero.1, hpzero.2, sub_zero]
  have hDspace : D.space = V.space ∩ (M reg).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(p : E)}).symm
  let I := hf.embeddedImage hfi
  have hI : I.faces.Finite := hf.embeddedImage_finite hfi hVfin
  have hIs : I.space = f '' V.space := hf.embeddedImage_space hfi
  have hIstar : (I.closedStar 0).space = f '' V.space := by
    simpa only [hfp, hVself] using hf.embeddedImage_closedStar_space hfi hVp
  have hIlink : (I.link 0).space = f '' (V.link p).space := by
    simpa only [hfp] using hf.embeddedImage_link_space hfi hVp
  have hzI : (0 : V3) ∈ I.vertices := by
    rw [hf.embeddedImage_vertices hfi]
    exact ⟨p, hVp, hfp⟩
  obtain ⟨C0, L, T, hC, hcv, hC0, hL, hrep, hT, hTlink, hcuts⟩ :=
    I.exists_finitePL_closedStar_chart_preserving_cut_family hI hzI
      (hIs.symm ▸ hfint) (ContinuousLinearEquiv.refl ℝ V3)
      (fun j : Fin 3 => LinearMap.proj j)
  let u : V.space ≃ₜ (I.closedStar 0).space :=
    (hf.homeomorphImage hVfin hfi).trans (Homeomorph.setCongr hIstar.symm)
  have hu : u.IsFinitePL := ⟨f, hf.finitePiecewiseAffineOn hVfin, fun _ => rfl⟩
  let theta : V.space ≃ₜ C0 := u.trans T
  have htheta : theta.IsFinitePL := hu.trans hT
  have hlinksub : (V.link p).space ⊆ V.space :=
    space_subset_of_le (show V.link p ≤ V from fun _ hs => hs.1)
  have hlink (z : V.space) : (z : E) ∈ (V.link p).space ↔ (theta z : V3) ∈ frontier C0 := by
    have hfz : f z ∈ (I.link 0).space ↔ (z : E) ∈ (V.link p).space := by
      rw [hIlink]
      exact ⟨fun ⟨w, hw, he⟩ => hfi (hlinksub hw) z.property he ▸ hw,
        fun hz => mem_image_of_mem f hz⟩
    exact hfz.symm.trans (hTlink (u z))
  have hmarks (j : Fin 3) (z : V.space) :
      ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j) := hcuts j (u z)
  refine ⟨C0, L, theta, hC, hcv, hC0, hL, hrep, htheta, htheta.symm,
    hlink, hmarks, ?_⟩
  obtain ⟨q, hq, hqval⟩ := htheta.symm
  have hqin (x : V3) (hx : x ∈ C0) : q x ∈ V.space := by
    rw [← hqval ⟨x, hx⟩]
    exact (theta.symm ⟨x, hx⟩).property
  have hforward (x : V3) (hx : x ∈ C0) : (theta ⟨q x, hqin x hx⟩ : V3) = x := by
    have he : (⟨q x, hqin x hx⟩ : V.space) = theta.symm ⟨x, hx⟩ :=
      Subtype.ext (hqval ⟨x, hx⟩).symm
    rw [he, theta.apply_symm_apply]
  have hback (z : V.space) : q (theta z) = z := by
    rw [← hqval (theta z), theta.symm_apply_apply]
  have hqi : InjOn q C0 := by
    intro x hx y hy he
    have he' : (⟨q x, hqin x hx⟩ : V.space) = ⟨q y, hqin y hy⟩ := Subtype.ext he
    have ht := congrArg (fun z : V.space => (theta z : V3)) he'
    exact (hforward x hx).symm.trans (ht.trans (hforward y hy))
  have hqzero (x : V3) (hx : x ∈ C0) (j : Fin 3) : x j = 0 ↔ f (q x) j = 0 := by
    have h := (hmarks j ⟨q x, hqin x hx⟩).1
    rwa [hforward x hx] at h
  have hqpos (x : V3) (hx : x ∈ C0) (j : Fin 3) : 0 ≤ x j ↔ 0 ≤ f (q x) j := by
    have h := (hmarks j ⟨q x, hqin x hx⟩).2
    rwa [hforward x hx] at h
  have hqside (x : V3) (hx : x ∈ C0) (j : Fin 3) (b : Bool) :
      (if b then 0 ≤ x j else x j ≤ 0) ↔
        (if b then 0 ≤ f (q x) j else f (q x) j ≤ 0) := by
    cases b
    · change x j ≤ 0 ↔ f (q x) j ≤ 0
      constructor
      · intro hn
        by_contra hp
        have hz := le_antisymm hn ((hqpos x hx j).mpr (le_of_lt (lt_of_not_ge hp)))
        exact (lt_of_not_ge hp).ne' ((hqzero x hx j).mp hz)
      · intro hn
        by_contra hp
        have hz := le_antisymm hn ((hqpos x hx j).mp (le_of_lt (lt_of_not_ge hp)))
        exact (lt_of_not_ge hp).ne' ((hqzero x hx j).mpr hz)
    · exact hqpos x hx j
  have hqfront (x : V3) (hx : x ∈ C0) : x ∈ frontier C0 ↔ q x ∈ (V.link p).space := by
    rw [hlink ⟨q x, hqin x hx⟩, hforward x hx]
  have himage (P : V3 → Prop) (Q : E → Prop)
      (hPQ : ∀ x ∈ C0, P x ↔ Q (q x)) :
      q '' {x | x ∈ C0 ∧ P x} = {z | z ∈ V.space ∧ Q z} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hqin x hx.1, (hPQ x hx.1).mp hx.2⟩
    · rintro ⟨hz, hQ⟩
      refine ⟨theta ⟨z, hz⟩, ⟨(theta ⟨z, hz⟩).property, ?_⟩, hback ⟨z, hz⟩⟩
      apply (hPQ _ (theta ⟨z, hz⟩).property).mpr
      simpa only [hback] using hQ
  -- The same finite inequalities build planar faces and the real axis.
  have hsection {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y] {α : Type} [Fintype α]
      (a : Y →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] Y) (hleft : Function.LeftInverse r a)
      (ha0 : a 0 = 0) (cuts : α → Y →ₗ[ℝ] ℝ)
      (hpos : ∃ v : Y, ∀ i, 0 < cuts i v) :
      IsFinitePLBallPair Y {w | a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w}
        {w | (a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w) ∧
          (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
    have hright : LeftInvOn a r (range a) := by rintro _ ⟨w, rfl⟩; rw [hleft w]
    have hrange : range a = {x | a (r x) = x} :=
      Set.ext fun x => ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
    have hclosed : IsClosed (range a) := by
      rw [hrange]
      exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
    have him : r '' (C0 ∩ range a) = a ⁻¹' C0 := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        change a (r x) ∈ C0
        rw [hright hx.2]
        exact hx.1
      · exact fun hw => ⟨a w, ⟨hw, mem_range_self w⟩, hleft w⟩
    have hcpt : IsCompact (a ⁻¹' C0) := him ▸ (hC.inter_right hclosed).image r.continuous
    have hz : (0 : Y) ∈ interior (a ⁻¹' C0) := by
      apply preimage_interior_subset_interior_preimage a.continuous
      change a 0 ∈ interior C0
      rw [ha0]
      exact hC0
    obtain ⟨v, hv⟩ := hpos
    have hnonzero (i : α) : cuts i ≠ 0 := by
      intro he
      have h := hv i
      rw [he, LinearMap.zero_apply] at h
      exact (lt_irrefl _ h)
    let Q : Set Y := {w | ∀ i, 0 ≤ cuts i w}
    have hQc : IsClosed Q := by
      simp only [Q, ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (cuts i).continuous_of_finiteDimensional
    have hQi : interior Q = {w | ∀ i, 0 < cuts i w} := by
      have h := interior_finite_affine_halfspaces (fun i => -(cuts i).toAffineMap)
        (fun i => by simpa using hnonzero i)
      simpa only [Q, AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
        neg_nonpos, neg_lt_zero] using h
    let T0 := a ⁻¹' C0 ∩ Q
    have hTc : IsCompact T0 := hcpt.inter_right hQc
    have hTi : interior T0 = a ⁻¹' interior C0 ∩ {w | ∀ i, 0 < cuts i w} := by
      change interior (a ⁻¹' C0 ∩ Q) = _
      rw [interior_inter, a.interior_preimage_convex hcv ⟨0, ha0.symm ▸ hC0⟩, hQi]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz
    let t := ε / (‖v‖ + 1)
    have ht : 0 < t := div_pos hε (by positivity)
    have htv : t * ‖v‖ < ε := by
      change ε / (‖v‖ + 1) * ‖v‖ < ε
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hw : t • v ∈ interior (a ⁻¹' C0) := by
      apply hball
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact htv
    have hne : (interior T0).Nonempty := by
      refine ⟨t • v, ?_⟩
      change t • v ∈ interior (a ⁻¹' C0 ∩ Q)
      rw [interior_inter, hQi]
      exact ⟨hw, fun i => by simpa only [map_smul, smul_eq_mul] using mul_pos ht (hv i)⟩
    let forms : Finset (Y →ᵃ[ℝ] ℝ) :=
      Finset.univ.image (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ Y 1) ∪
        Finset.univ.image (fun i => -(cuts i).toAffineMap)
    have hforms : T0 = {w | ∀ A ∈ forms, A w ≤ 0} := by
      ext w
      simp only [T0, mem_inter_iff, mem_preimage, hrep, Q, mem_ofPred_eq, forms,
        Finset.forall_mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_sub, Pi.sub_apply,
        AffineMap.comp_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
        AffineMap.coe_neg, Pi.neg_apply, sub_nonpos, neg_nonpos]
      rfl
    have hb := isFinitePLBallPair_of_affine_halfspaces hTc forms hforms hne
    have hfront : frontier T0 = {w | w ∈ T0 ∧
        (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
      rw [frontier, hTc.isClosed.closure_eq, hTi]
      ext w
      constructor
      · rintro ⟨hwT, hn⟩
        refine ⟨hwT, ?_⟩
        by_cases hi : a w ∈ interior C0
        · obtain ⟨i, hni⟩ := not_forall.mp (fun h => hn ⟨hi, h⟩)
          exact Or.inr ⟨i, le_antisymm (not_lt.mp hni) (hwT.2 i)⟩
        · exact Or.inl ⟨hC.isClosed.closure_eq.symm ▸ hwT.1, hi⟩
      · rintro ⟨hwT, hb | ⟨i, hi⟩⟩
        · exact ⟨hwT, fun h => hb.2 h.1⟩
        · exact ⟨hwT, fun h => (lt_irrefl (0 : ℝ)) (hi ▸ h.2 i)⟩
    rw [hfront] at hb
    convert hb using 1 <;> ext w <;>
      simp only [T0, Q, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  let idx : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]
  have hidx0 (i : Fin 2) : idx i.castSucc 0 = i.rev.castSucc := by fin_cases i <;> rfl
  have hidx1 (i : Fin 2) : idx i.castSucc 1 = 2 := by fin_cases i <;> rfl
  let a (j : Fin 3) : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun k : Fin 3 =>
    if k = idx j 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else
      if k = idx j 1 then ContinuousLinearMap.snd ℝ ℝ ℝ else 0).toContinuousAffineMap
  let r (j : Fin 3) : V3 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.proj (idx j 0)).prod
      (ContinuousLinearMap.proj (idx j 1))).toContinuousAffineMap
  have hleft (j : Fin 3) : Function.LeftInverse (r j) (a j) := by
    intro w
    fin_cases j <;> simp [a, r, idx]
  have ha0 (j : Fin 3) : a j 0 = 0 := by fin_cases j <;> ext k <;> fin_cases k <;> simp [a, idx]
  have har (j : Fin 3) (x : V3) : a j (r j x) = x ↔ x j = 0 := by
    fin_cases j <;> simp [a, r, idx, funext_iff, Fin.forall_fin_succ, eq_comm]
  have hplane (j : Fin 3) (active signs : Fin 2 → Bool) :
      IsFinitePLBallPair P2
        {z | z ∈ V.space ∧ f z j = 0 ∧ ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0}
        {z | z ∈ V.space ∧ f z j = 0 ∧
          (∀ k : Fin 2, active k = true →
            if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
          (z ∈ (V.link p).space ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0)} := by
    let cuts : {k : Fin 2 // active k = true} → P2 →ₗ[ℝ] ℝ := fun k =>
      (if signs k then 1 else -1 : ℝ) •
        (if (k : Fin 2) = 0 then LinearMap.fst ℝ ℝ ℝ else LinearMap.snd ℝ ℝ ℝ)
    have hpos : ∃ v : P2, ∀ k, 0 < cuts k v := by
      refine ⟨(if signs 0 then 1 else -1, if signs 1 then 1 else -1), ?_⟩
      rintro ⟨k, hk⟩
      fin_cases k
      · cases hs : signs 0 <;> norm_num [cuts, hs]
      · cases hs : signs 1 <;> norm_num [cuts, hs]
    have hside (x : V3) : (∀ k, 0 ≤ cuts k (r j x)) ↔
        ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0 := by
      simp only [Subtype.forall]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      fin_cases k
      · cases hs : signs 0 <;> simp [cuts, r, hs]
      · cases hs : signs 1 <;> simp [cuts, r, hs]
    have hzero (x : V3) : (∃ k, cuts k (r j x) = 0) ↔
        ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0 := by
      constructor
      · rintro ⟨⟨k, hk⟩, hz⟩
        refine ⟨k, hk, ?_⟩
        fin_cases k
        · cases hs : signs 0 <;> simpa [cuts, r, hs] using hz
        · cases hs : signs 1 <;> simpa [cuts, r, hs] using hz
      · rintro ⟨k, hk, hz⟩
        refine ⟨⟨k, hk⟩, ?_⟩
        fin_cases k
        · cases hs : signs 0 <;> simpa [cuts, r, hs] using hz
        · cases hs : signs 1 <;> simpa [cuts, r, hs] using hz
    let U : Set P2 := {w | a j w ∈ C0 ∧ ∀ k, 0 ≤ cuts k w}
    let bU : Set P2 := {w | w ∈ U ∧ (a j w ∈ frontier C0 ∨ ∃ k, cuts k w = 0)}
    have huBall : IsFinitePLBallPair P2 U bU := hsection (a j) (r j) (hleft j) (ha0 j) cuts hpos
    have hUimage : a j '' U = {x | x ∈ C0 ∧ x j = 0 ∧ ∀ k : Fin 2,
        active k = true → if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hw.1, (har j _).mp (by rw [hleft j]), ?_⟩
        apply (hside _).mp
        rw [hleft j w]
        exact hw.2
      · rintro ⟨hx, hz, hs⟩
        refine ⟨r j x, ⟨?_, (hside x).mpr hs⟩, (har j x).mpr hz⟩
        rwa [(har j x).mpr hz]
    have hbUimage : a j '' bU = {x | x ∈ C0 ∧ x j = 0 ∧
        (∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0) ∧
        (x ∈ frontier C0 ∨ ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0)} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have h := hUimage.subset (mem_image_of_mem (a j) hw.1)
        refine ⟨h.1, h.2.1, h.2.2, ?_⟩
        rcases hw.2 with hc | hc
        · exact Or.inl hc
        · right
          apply (hzero _).mp
          rw [hleft j w]
          exact hc
      · rintro ⟨hx, hz, hs, hb⟩
        refine ⟨r j x, ⟨⟨?_, (hside x).mpr hs⟩, ?_⟩, (har j x).mpr hz⟩
        · rwa [(har j x).mpr hz]
        · rw [(har j x).mpr hz]
          exact hb.imp id (hzero x).mpr
    have hb := (huBall.affine_image (a j) (hleft j).injective.injOn).image_of_subset hq
      (by rintro _ ⟨w, hw, rfl⟩; exact hw.1) hqi
    rw [hUimage, hbUimage] at hb
    have hbdy := himage
      (fun x => x j = 0 ∧ ∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0)
      (fun z => f z j = 0 ∧ ∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0)
      (fun x hx => (hqzero x hx j).and (forall_congr' fun k =>
        forall_congr' fun (_ : active k = true) => hqside x hx (idx j k) (signs k)))
    have hrim := himage
      (fun x => x j = 0 ∧ (∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0) ∧
        (x ∈ frontier C0 ∨ ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0))
      (fun z => f z j = 0 ∧ (∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
        (z ∈ (V.link p).space ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0))
      (fun x hx => (hqzero x hx j).and
        ((forall_congr' fun k => forall_congr' fun (_ : active k = true) =>
          hqside x hx (idx j k) (signs k)).and
          ((hqfront x hx).or (exists_congr fun k =>
            and_congr_right' (hqzero x hx (idx j k))))))
    simpa only [hbdy, hrim] using hb
  let ax : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
    if j = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  let az : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
  have haxleft : Function.LeftInverse az ax := by intro t; simp [ax, az]
  have hax0 : ax 0 = 0 := by ext j; fin_cases j <;> simp [ax]
  have hax (x : V3) : ax (az x) = x ↔ x 0 = 0 ∧ x 1 = 0 := by
    simp [ax, az, funext_iff, Fin.forall_fin_succ, eq_comm]
  let axisCuts : {k : Unit // endpoint = true} → ℝ →ₗ[ℝ] ℝ := fun _ => LinearMap.id
  have haxpos : ∃ t : ℝ, ∀ k : {k : Unit // endpoint = true}, 0 < axisCuts k t :=
    ⟨1, fun _ => zero_lt_one⟩
  have haxisBall := hsection ax az haxleft hax0 axisCuts haxpos
  let U : Set ℝ := {t | ax t ∈ C0 ∧ (endpoint = true → 0 ≤ t)}
  let bU : Set ℝ := {t | t ∈ U ∧ (ax t ∈ frontier C0 ∨ endpoint = true ∧ t = 0)}
  have haxisCond (t : ℝ) : (∀ k, 0 ≤ axisCuts k t) ↔ (endpoint = true → 0 ≤ t) :=
    ⟨fun h he => h ⟨(), he⟩, fun h k => h k.property⟩
  have haxisZero (t : ℝ) : (∃ k, axisCuts k t = 0) ↔ endpoint = true ∧ t = 0 :=
    ⟨fun ⟨k, hk⟩ => ⟨k.property, hk⟩, fun ⟨he, ht⟩ => ⟨⟨(), he⟩, ht⟩⟩
  have huBall : IsFinitePLBallPair ℝ U bU := by
    convert haxisBall using 1 <;> ext t <;>
      simp only [U, bU, mem_ofPred_eq, haxisCond, haxisZero]
  have hAU : ax '' U = {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2)} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hz := (hax (ax t)).mp (by rw [haxleft])
      exact ⟨ht.1, hz.1, hz.2, by simpa [ax] using ht.2⟩
    · rintro ⟨hx, hz0, hz1, hp⟩
      refine ⟨az x, ⟨?_, hp⟩, (hax x).mpr ⟨hz0, hz1⟩⟩
      rwa [(hax x).mpr ⟨hz0, hz1⟩]
  have hAbU : ax '' bU = {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2) ∧ (x ∈ frontier C0 ∨ endpoint = true ∧ x 2 = 0)} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h := hAU.subset (mem_image_of_mem ax ht.1)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by simpa [ax] using ht.2⟩
    · rintro ⟨hx, hz0, hz1, hp, hb⟩
      refine ⟨az x, ⟨⟨?_, hp⟩, ?_⟩, (hax x).mpr ⟨hz0, hz1⟩⟩
      · rwa [(hax x).mpr ⟨hz0, hz1⟩]
      · rwa [(hax x).mpr ⟨hz0, hz1⟩]
  have haxisImage := (huBall.affine_image ax haxleft.injective.injOn).image_of_subset hq
    (by rintro _ ⟨t, ht, rfl⟩; exact ht.1) hqi
  rw [hAU, hAbU] at haxisImage
  have hZimage : q '' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2)} = Z := by
    rw [himage _ (fun z => f z 0 = 0 ∧ f z 1 = 0 ∧ (endpoint = true → 0 ≤ f z 2))
      (fun x hx => (hqzero x hx 0).and ((hqzero x hx 1).and
        (forall_congr' fun (_ : endpoint = true) => hqpos x hx 2)))]
    ext z
    by_cases hz : z ∈ V.space
    · simp only [mem_ofPred_eq, Z, mem_inter_iff, hz, true_and, harcf z hz]
      exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
    · simp [hz, Z]
  have hbZimage : q '' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2) ∧ (x ∈ frontier C0 ∨ endpoint = true ∧ x 2 = 0)} = bZ := by
    rw [himage _ (fun z => f z 0 = 0 ∧ f z 1 = 0 ∧
      (endpoint = true → 0 ≤ f z 2) ∧
      (z ∈ (V.link p).space ∨ endpoint = true ∧ f z 2 = 0))
      (fun x hx => (hqzero x hx 0).and ((hqzero x hx 1).and
        ((forall_congr' fun (_ : endpoint = true) => hqpos x hx 2).and
          ((hqfront x hx).or (and_congr_right' (hqzero x hx 2))))))]
    ext z
    by_cases hz : z ∈ V.space
    · simp only [bZ, Z, mem_ofPred_eq, mem_inter_iff, hz, true_and, harcf z hz,
        (hregions z hz).2]
      exact ⟨fun h => ⟨⟨h.2.2.1, h.1, h.2.1⟩, h.2.2.2⟩,
        fun h => ⟨h.1.2.1, h.1.2.2, h.1.1, h.2⟩⟩
    · simp [hz, bZ, Z]
  have hZ : IsFinitePLBallPair ℝ Z bZ := by simpa only [hZimage, hbZimage] using haxisImage
  refine ⟨hZ, ?_, ?_⟩
  · intro i sign
    let F : Set E := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let O : Set E := {z | z ∈ F ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
    have hb := hplane i.castSucc ![true, endpoint] ![sign, true]
    have hcond (z : E) : (∀ k : Fin 2,
        (![true, endpoint] : Fin 2 → Bool) k = true →
          if (![sign, true] : Fin 2 → Bool) k then 0 ≤ f z (idx i.castSucc k)
          else f z (idx i.castSucc k) ≤ 0) ↔
        (if sign then 0 ≤ f z i.rev.castSucc else f z i.rev.castSucc ≤ 0) ∧
          (endpoint = true → 0 ≤ f z 2) := by
      simp [Fin.forall_fin_two, hidx0, hidx1]
    have hzeros (z : E) : (∃ k : Fin 2,
        (![true, endpoint] : Fin 2 → Bool) k = true ∧ f z (idx i.castSucc k) = 0) ↔
        f z i.rev.castSucc = 0 ∨ endpoint = true ∧ f z 2 = 0 := by
      simp [Fin.exists_fin_two, hidx0, hidx1]
    have hbody : {z | z ∈ V.space ∧ f z i.castSucc = 0 ∧ ∀ k : Fin 2,
        (![true, endpoint] : Fin 2 → Bool) k = true →
          if (![sign, true] : Fin 2 → Bool) k then 0 ≤ f z (idx i.castSucc k)
          else f z (idx i.castSucc k) ≤ 0} = F := by
      ext z
      by_cases hz : z ∈ V.space
      · simp only [F, hDspace, mem_ofPred_eq, mem_inter_iff, hz, true_and,
          (hregions z hz).1, hsheetf i z hz, hcond, ← hcoord z i.rev]
        exact ⟨fun h => ⟨h.2.2, ⟨h.2.2, h.1⟩, h.2.1⟩,
          fun h => ⟨h.2.1.2, h.2.2, h.1⟩⟩
      · simp [F, hDspace, hz]
    have hZF : Z ⊆ F := by
      intro z hz
      obtain ⟨hr, hz0, hz1⟩ := (harcf z hz.1).mp hz.2
      refine ⟨hDspace.symm.subset ⟨hz.1, (hregions z hz.1).1.mpr hr⟩,
        (hsheetf i z hz.1).mpr ⟨hr, ?_⟩, ?_⟩
      · fin_cases i <;> assumption
      · have ho : B (g z) i.rev.castSucc = 0 := by
          rw [← hcoord z i.rev]
          fin_cases i <;> assumption
        cases sign <;> simp [ho]
    have hrim : {z | z ∈ V.space ∧ f z i.castSucc = 0 ∧
        (∀ k : Fin 2, (![true, endpoint] : Fin 2 → Bool) k = true →
          if (![sign, true] : Fin 2 → Bool) k then 0 ≤ f z (idx i.castSucc k)
          else f z (idx i.castSucc k) ≤ 0) ∧
        (z ∈ (V.link p).space ∨ ∃ k : Fin 2,
          (![true, endpoint] : Fin 2 → Bool) k = true ∧ f z (idx i.castSucc k) = 0)} = Z ∪ O := by
      ext z
      constructor
      · rintro ⟨hz, hi, hc, hb⟩
        have hzF := hbody.subset ⟨hz, hi, hc⟩
        rcases hb with hL | hzero
        · exact Or.inr ⟨hzF, Or.inl hL⟩
        rcases (hzeros z).mp hzero with ho | hFr
        · apply Or.inl
          refine ⟨hz, (harcf z hz).mpr ⟨((hcond z).mp hc).2, ?_⟩⟩
          fin_cases i
          · exact ⟨hi, ho⟩
          · exact ⟨ho, hi⟩
        · exact Or.inr ⟨hzF, Or.inr ((hregions z hz).2.mpr hFr)⟩
      · rintro (hzZ | hzO)
        · obtain ⟨hz, hi, hc⟩ := hbody.symm.subset (hZF hzZ)
          have hza := (harcf z hz).mp hzZ.2
          refine ⟨hz, hi, hc, Or.inr ((hzeros z).mpr (Or.inl ?_))⟩
          fin_cases i
          · exact hza.2.2
          · exact hza.2.1
        · obtain ⟨hz, hi, hc⟩ := hbody.symm.subset hzO.1
          refine ⟨hz, hi, hc, ?_⟩
          rcases hzO.2 with hL | hFr
          · exact Or.inl hL
          · exact Or.inr ((hzeros z).mpr (Or.inr ((hregions z hz).2.mp hFr)))
    have hF : IsFinitePLBallPair P2 F (Z ∪ O) := by simpa only [hbody, hrim] using hb
    have hZO : Z ∩ O = bZ := by
      ext z
      change (z ∈ Z ∧ z ∈ F ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)) ↔ _
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hZF h.1, h.2⟩⟩
    obtain ⟨x, y, hxy, hbpair⟩ := hZ.exists_boundary_eq_pair
    obtain ⟨O', hO', hwhole, hinter⟩ := hF.exists_boundary_arc_complement
      (hbpair ▸ hZ) subset_union_left hxy
    have hOeq : O' = O := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzZ : z ∈ Z
        · exact (hZO.symm.subset (hbpair.symm.subset (hinter.subset ⟨hzZ, hz⟩))).2
        · exact (hwhole.subset (Or.inr hz)).resolve_left hzZ
      · intro z hz
        by_cases hzZ : z ∈ Z
        · exact hO'.1 (hbpair.subset (hZO.subset ⟨hzZ, hz⟩))
        · exact (hwhole.symm.subset (Or.inr hz)).resolve_left hzZ
    exact ⟨hF, by simpa only [hOeq, ← hbpair] using hO'⟩
  · intro hpF signs
    have hep : endpoint = true := by simp [endpoint, hpF]
    have hb := hplane 2 ![true, true] signs
    let F : Set E := {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    have hbody : {z | z ∈ V.space ∧ f z 2 = 0 ∧ ∀ k : Fin 2,
        (![true, true] : Fin 2 → Bool) k = true →
          if signs k then 0 ≤ f z (idx 2 k) else f z (idx 2 k) ≤ 0} = F := by
      ext z
      by_cases hz : z ∈ V.space
      · simp only [F, mem_ofPred_eq, hz, true_and, (hregions z hz).2, hep]
        simp [idx, Fin.forall_fin_two, hcoord0, hcoord1]
      · simp [F, hz]
    have hrim : {z | z ∈ V.space ∧ f z 2 = 0 ∧
        (∀ k : Fin 2, (![true, true] : Fin 2 → Bool) k = true →
          if signs k then 0 ≤ f z (idx 2 k) else f z (idx 2 k) ≤ 0) ∧
        (z ∈ (V.link p).space ∨ ∃ k : Fin 2,
          (![true, true] : Fin 2 → Bool) k = true ∧ f z (idx 2 k) = 0)} =
        {z | z ∈ F ∧ (z ∈ (V.link p).space ∨
          z ∈ (M (sheet 0)).space ∨ z ∈ (M (sheet 1)).space)} := by
      ext z
      constructor
      · rintro ⟨hz, hz2, hc, hL | ⟨k, _, hk⟩⟩
        · exact ⟨hbody.subset ⟨hz, hz2, hc⟩, Or.inl hL⟩
        · refine ⟨hbody.subset ⟨hz, hz2, hc⟩, Or.inr ?_⟩
          have hr : endpoint = true → 0 ≤ f z 2 := fun _ => hz2.symm ▸ le_rfl
          fin_cases k
          · exact Or.inl ((hsheetf 0 z hz).mpr ⟨hr, hk⟩)
          · exact Or.inr ((hsheetf 1 z hz).mpr ⟨hr, hk⟩)
      · rintro ⟨hzF, hb⟩
        obtain ⟨hz, hz2, hc⟩ := hbody.symm.subset hzF
        refine ⟨hz, hz2, hc, ?_⟩
        rcases hb with hL | hS0 | hS1
        · exact Or.inl hL
        · exact Or.inr ⟨0, rfl, ((hsheetf 0 z hz).mp hS0).2⟩
        · exact Or.inr ⟨1, rfl, ((hsheetf 1 z hz).mp hS1).2⟩
    simpa only [hbody, hrim] using hb

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalVertexCoordinateSectors
section
set_option maxHeartbeats 1200000
/-!
# Sector balls in the fixed original vertex chart

Cut the same original vertex dual by its first two coordinate planes.
Translation only in the longitudinal coordinate centers the chart and
preserves all four literal signed sectors and their marked boundaries.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
theorem isFinitePLBallPair_original_vertex_coordinate_sector
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {C : Set X}
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (v : E) (hvK : v ∈ K.vertices) (hvC : (g v : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (hvzero : ∀ i : Fin 2, B (g v) i.castSucc = 0) (signs : Fin 2 → Bool) :
    let V := K.barycentricDualBlock {v}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    IsFinitePLBallPair V3 (V.space ∩ cuts)
      {z | z ∈ V.space ∧ z ∈ cuts ∧
        (z ∈ (V.link v).space ∨ ∃ i : Fin 2, B (g z) i.castSucc = 0)} := by
  classical
  let V := K.barycentricDualBlock {v}
  let J := K.barycentricSubdivision
  have hJs : J.space = K.space := K.barycentricSubdivision_isSubdivision.space_eq
  let H' : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) := hg ⟨z, hJs.subset z.property⟩
  have hvJ : v ∈ J.vertices := K.barycentricSubdivision_isSubdivision.vertices_subset hvK
  have hVeq : V = J.closedStar v := K.barycentricDualBlock_singleton_eq_closedStar hvK
  have hcontain : ∀ s ∈ V.faces, ∃ t ∈ (K.closedStar v).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.exists_original_star_face_of_vertex_dual_face hvK hs
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := hcontain s hs
    exact hsource ((K.closedStar v).convexHull_subset_space ht (hst hzs))
  have hvV : v ∈ V.vertices := by
    rw [hVeq]
    change {v} ∈ J.faces ∧ insert v {v} ∈ J.faces
    exact ⟨hvJ, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
      using (show {v} ∈ J.faces from hvJ)⟩
  have hVself : V.closedStar v = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert v s ∈ J.faces) ∧
      insert v s ∈ J.faces ∧ insert v (insert v s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert v s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hnb := J.exists_original_open_neighborhood_inside_closedStar
    K.barycentricSubdivision_finite H' g hg' hvJ hvC B (hVeq ▸ hVB)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  let f : E → V3 := fun z => B (g z) - B (g v)
  let shift : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.id ℝ V3 - ContinuousAffineMap.const ℝ V3 (B (g v))
  have hf : V.AffineOnFaces f := (hface.of_face_containment hcontain).postcomp shift
  have hfi : InjOn f V.space := by
    intro x hx y hy hxy
    exact hinj hx hy (sub_left_inj.mp hxy)
  have hfp : f v = 0 := sub_self _
  have hfint : (0 : V3) ∈ interior (f '' V.space) := by
    have himage : f '' V.space = (Homeomorph.subRight (B (g v))) ''
        ((fun z => B (g z)) '' V.space) := by rw [image_image]; rfl
    rw [himage, ← Homeomorph.image_interior]
    exact ⟨B (g v), hint, sub_self _⟩
  have hcoord (z : E) (i : Fin 2) : f z i.castSucc = B (g z) i.castSucc := by
    simp only [f, Pi.sub_apply, hvzero i, sub_zero]
  let cuts : Fin 2 → V3 →ₗ[ℝ] ℝ := fun i =>
    if signs i then LinearMap.proj i.castSucc else -(LinearMap.proj i.castSucc)
  have hpositive : ∃ w : V3, ∀ i, 0 < cuts i w := by
    refine ⟨![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 0], ?_⟩
    intro i
    fin_cases i
    · cases hs : signs 0 <;> norm_num [cuts, hs]
    · cases hs : signs 1 <;> norm_num [cuts, hs]
  have hcutmem (z : E) : (∀ i, 0 ≤ cuts i (f z)) ↔ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0 := by
    apply forall_congr'
    intro i
    cases hi : signs i <;> simp only [cuts, hi, Bool.false_eq_true, ↓reduceIte,
      LinearMap.neg_apply, LinearMap.proj_apply, hcoord, neg_nonneg]
  have hcutzero (z : E) : (∃ i, cuts i (f z) = 0) ↔
      ∃ i : Fin 2, B (g z) i.castSucc = 0 := by
    apply exists_congr
    intro i
    cases hi : signs i <;> simp only [cuts, hi, Bool.false_eq_true, ↓reduceIte,
      LinearMap.neg_apply, LinearMap.proj_apply, hcoord, neg_eq_zero]
  have hball := hf.isFinitePLBallPair_conical_halfspaces (K.barycentricDualBlock_finite {v})
    hfi hvV hVself hfp hfint (ContinuousLinearEquiv.refl ℝ V3) cuts hpositive
  simpa only [hcutmem, hcutzero, mem_setOf_eq] using hball

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalInteriorVertexRegion
section
set_option maxHeartbeats 1200000
/-!
# Original interior vertex blocks stay inside the region

A vertex dual missing the old frontier is connected. Since its center
lies in the region interior, the entire block does too. Consequently
the region dual is literally the whole vertex dual, with unchanged
sheet coordinates. This is the interior carrier identification in
Dehn039d.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
theorem original_interior_vertex_region_eq
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (hvFr : (g v : X) ∉ frontier R) :
    ((M reg).barycentricDualBlock {(v : E)}).space =
        (K.barycentricDualBlock {(v : E)}).space ∧
      Disjoint (K.barycentricDualBlock {(v : E)}).space (M fr).space ∧
      ∀ z ∈ (K.barycentricDualBlock {(v : E)}).space, (g z : X) ∈ interior R := by
  classical
  let V := K.barycentricDualBlock {(v : E)}
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hvA : (g v : X) ∈ A := (harc v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hball := isFinitePLBallPair_original_interior_vertex_dual K H g hg
    hvK (hAC hvA) B hsource hface
  have hvnot : (v : E) ∉ (M fr).vertices := fun h => hvFr
    ((hfr v (K.vertices_subset_space hvK)).mp ((M fr).vertices_subset_space h))
  have hfoot : V.space ∩ (M fr).space = ∅ := by
    rw [K.barycentricDualBlock_space_inter_subcomplex (M fr) (hMK fr) {(v : E)}]
    exact (M fr).barycentricDualBlock_space_eq_empty_of_not_face
      (Finset.singleton_nonempty (v : E)) hvnot
  have hconn := hball.isConnected.isPreconnected.image (fun z => (g z : X))
    (hgPL.continuousOn.mono hVK)
  have havoid : Disjoint (frontier (interior R)) ((fun z => (g z : X)) '' V.space) := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨w, hw, rfl⟩
    exact (hfoot.subset ⟨hw, (hfr w (hVK hw)).mpr (frontier_interior_subset hz)⟩).elim
  have hvR : (g v : X) ∈ interior R := by
    by_contra hn
    exact hvFr ⟨subset_closure (hAR hvA), hn⟩
  have hvV : (v : E) ∈ V.space := by
    rw [show V = K.barycentricSubdivision.closedStar v from
      K.barycentricDualBlock_singleton_eq_closedStar hvK]
    apply (K.barycentricSubdivision.closedStar v).vertices_subset_space
    change {(v : E)} ∈ K.barycentricSubdivision.faces ∧
      insert (v : E) {(v : E)} ∈ K.barycentricSubdivision.faces
    have hvJs : {(v : E)} ∈ K.barycentricSubdivision.faces :=
      K.barycentricSubdivision_isSubdivision.vertices_subset hvK
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self] using hvJs
  have hinside (z : E) (hz : z ∈ V.space) : (g z : X) ∈ interior R :=
    hconn.m76_subset_of_disjoint_frontier isOpen_interior havoid
      ⟨g v, mem_image_of_mem _ hvV, hvR⟩ (mem_image_of_mem _ hz)
  refine ⟨?_, Set.disjoint_iff_inter_eq_empty.mpr hfoot, hinside⟩
  rw [← K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(v : E)}]
  exact inter_eq_left.mpr (fun z hz => (hreg z (hVK hz)).mpr (interior_subset (hinside z hz)))

open Classical in
/-- The actual interior region sector, with precisely its link and sheet
traces as boundary, is a finite PL three-ball in the same vertex chart. -/
theorem isFinitePLBallPair_original_interior_sector
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hvFr : (g v : X) ∉ frontier R) (signs : Fin 2 → Bool) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    IsFinitePLBallPair V3 (D.space ∩ cuts)
      {z | z ∈ D.space ∧ z ∈ cuts ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
  classical
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  obtain ⟨hD, hmiss, hinside⟩ := original_interior_vertex_region_eq hAC hAR K H g hg hgPL
    M hMK reg fr arc hreg hfr harc v B hsource hface hvFr
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hvstar : (v : E) ∈ (K.closedStar v).space := by
    apply (K.closedStar v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.exists_original_star_face_of_vertex_dual_face hvK ht
    exact hsource ((K.closedStar v).convexHull_subset_space hu (htu hzt))
  have hvA : (g v : X) ∈ A := (harc v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hvzero (i : Fin 2) : B (g v) i.castSucc = 0 := by
    have hz := ((haxis (g v) (hsource hvstar)).mp hvA).2
    fin_cases i
    · exact hz.1
    · exact hz.2
  have hcoord (z : E) (hz : z ∈ V.space) (i : Fin 2) :
      z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0 := by
    rw [hsheet i z (hVK hz), hsheets i (g z) (hVB hz)]
    exact and_iff_right (interior_subset (hinside z hz))
  have hball := isFinitePLBallPair_original_vertex_coordinate_sector K H g hg v hvK
    (hAC hvA) B hsource hface hvzero signs
  dsimp only at hball ⊢
  rw [hD]
  convert hball using 1
  ext z
  constructor
  · rintro ⟨hz, hc, hl | hf | ⟨i, hi⟩⟩
    · exact ⟨hz, hc, Or.inl hl⟩
    · exact (Set.disjoint_left.mp hmiss hz hf).elim
    · exact ⟨hz, hc, Or.inr ⟨i, (hcoord z hz i).mp hi⟩⟩
  · rintro ⟨hz, hc, hl | ⟨i, hi⟩⟩
    · exact ⟨hz, hc, Or.inl hl⟩
    · exact ⟨hz, hc, Or.inr (Or.inr ⟨i, (hcoord z hz i).mpr hi⟩)⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.Mathlib.EmbeddedStarEdgeLink
section
set_option maxHeartbeats 1200000
/-!
# Actual polygon edge links from one embedded star

The complete containing star has an actual three-dimensional image.
Its full polygon link pulls back by the proved finite PL carrier
inverse to the unchanged original face link. See Hudson1969,
pp.15--17, 58--63 and rigidity020, sections2--3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An actual embedded containing star produces a simple polygon
with boundary exactly the whole original edge link. Only the chart
target has dimension three. See rigidity020, sections2--3. -/
theorem exists_polygon_faceLink_of_embedded_star
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h3 : Module.finrank ℝ F = 3) {s : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = 2) {p : E} (hps : p ∈ s)
    (f : E → F) (hf : (K.closedStar p).AffineOnFaces f)
    (hi : InjOn f (K.closedStar p).space)
    (hint : f p ∈ interior (f '' (K.closedStar p).space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = (K.faceLink s).space := by
  classical
  let N := K.closedStar p
  have hsN : s ∈ N.faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := hf.embeddedImage hi
  have hJ : J.faces.Finite := hf.embeddedImage_finite hi
    (hK.subset (fun _ ht => ht.1))
  have hsJ : s.image f ∈ J.faces :=
    (hf.image_mem_embeddedImage_iff hi (N.subset_space hsN)).mpr hsN
  have hcardJ : (s.image f).card = 2 :=
    (Finset.card_image_iff.mpr (hi.mono (N.subset_space hsN))).trans hscard
  have hintJ : f p ∈ interior J.space := by
    rw [hf.embeddedImage_space hi]
    exact hint
  obtain ⟨n, P, hPi, hP, hPs⟩ := J.exists_polygon_faceLink_of_interior_edge
    hJ h3 hsJ hcardJ
    ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  let q := Function.invFunOn f N.space
  have hq : FinitePiecewiseAffineOn q J.space :=
    (hf.invFunOn_embeddedImage hi).finitePiecewiseAffineOn hJ
  have hqi : InjOn q J.space := by
    change InjOn (Function.invFunOn f N.space) J.space
    rw [hf.embeddedImage_space hi]
    exact Function.invFunOn_injOn_image f N.space
  have hPsub : P.boundary ℝ ⊆ J.space := by
    rw [hPs]
    exact space_subset_of_le (show J.faceLink (s.image f) ≤ J from fun _ ht => ht.1)
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := P.exists_polygon_finitePL_image
    hP hPi hq hPsub (hqi.mono hPsub)
  have hlinkN : (N.faceLink s).space ⊆ N.space :=
    space_subset_of_le (show N.faceLink s ≤ N from fun _ ht => ht.1)
  have hNl : N.faceLink s = K.faceLink s := by
    change (K.closedStar p).faceLink s = K.faceLink s
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.singleton_subset_iff.mpr hps)
  refine ⟨m, Q, hQi, hQ, ?_⟩
  rw [hQb, hPs, (hf.embeddedImage_faceLink_carrier_vertices hi hsN).1]
  change Function.invFunOn f N.space '' (f '' (N.faceLink s).space) = _
  rw [hi.invFunOn_image hlinkN, hNl]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.Mathlib.PolygonLinkDualDisk
section
set_option maxHeartbeats 1200000
/-!
# The whole dual disk from its actual polygon face link

The proved finite PL link homeomorphism transports the entire polygon
to the centroid link. Its closed star is the whole original dual block,
so the polygon cone gives the exact ball pair. See Hudson1969,
pp.58--63 and rigidity020, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- A polygon equal to the entire original face link gives the
whole original dual disk with exactly its centroid link as rim.
The graph ambient dimension is unrestricted. See rigidity020, section4. -/
theorem isFinitePLBallPair_dualBlock_of_polygon_faceLink
    {s : Finset E} (hs : s ∈ K.faces) {n : ℕ} (P : Polygon E (n + 3))
    (hPi : Function.Injective P) (hP : P.HasSimplicialEdges)
    (hPs : P.boundary ℝ = (K.faceLink s).space) :
    IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock s).space
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
  obtain ⟨_, e, ⟨g, hg, heg⟩, _, _⟩ := K.exists_finitePL_barycentricDualLink hs
  have hginj : InjOn g (K.faceLink s).space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [heg] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have hgs : g '' (K.faceLink s).space =
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← heg ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← heg, e.apply_symm_apply]
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := P.exists_polygon_finitePL_image hP hPi hg
    hPs.subset (hginj.mono hPs.subset)
  have hQs : Q.boundary ℝ =
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
    rw [hQb, hPs, hgs]
  have hball := (K.barycentricDualBlock s).isFinitePLBallPair_closedStar_of_polygon_link
    (K.barycentricDualBlock_finite s) (K.faceCentroid_mem_barycentricDualBlock_vertices hs)
    Q hQ hQi hQs
  simpa only [K.barycentricDualBlock_closedStar_faceCentroid hs] using hball

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.OriginalInteriorEdgeDual
section
set_option maxHeartbeats 1200000
/-!
# Actual joint disks from original interior edge endpoints

An original interior endpoint gives a genuine open neighborhood in
the containing star's three-dimensional chart image. Its full original
edge link is therefore a polygon, producing the literal dual disk
with its entire centroid link as rim. See Wall013, section 4,
Hudson 1969, pp. 8--10, 58--63.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- An actual edge with an original interior endpoint and a chart
on that endpoint's entire star has its literal barycentric dual
disk with the whole centroid link as rim. Only the actual chart
target has dimension three. See Wall013, section 4. -/
theorem isFinitePLBallPair_original_interior_edge_dual
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 2)
    {p : E} (hps : p ∈ s) (hpR : (g p : X) ∈ interior R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z))) :
    IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock s).space
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
  have hp : p ∈ K.vertices := K.face_subset_vertices hs hps
  obtain ⟨hi, _, hint⟩ := K.exists_original_open_neighborhood_inside_closedStar
    (Set.toFinite K.faces) H g hg hp hpR B hsource
  obtain ⟨n, P, hPi, hP, hPs⟩ := K.exists_polygon_faceLink_of_embedded_star
    (Set.toFinite K.faces) (F := V3) (by simp) hs hcard hps
    (fun z => B (g z)) hface hi hint
  exact K.isFinitePLBallPair_dualBlock_of_polygon_faceLink hs P hPi hP hPs

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.Mathlib.FiniteSubcomplexContact
section
set_option maxHeartbeats 1200000
/-!
# Finite contacts of original subcomplexes are actual vertices

The simplicial intersection law places a contact point in the hull
of the shared face. If the whole carrier intersection is finite,
that convex hull is a singleton. This recognizes the original arc
endpoints from its exact contact with the old frontier in Wall013,
section 3, without changing the triangulation.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- Every point of a finite carrier intersection of two subcomplexes
is an actual vertex of both. The argument uses the whole original
intersection and simplicial face law. See Wall013, section 3, and
Hudson 1969, pp. 9--10. -/
theorem mem_vertices_of_finite_subcomplex_intersection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K A B : SimplicialComplex ℝ E} (hAK : A ≤ K) (hBK : B ≤ K)
    (hfinite : (A.space ∩ B.space).Finite) {x : E}
    (hxA : x ∈ A.space) (hxB : x ∈ B.space) :
    x ∈ A.vertices ∧ x ∈ B.vertices := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxA
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxB
  have hxu : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      K.inter_subset_convexHull (hAK hs) (hBK ht) ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxu⟩)
  have huA : s ∩ t ∈ A.faces := A.down_closed hs Finset.inter_subset_left hne
  have huB : s ∩ t ∈ B.faces := B.down_closed ht Finset.inter_subset_right hne
  have hsmall : MapsTo id (convexHull ℝ ((s ∩ t : Finset E) : Set E))
      (A.space ∩ B.space) :=
    fun _ hy => ⟨A.convexHull_subset_space huA hy, B.convexHull_subset_space huB hy⟩
  have heq : s ∩ t = {x} := by
    apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    refine ⟨hne, ?_⟩
    intro y hy
    exact (convex_convexHull ℝ ((s ∩ t : Finset E) : Set E)).isPreconnected.constant_of_mapsTo
      hfinite.isDiscrete continuousOn_id hsmall (subset_convexHull ℝ _ hy) hxu
  constructor
  · change {x} ∈ A.faces
    rwa [heq] at huA
  · change {x} ∈ B.faces
    rwa [heq] at huB

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.Mathlib.FiniteContactEdgeVertex
section
set_option maxHeartbeats 1200000
/-!
# Actual arc edges have a vertex outside the whole boundary

A shared two-vertex face would place a nonconstant convex segment
inside the finite complete carrier intersection. Fullness therefore
forces every actual arc edge to have a vertex outside the retained
boundary subcomplex. See Wall013, sections 3--4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- Finite complete carrier contact and fullness of the boundary
subcomplex produce an actual edge vertex outside that boundary.
No separate interior-endpoint supplier is required in the arc-chain
application. See Wall013, sections 3--4, Hudson pp. 8--10. -/
theorem exists_edge_vertex_outside_of_finite_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K A D : SimplicialComplex ℝ E} (hAK : A ≤ K)
    (hfull : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ D.vertices) → t ∈ D.faces)
    (hfinite : (A.space ∩ D.space).Finite)
    {s : Finset E} (hs : s ∈ A.faces) (hcard : s.card = 2) :
    ∃ p ∈ s, p ∉ D.vertices := by
  classical
  by_contra h
  have hall : ∀ p ∈ s, p ∈ D.vertices := by
    intro p hp
    by_contra hpD
    exact h ⟨p, hp, hpD⟩
  have hsD : s ∈ D.faces := hfull s (hAK hs) hall
  have hsmall : MapsTo id (convexHull ℝ (s : Set E)) (A.space ∩ D.space) :=
    fun _ hx => ⟨A.convexHull_subset_space hs hx, D.convexHull_subset_space hsD hx⟩
  have hle : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (convex_convexHull ℝ (s : Set E)).isPreconnected.constant_of_mapsTo
      hfinite.isDiscrete continuousOn_id hsmall
      (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
  omega

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Regions.Mathlib.ArcDualBoundaryAvoidance
section
set_option maxHeartbeats 1200000
/-!
# Actual arc joints avoid the whole old-frontier carrier

Fullness and finite complete contact force an original edge vertex
outside the retained boundary. The edge is therefore not a boundary
face, and the exact dual/subcomplex intersection is empty. Both whole
endpoint feet are subsets of that same boundary carrier.
See Wall013, section 4, Hudson 1969, pp. 8--10, 58--63.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- Every actual arc-edge dual misses the entire retained boundary
carrier. Its actual outside-boundary vertex is also returned for
the original interior-point and joint-disk construction. This proves
avoidance of both whole endpoint feet. See Wall013, section 4. -/
theorem arc_edge_dual_disjoint_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (hfull : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ D.vertices) → t ∈ D.faces)
    (hfinite : (A.space ∩ D.space).Finite)
    {s : Finset E} (hs : s ∈ A.faces) (hcard : s.card = 2) :
    Disjoint (K.barycentricDualBlock s).space D.space ∧ ∃ p ∈ s, p ∉ D.vertices := by
  classical
  let : Fintype D.faces := ((Set.toFinite K.faces).subset (fun _ hs => hDK hs)).fintype
  obtain ⟨p, hps, hpD⟩ :=
    exists_edge_vertex_outside_of_finite_contact hAK hfull hfinite hs hcard
  have hsD : s ∉ D.faces := fun h => hpD (D.face_subset_vertices h hps)
  refine ⟨?_, p, hps, hpD⟩
  rw [disjoint_iff_inter_eq_empty, K.barycentricDualBlock_space_inter_subcomplex D hDK]
  exact D.barycentricDualBlock_space_eq_empty_of_not_face (A.nonempty_of_mem_faces hs) hsD

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.EmbeddedStarCofaces
section
set_option maxHeartbeats 1200000
/-!
# Actual facet cofaces from one embedded vertex star

Only the containing vertex star needs a face-affine embedding with
actual target interior. The graph ambient dimension is unrestricted.
See Cairns1940, pp.804--807 and rigidity017, section2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- One actual containing vertex star determines the whole facet
link. No chart assumption is made at other vertices. See rigidity017,
section2. -/
theorem faceLink_ncard_eq_two_of_embedded_star
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ F)
    {p : E} (hps : p ∈ s) (f : E → F)
    (hf : (K.closedStar p).AffineOnFaces f)
    (hi : InjOn f (K.closedStar p).space)
    (hint : f p ∈ interior (f '' (K.closedStar p).space)) :
    (K.faceLink s).vertices.ncard = 2 := by
  classical
  let N := K.closedStar p
  have hsN : s ∈ N.faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := hf.embeddedImage hi
  have hJ : J.faces.Finite := hf.embeddedImage_finite hi
    (hK.subset (fun _ ht => ht.1))
  have hsJ : s.image f ∈ J.faces :=
    (hf.image_mem_embeddedImage_iff hi (N.subset_space hsN)).mpr hsN
  have hcardJ : (s.image f).card = Module.finrank ℝ F :=
    (Finset.card_image_iff.mpr (hi.mono (N.subset_space hsN))).trans hscard
  have hintJ : f p ∈ interior J.space := by
    rw [hf.embeddedImage_space hi]
    exact hint
  have hlink := J.faceLink_ncard_eq_two_of_hull_meets_interior hJ hsJ hcardJ
    ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hintJ⟩
  rw [hf.ncard_embeddedImage_faceLink hi hsN] at hlink
  have hNl : N.faceLink s = K.faceLink s := by
    change (K.closedStar p).faceLink s = K.faceLink s
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.singleton_subset_iff.mpr hps)
  rwa [hNl] at hlink

/-- The exact two original full cofaces, with their exhaustive
classification, are constructed from that one actual embedded star.
See rigidity017, section2. -/
theorem exists_paired_facet_of_embedded_star
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ F)
    {p : E} (hps : p ∈ s) (f : E → F)
    (hf : (K.closedStar p).AffineOnFaces f)
    (hi : InjOn f (K.closedStar p).space)
    (hint : f p ∈ interior (f '' (K.closedStar p).space)) :
    ∃ t ∈ K.faces, ∃ u ∈ K.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = Module.finrank ℝ F + 1 ∧
      u.card = Module.finrank ℝ F + 1 ∧ t ≠ u ∧
      ∀ v ∈ K.faces, s ⊆ v → v.card = Module.finrank ℝ F + 1 → v = t ∨ v = u := by
  have hlink := K.faceLink_ncard_eq_two_of_embedded_star hK hs hscard hps f hf hi hint
  have hcount : {v | v ∈ K.faces ∧ v.card = Module.finrank ℝ F + 1 ∧ s ⊆ v}.ncard = 2 := by
    rw [K.ncard_faceLink_vertices_eq_cofaces, hscard] at hlink
    exact hlink
  obtain ⟨t, u, htu, hset⟩ := ncard_eq_two.mp hcount
  have ht : t ∈ K.faces ∧ t.card = Module.finrank ℝ F + 1 ∧ s ⊆ t := by
    change t ∈ {v | v ∈ K.faces ∧ v.card = Module.finrank ℝ F + 1 ∧ s ⊆ v}
    rw [hset]
    exact Or.inl rfl
  have hu : u ∈ K.faces ∧ u.card = Module.finrank ℝ F + 1 ∧ s ⊆ u := by
    change u ∈ {v | v ∈ K.faces ∧ v.card = Module.finrank ℝ F + 1 ∧ s ⊆ v}
    rw [hset]
    exact Or.inr rfl
  refine ⟨t, ht.1, u, hu.1, ht.2.2, hu.2.2, ht.2.1, hu.2.1, htu, ?_⟩
  intro v hv hsv hvc
  have hmem : v ∈ {w | w ∈ K.faces ∧ w.card = Module.finrank ℝ F + 1 ∧ s ⊆ w} :=
    ⟨hv, hvc, hsv⟩
  rwa [hset] at hmem

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.CompleteCofaceDualBlock
section
set_option maxHeartbeats 1200000
/-!
# Complete coface restrictions preserve actual dual blocks

When a subcomplex retains every coface of the marked face, it retains
every defining centroid chain and therefore the entire geometric dual
complex. See Hudson1969, pp.8--9 and rigidity017, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Retaining all original cofaces preserves the literal geometric
dual complex, including every boundary face. See rigidity017, section3. -/
theorem barycentricDualBlock_eq_of_cofaces_in_subcomplex
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
    (hLK : L ≤ K) (s : Finset E)
    (hcofaces : ∀ t ∈ K.faces, s ⊆ t → t ∈ L.faces) :
    L.barycentricDualBlock s = K.barycentricDualBlock s := by
  classical
  apply le_antisymm (K.barycentricDualBlock_mono_of_subcomplex L hLK s)
  intro a ha
  obtain ⟨b, hb, hfaces, hchain, heq⟩ :=
    (K.barycentricSubdivision_faces_of_face_chains a).mp ha.1
  have hbf (v : Finset E) (hv : v ∈ b) : v ∈ L.faces := by
    have hcv : v.centroid ℝ id ∈ a :=
      heq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hsu, hcent⟩ := ha.2 _ hcv
    have hueq : (⟨u, hu⟩ : K.faces) = ⟨v, hfaces v hv⟩ :=
      K.faceCentroid_injective hcent
    have huv : u = v := congrArg Subtype.val hueq
    exact hcofaces v (hfaces v hv) (huv ▸ hsu)
  refine ⟨(L.barycentricSubdivision_faces_of_face_chains a).mpr
    ⟨b, hb, hbf, hchain, heq⟩, ?_⟩
  intro x hx
  obtain ⟨u, hu, hsu, hux⟩ := ha.2 x hx
  exact ⟨u, hcofaces u hu hsu, hsu, hux⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Arcs.Mathlib.EmbeddedStarDualInterval
section
set_option maxHeartbeats 1200000
/-!
# Whole facet normal intervals from actual embedded stars

The dimension bound is used only on the actual containing vertex star.
Its complete coface collection determines the original dual complex,
so the interval and its whole two-point boundary remain literal.
See Hudson1969, pp.58--63 and rigidity017, sections2--3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An actual embedded star constructs the complete original dual
interval, both coface endpoints and the exact midpoint link. Remote
faces of K have no dimension hypothesis. See rigidity017, section3. -/
theorem exists_dual_interval_of_embedded_star
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ F)
    {p : E} (hps : p ∈ s) (f : E → F)
    (hf : (K.closedStar p).AffineOnFaces f)
    (hi : InjOn f (K.closedStar p).space)
    (hint : f p ∈ interior (f '' (K.closedStar p).space)) :
    ∃ t ∈ K.faces, ∃ u ∈ K.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = Module.finrank ℝ F + 1 ∧
      u.card = Module.finrank ℝ F + 1 ∧ t ≠ u ∧
      (∀ v ∈ K.faces, s ⊆ v → v.card = Module.finrank ℝ F + 1 → v = t ∨ v = u) ∧
      IsFinitePLBallPair ℝ (K.barycentricDualBlock s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (K.barycentricDualBlock s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  have hK : K.faces.Finite := Set.toFinite _
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hcofaces⟩ :=
    K.exists_paired_facet_of_embedded_star hK hs hscard hps f hf hi hint
  let N := K.closedStar p
  have hN : N.faces.Finite := hK.subset (fun _ hv => hv.1)
  let : Fintype N.faces := hN.fintype
  have hNK : N ≤ K := fun _ hv => hv.1
  have hcomplete (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) : v ∈ N.faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have hsN : s ∈ N.faces := hcomplete s hs Subset.rfl
  have htN : t ∈ N.faces := hcomplete t ht hst
  have huN : u ∈ N.faces := hcomplete u hu hsu
  have hbound : ∀ v ∈ N.faces, v.card ≤ Module.finrank ℝ F + 1 :=
    fun _ hv => hf.face_card_le_of_injOn hi hv
  have hcofacesN : ∀ v ∈ N.faces, s ⊆ v →
      v.card = Module.finrank ℝ F + 1 → v = t ∨ v = u :=
    fun v hv => hcofaces v hv.1
  have heq : N.barycentricDualBlock s = K.barycentricDualBlock s :=
    K.barycentricDualBlock_eq_of_cofaces_in_subcomplex N hNK s hcomplete
  have hpair := N.isFinitePLBallPair_barycentricDualBlock_of_paired_facet
    hbound hsN htN huN hscard htc huc hst hsu htu hcofacesN
  have hlink := N.barycentricDualBlock_link_space_of_paired_facet
    hbound hsN htN huN hscard htc huc hst hsu hcofacesN
  rw [heq] at hpair hlink
  exact ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hcofaces, hpair.1, hpair.2, hlink⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.PairedFacetCentroidSigns
section
set_option maxHeartbeats 1200000
/-!
# Strict centroid signs of actual paired full cofaces

The two complete simplices cover a neighborhood of their common
facet. The centroid sign criterion and the strict halfspace interior
therefore force opposite signs. See Hudson 1969, pp.8--14 and M76
derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem paired_centroid_positive
    (K : SimplicialComplex ℝ E) {s t u : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ E)
    (htc : t.card = Module.finrank ℝ E + 1)
    (huc : u.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hzero : ∀ x ∈ s, A x = 0) :
    0 < A (t.centroid ℝ id) ∨ 0 < A (u.centroid ℝ id) := by
  classical
  have hside {v : Finset E} (hsv : s ⊆ v) (hvc : v.card = Module.finrank ℝ E + 1) :
      (∀ x ∈ v, A x ≤ 0) ∨ (∀ x ∈ v, 0 ≤ A x) := by
    obtain ⟨p, _, he⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hsv, by omega⟩
    by_cases hp : A p ≤ 0
    · left
      intro x hx
      rw [← he] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · exact (hzero x hx).le
    · right
      intro x hx
      rw [← he] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (lt_of_not_ge hp).le
      · exact (hzero x hx).symm.le
  by_contra hnone
  have htzero : A (t.centroid ℝ id) ≤ 0 :=
    le_of_not_gt (fun h => hnone (Or.inl h))
  have huzero : A (u.centroid ℝ id) ≤ 0 :=
    le_of_not_gt (fun h => hnone (Or.inr h))
  have htneg := t.affine_nonpos_on_hull_of_centroid (K.nonempty_of_mem_faces ht)
    A (hside hst htc) htzero
  have huneg := u.affine_nonpos_on_hull_of_centroid (K.nonempty_of_mem_faces hu)
    A (hside hsu huc) huzero
  obtain ⟨x, hxs⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  have hxzero : A x = 0 := convexHull_min hzero
    ((convex_singleton (0 : ℝ)).affine_preimage A) (intrinsicInterior_subset hxs)
  have hxint := K.mem_interior_union_of_paired_facet hsc ht hu htc huc hst hsu htu hxs
  have hsub : convexHull ℝ (t : Set E) ∪ convexHull ℝ (u : Set E) ⊆ {y | A y ≤ 0} :=
    fun y hy => hy.elim (htneg y) (huneg y)
  have hlt := interior_mono hsub hxint
  rw [A.interior_nonpos hA] at hlt
  exact (ne_of_lt hlt) hxzero

/-- A nonconstant affine functional vanishing on a paired facet
takes opposite strict signs at the two actual full-coface centroids.
No orientation or halfspace-incidence premise is supplied.
See Hudson pp.8--14 and derivation351. -/
theorem opposite_centroid_signs_of_paired_facet
    (K : SimplicialComplex ℝ E) {s t u : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ E)
    (htc : t.card = Module.finrank ℝ E + 1)
    (huc : u.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hzero : ∀ x ∈ s, A x = 0) :
    (A (t.centroid ℝ id) < 0 ∧ 0 < A (u.centroid ℝ id)) ∨
      (0 < A (t.centroid ℝ id) ∧ A (u.centroid ℝ id) < 0) := by
  have hpos := paired_centroid_positive K hs ht hu hsc htc huc hst hsu htu A hA hzero
  have hAneg : (-A).linear ≠ 0 := by simpa using hA
  have hneg := paired_centroid_positive K hs ht hu hsc htc huc hst hsu htu (-A)
    hAneg (by intro x hx; simp only [AffineMap.coe_neg, Pi.neg_apply, hzero x hx, neg_zero])
  simp only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] at hneg
  rcases hpos with htpos | hupos <;> rcases hneg with htneg | huneg
  · exact (not_lt_of_ge htneg.le htpos).elim
  · exact Or.inr ⟨htpos, huneg⟩
  · exact Or.inl ⟨htneg, hupos⟩
  · exact (not_lt_of_ge huneg.le hupos).elim

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.PairedFacetChartSigns
section
set_option maxHeartbeats 1200000
/-!
# Opposite coface centroids in the same retained affine chart

Face-affine injection preserves the whole geometric paired facet.
Its original centroid values are the image-simplex centroids, so
the actual chart coordinate gives the required strict rim witnesses.
See Hudson 1969, pp.12--19 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E} {f : E → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem image_centroid_eq (hf : K.AffineOnFaces f) (hi : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    letI := Classical.decEq F
    (s.image f).centroid ℝ id = f (s.centroid ℝ id) := by
  classical
  have hverts : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y :=
    fun x hx y hy hxy => hi (K.subset_space hs hx) (K.subset_space hs hy) hxy
  have himage : s.centroid ℝ f = (s.image f).centroid ℝ id :=
    s.centroid_eq_of_inj_on_of_image_eq ℝ (s.image f) hverts
      (fun _ _ _ _ h => h) (by simp)
  obtain ⟨A, hA⟩ := hf s hs
  have hsum := s.sum_centroidWeights_eq_one_of_nonempty ℝ (K.nonempty_of_mem_faces hs)
  rw [← himage, hA (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))]
  rw [Finset.centroid_def, Finset.centroid_def]
  change s.affineCombination ℝ f (s.centroidWeights ℝ) =
    A.toAffineMap (s.affineCombination ℝ id (s.centroidWeights ℝ))
  rw [s.map_affineCombination id (s.centroidWeights ℝ) hsum A.toAffineMap]
  apply Finset.affineCombination_congr _ (fun _ _ => rfl)
  intro x hx
  exact hA (subset_convexHull ℝ _ hx)

/-- The same original coface centroids have opposite strict values
under a retained face-affine injective chart and a nonconstant
coordinate functional zero on their common facet. See derivation351. -/
theorem AffineOnFaces.opposite_centroid_signs
    (hf : K.AffineOnFaces f) (hi : InjOn f K.space)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ F)
    (htc : t.card = Module.finrank ℝ F + 1)
    (huc : u.card = Module.finrank ℝ F + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hzero : ∀ x ∈ s, A (f x) = 0) :
    (A (f (t.centroid ℝ id)) < 0 ∧ 0 < A (f (u.centroid ℝ id))) ∨
      (0 < A (f (t.centroid ℝ id)) ∧ A (f (u.centroid ℝ id)) < 0) := by
  classical
  let L := hf.embeddedImage hi
  have hface {v : Finset E} (hv : v ∈ K.faces) : v.image f ∈ L.faces := by
    rw [hf.embeddedImage_faces]
    exact ⟨v, hv, rfl⟩
  have hcard {v : Finset E} (hv : v ∈ K.faces) : (v.image f).card = v.card :=
    Finset.card_image_iff.mpr (hi.mono (K.subset_space hv))
  have htu' : t.image f ≠ u.image f := by
    intro he
    have hsets : f '' (t : Set E) = f '' (u : Set E) := by
      simpa only [Finset.coe_image] using congrArg (fun a : Finset F => (a : Set F)) he
    exact htu (Finset.coe_injective
      ((hi.image_eq_image_iff (K.subset_space ht) (K.subset_space hu)).mp hsets))
  have hsigns := L.opposite_centroid_signs_of_paired_facet (hface hs) (hface ht) (hface hu)
    ((hcard hs).trans hsc) ((hcard ht).trans htc) ((hcard hu).trans huc)
    (Finset.image_subset_image hst) (Finset.image_subset_image hsu) htu' A hA
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hzero x hx)
  simpa only [image_centroid_eq hf hi ht, image_centroid_eq hf hi hu] using hsigns

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeJoints
section
set_option maxHeartbeats 1200000
/-!
# Actual original-edge joints and their complete sheet intervals

Use the single retained model and its actual ordinary charts. Proper
frontier contact selects an interior edge endpoint. The physical sheet
projection constructs both complete coface intervals in the literal
joint disk, including their original centroid endpoints and signs.
See signed-tube B4, sections3--4, Hudson pp.8--19,58--63.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Construct the actual joint disk and complete transverse sheet
intervals from an original arc edge. The cofaces, proper rim contact,
and signed centroid witnesses are outputs. See signed-tube B4,
sections3--4; no joint or sheet interval is assumed. -/
theorem exists_original_signed_tube_joint_intervals
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.barycentricDualBlock s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    ∃ p : (M arc).vertices, (p : E) ∈ s ∧ (g p : X) ∈ interior R ∧
      IsFinitePLBallPair P2 J.space q ∧
      MapsTo (fun z => (g z : X)) J.space (interior R) ∧
      J.space = ((M reg).barycentricDualBlock s).space ∧
      Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
      (∀ v ∈ s, J.space ⊆ ((K.barycentricDualBlock {v}).link v).space) ∧
      ∃ t u : Fin 2 → Finset E, ∀ i : Fin 2,
        t i ∈ (M (sheet i)).faces ∧ u i ∈ (M (sheet i)).faces ∧
        s ⊆ t i ∧ s ⊆ u i ∧ (t i).card = 3 ∧ (u i).card = 3 ∧ t i ≠ u i ∧
        (∀ v ∈ (M (sheet i)).faces, s ⊆ v → v.card = 3 → v = t i ∨ v = u i) ∧
        let I := ((M (sheet i)).barycentricDualBlock s).space
        let a := (t i).centroid ℝ id
        let b := (u i).centroid ℝ id
        I = J.space ∩ (M (sheet i)).space ∧
        IsFinitePLBallPair ℝ I {a, b} ∧ m ∈ I \ {a, b} ∧
        I ∩ q = {a, b} ∧
        J.space ∩ {z | B p (g z) i.castSucc = 0} = I ∧
        q ∩ {z | B p (g z) i.castSucc = 0} = {a, b} ∧
        B p (g a) i.rev.castSucc < 0 ∧ 0 < B p (g b) i.rev.castSucc := by
  classical
  let J := K.barycentricDualBlock s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  have hsK : s ∈ K.faces := hMK arc hs
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hgF (x : X) (hx : x ∈ C) : (g (F x) : X) = x := by
    have he := hg (H ⟨x, hx⟩)
    simpa only [hH, H.symm_apply_apply] using he
  have hFK (x : X) (hx : x ∈ C) : F x ∈ K.space := hH ⟨x, hx⟩ ▸ (H ⟨x, hx⟩).property
  have hfinite : ((M arc).space ∩ (M fr).space).Finite := by
    apply (hAF.image F).subset
    intro z hz
    have hzK := space_subset_of_le (hMK arc) hz.1
    exact ⟨g z, ⟨(harc z hzK).mp hz.1, (hfr z hzK).mp hz.2⟩, hFg z hzK⟩
  obtain ⟨hmiss, p0, hps, hpFr⟩ := K.arc_edge_dual_disjoint_boundary
    (M arc) (M fr) (hMK arc) (hMK fr) (hfull fr) hfinite hs hcard
  have hpAvertex := (M arc).face_subset_vertices hs hps
  let p : (M arc).vertices := ⟨p0, hpAvertex⟩
  have hpK : p0 ∈ K.vertices := hMK arc hpAvertex
  have hpA : (g p0 : X) ∈ A :=
    (harc p0 (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space hpAvertex)
  have hvertex (i : κ) {z : E} (hzK : z ∈ K.vertices) (hzi : z ∈ (M i).space) :
      z ∈ (M i).vertices := by
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hzi
    exact (M i).face_subset_vertices hv ((K.vertex_mem_convexHull_iff hzK (hMK i hv)).mp hzv)
  have hpR : (g p0 : X) ∈ interior R := by
    by_contra hn
    have hpfront : (g p0 : X) ∈ frontier R := ⟨subset_closure (hAR hpA), hn⟩
    exact hpFr (hvertex fr hpK ((hfr p0 (K.vertices_subset_space hpK)).mpr hpfront))
  obtain ⟨hsource, hface, haxis, hsheets⟩ := hB p
  have hpstar : p0 ∈ (K.closedStar p0).space := by
    apply vertices_subset_space
    exact ⟨hpK, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p0)]
      using (show {p0} ∈ K.faces from hpK)⟩
  have hpzero := ((haxis (g p0) (hsource hpstar)).mp hpA).2
  have hstarK : (K.closedStar p0).space ⊆ K.space := space_subset_of_le (fun _ hv => hv.1)
  have hJball : IsFinitePLBallPair P2 J.space q :=
    isFinitePLBallPair_original_interior_edge_dual K H g hg hsK hcard hps
      (hAC hpA) (B p) hsource hface
  have hJK : J.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le s)).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hmJ : m ∈ J.space :=
    J.vertices_subset_space (K.faceCentroid_mem_barycentricDualBlock_vertices hsK)
  have hmA : (g m : X) ∈ A := (harc m (hJK hmJ)).mp
    ((M arc).convexHull_subset_space hs
      (s.centroid_mem_convexHull ((M arc).nonempty_of_mem_faces hs)))
  have hmR : (g m : X) ∈ interior R := by
    by_contra hn
    exact disjoint_left.mp hmiss hmJ ((hfr m (hJK hmJ)).mpr ⟨subset_closure (hAR hmA), hn⟩)
  have hJR : MapsTo (fun z => (g z : X)) J.space (interior R) := by
    have hc := hJball.isConnected.isPreconnected.image (fun z => (g z : X))
      (hgPL.continuousOn.mono hJK)
    have hd : Disjoint (frontier (interior R)) ((fun z => (g z : X)) '' J.space) := by
      apply disjoint_left.mpr
      rintro _ hz ⟨w, hw, rfl⟩
      exact disjoint_left.mp hmiss hw ((hfr w (hJK hw)).mpr (frontier_interior_subset hz))
    exact fun z hz => hc.m76_subset_of_disjoint_frontier isOpen_interior hd
      ⟨g m, mem_image_of_mem _ hmJ, hmR⟩ (mem_image_of_mem _ hz)
  have hJreg : J.space = ((M reg).barycentricDualBlock s).space := by
    rw [← K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) s]
    exact (inter_eq_left.mpr (fun z hz => (hreg z (hJK hz)).mpr (interior_subset (hJR hz)))).symm
  have hlink (v : E) (hvs : v ∈ s) :
      J.space ⊆ ((K.barycentricDualBlock {v}).link v).space := by
    have hvK := K.face_subset_vertices hsK hvs
    have hstrict : ({v} : Finset E) ⊂ s :=
      (Finset.singleton_subset_iff.mpr hvs).ssubset_of_ne (by
        intro he
        rw [← he] at hcard
        simp at hcard)
    simpa only [Finset.centroid_singleton, id_eq] using
      space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset hvK hstrict)
  have hJstar : J.space ⊆ (K.closedStar p0).space := by
    intro z hz
    have hV := space_subset_of_le (K.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hV
    obtain ⟨t, ht, hvt⟩ := K.exists_original_star_face_of_vertex_dual_face hpK hv
    exact (K.closedStar p0).convexHull_subset_space ht (hvt hzv)
  have hsubstar (j : κ) : (M j).closedStar p0 ≤ K.closedStar p0 :=
    fun _ hv => ⟨hMK j hv.1, hMK j hv.2⟩
  have hsmallstar (j : κ) : (M j).closedStar p0 ≤ M j := fun _ hv => hv.1
  have hstarzero (z : E) (hz : z ∈ ((M arc).closedStar p0).space) :
      B p (g z) 0 = 0 ∧ B p (g z) 1 = 0 := by
    have hzK := space_subset_of_le (hsubstar arc) hz
    exact ((haxis (g z) (hsource hzK)).mp
      ((harc z (hstarK hzK)).mp (space_subset_of_le (hsmallstar arc) hz))).2
  have hstarinj : InjOn (fun z => B p (g z)) (K.closedStar p0).space :=
    (K.exists_original_open_neighborhood_inside_closedStar (Set.toFinite K.faces)
      H g hg hpK (hAC hpA) (B p) hsource).1
  have hArcFace : ((M arc).closedStar p0).AffineOnFaces (fun z => B p (g z) 2) := by
    change ((M arc).closedStar p0).AffineOnFaces
      (((ContinuousLinearMap.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).toContinuousAffineMap) ∘
        fun z => B p (g z))
    exact (show ((M arc).closedStar p0).AffineOnFaces (fun z => B p (g z)) from
      fun v hv => hface v (hsubstar arc hv)).postcomp _
  have hArcInj : InjOn (fun z => B p (g z) 2) ((M arc).closedStar p0).space := by
    intro x hx y hy he
    apply hstarinj (space_subset_of_le (hsubstar arc) hx) (space_subset_of_le (hsubstar arc) hy)
    ext j
    fin_cases j
    · exact (hstarzero x hx).1.trans (hstarzero y hy).1.symm
    · exact (hstarzero x hx).2.trans (hstarzero y hy).2.symm
    · exact he
  have hmax (v : Finset E) (hv : v ∈ (M arc).faces) (hsv : s ⊆ v) : v = s := by
    have hvstar : v ∈ ((M arc).closedStar p0).faces :=
      ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
    have hbound := hArcFace.face_card_le_of_injOn hArcInj hvstar
    exact (Finset.eq_of_subset_of_card_le hsv (by simpa [hcard] using hbound)).symm
  have hJarc : J.space ∩ (M arc).space = {m} :=
    (K.barycentricDualBlock_space_inter_subcomplex (M arc) (hMK arc) s).trans
      ((M arc).barycentricDualBlock_space_eq_singleton_of_maximal hs hmax)
  let f : E → V3 := fun z => B p (g z) - B p (g p0)
  have hcoord (z : E) (i : Fin 2) : f z i.castSucc = B p (g z) i.castSucc := by
    fin_cases i <;> simp [f, hpzero.1, hpzero.2]
  have hpSi (i : Fin 2) : p0 ∈ (M (sheet i)).vertices := by
    apply hvertex (sheet i) hpK
    apply (hsheet i p0 (K.vertices_subset_space hpK)).mpr
    apply (hsheets i (g p0) (hsource hpstar)).mpr
    refine ⟨hAR hpA, ?_⟩
    fin_cases i
    · exact hpzero.1
    · exact hpzero.2
  have hsSi (i : Fin 2) : s ∈ (M (sheet i)).faces := by
    apply hfull (sheet i) s hsK
    intro z hzs
    have hzstar : z ∈ ((M arc).closedStar p0).space := by
      apply ((M arc).closedStar p0).subset_space
        (show s ∈ ((M arc).closedStar p0).faces from
          ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩) hzs
    have hzK := space_subset_of_le (hsubstar arc) hzstar
    apply hvertex (sheet i) (K.face_subset_vertices hsK hzs)
    apply (hsheet i z (hstarK hzK)).mpr
    apply (hsheets i (g z) (hsource hzK)).mpr
    refine ⟨hAR ((harc z (hstarK hzK)).mp ((M arc).subset_space hs hzs)), ?_⟩
    fin_cases i
    · exact (hstarzero z hzstar).1
    · exact (hstarzero z hzstar).2
  have hsheetdata (i : Fin 2) : ∃ t u : Finset E,
      t ∈ (M (sheet i)).faces ∧ u ∈ (M (sheet i)).faces ∧ s ⊆ t ∧ s ⊆ u ∧
      t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      (∀ v ∈ (M (sheet i)).faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      IsFinitePLBallPair ℝ ((M (sheet i)).barycentricDualBlock s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      m ∈ ((M (sheet i)).barycentricDualBlock s).space \ {t.centroid ℝ id, u.centroid ℝ id} ∧
      (((M (sheet i)).barycentricDualBlock s).link m).space = {t.centroid ℝ id, u.centroid ℝ id} ∧
      B p (g (t.centroid ℝ id)) i.rev.castSucc < 0 ∧
      0 < B p (g (u.centroid ℝ id)) i.rev.castSucc := by
    let N := (M (sheet i)).closedStar p0
    let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj i.rev.castSucc).prod
      (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
    let a : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
      if j = i.castSucc then 0 else
        if j = i.rev.castSucc then ContinuousLinearMap.fst ℝ ℝ ℝ
        else ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    let ell : E → P2 := fun z => r (f z)
    have hra (w : P2) : r (a w) = w := by fin_cases i <;> simp [r, a]
    have ha0 : a 0 = 0 := by ext j; fin_cases i <;> fin_cases j <;> simp [a]
    have haz (w : P2) : a w i.castSucc = 0 := by fin_cases i <;> simp [a]
    have hNz (z : E) (hz : z ∈ N.space) : f z i.castSucc = 0 := by
      rw [hcoord]
      have hzK := space_subset_of_le (hsubstar (sheet i)) hz
      exact ((hsheets i (g z) (hsource hzK)).mp ((hsheet i z (hstarK hzK)).mp
        (space_subset_of_le (hsmallstar (sheet i)) hz))).2
    let shift : V3 →ᴬ[ℝ] V3 := ContinuousAffineMap.id ℝ V3 -
      ContinuousAffineMap.const ℝ V3 (B p (g p0))
    have hell : N.AffineOnFaces ell :=
      ((show N.AffineOnFaces (fun z => B p (g z)) from
        fun v hv => hface v (hsubstar (sheet i) hv)).postcomp shift).postcomp r
    have hfi : InjOn f (K.closedStar p0).space := by
      intro x hx y hy he
      apply hstarinj hx hy
      simpa only [f, sub_add_cancel] using congrArg (fun v : V3 => v + B p (g p0)) he
    have helli : InjOn ell N.space := by
      intro x hx y hy he
      apply hfi (space_subset_of_le (hsubstar (sheet i)) hx)
        (space_subset_of_le (hsubstar (sheet i)) hy)
      have hf0 := congrArg Prod.fst he
      have hf1 := congrArg Prod.snd he
      ext j
      fin_cases i <;> fin_cases j
      · exact (hNz x hx).trans (hNz y hy).symm
      · exact hf0
      · exact hf1
      · exact hf0
      · exact (hNz x hx).trans (hNz y hy).symm
      · exact hf1
    obtain ⟨eta, heta, hsmall⟩ := (M (sheet i)).exists_ball_inter_space_subset_closedStar
      (Set.toFinite _) (hpSi i)
    let O : Set X := ((B p).source ∩ interior C) ∩ interior R ∩ F ⁻¹' ball p0 eta
    have hOo : IsOpen O := (((B p).open_source.inter isOpen_interior).inter
      isOpen_interior).inter (isOpen_ball.preimage hF)
    have hOB : O ⊆ (B p).source := fun _ hx => hx.1.1.1
    have hpO : (g p0 : X) ∈ O := by
      refine ⟨⟨⟨hsource hpstar, hAC hpA⟩, hpR⟩, ?_⟩
      change F (g p0) ∈ ball p0 eta
      rw [hFg p0 (K.vertices_subset_space hpK)]
      exact mem_ball_self heta
    let b : X → V3 := fun x => B p x - B p (g p0)
    have hbO : IsOpen (b '' O) := by
      have he : b '' O = (Homeomorph.subRight (B p (g p0))) '' ((B p) '' O) := by
        rw [image_image]; rfl
      rw [he]
      exact (Homeomorph.subRight _).isOpenMap _ ((B p).isOpen_image_of_subset_source hOo hOB)
    let W := a ⁻¹' (b '' O)
    have hWo : IsOpen W := hbO.preimage a.continuous
    have hW0 : (0 : P2) ∈ W := ⟨g p0, hpO, by simp [b, ha0]⟩
    have hWimage : W ⊆ ell '' N.space := by
      rintro w ⟨x, hx, hbx⟩
      have hxC : x ∈ C := interior_subset hx.1.1.2
      have hxR : x ∈ R := interior_subset hx.1.2
      have hxzero : B p x i.castSucc = 0 := by
        have he := congrArg (fun v : V3 => v i.castSucc) hbx
        have hpz : B p (g p0) i.castSucc = 0 := by
          fin_cases i
          · exact hpzero.1
          · exact hpzero.2
        simpa only [b, Pi.sub_apply, hpz, sub_zero, haz] using he
      have hxS := (hsheets i x (hOB hx)).mpr ⟨hxR, hxzero⟩
      have hFxS : F x ∈ (M (sheet i)).space :=
        (hsheet i (F x) (hFK x hxC)).mpr ((hgF x hxC).symm ▸ hxS)
      refine ⟨F x, hsmall ⟨hFxS, hx.2⟩, ?_⟩
      change r (B p (g (F x)) - B p (g p0)) = w
      rw [hgF x hxC]
      change r (b x) = w
      rw [hbx, hra]
    have hellp : ell p0 = 0 := by simp [ell, f, r]
    have hellint : ell p0 ∈ interior (ell '' N.space) := by
      rw [hellp]
      exact interior_maximal hWimage hWo hW0
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI⟩ :=
      (M (sheet i)).exists_dual_interval_of_embedded_star (hsSi i)
        (by simpa using hcard) hps ell hell helli hellint
    have htN : t ∈ N.faces := ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
    have huN : u ∈ N.faces := ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
    have hsN : s ∈ N.faces := ⟨hsSi i, by simpa only [Finset.insert_eq_of_mem hps] using hsSi i⟩
    have hsign := hell.opposite_centroid_signs helli hsN htN huN
      (by simpa using hcard) htc huc hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
      (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
      (by
        intro z hzs
        have hzstar : z ∈ ((M arc).closedStar p0).space :=
          ((M arc).closedStar p0).subset_space
            ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩ hzs
        change f z i.rev.castSucc = 0
        rw [hcoord]
        fin_cases i
        · exact (hstarzero z hzstar).2
        · exact (hstarzero z hzstar).1)
    change (f (t.centroid ℝ id) i.rev.castSucc < 0 ∧ 0 < f (u.centroid ℝ id) i.rev.castSucc) ∨
      (0 < f (t.centroid ℝ id) i.rev.castSucc ∧ f (u.centroid ℝ id) i.rev.castSucc < 0) at hsign
    simp only [hcoord] at hsign
    rcases hsign with hsg | hsg
    · exact ⟨t, u, ht, hu, hst, hsu, by simpa using htc, by simpa using huc,
        htu, by simpa using hco, hI, hmI, hbI, hsg⟩
    · refine ⟨u, t, hu, ht, hsu, hst, by simpa using huc, by simpa using htc,
        htu.symm, ?_, ?_, ?_, ?_, hsg.2, hsg.1⟩
      · intro v hv hsv hvc
        exact (hco v hv hsv (by simpa using hvc)).symm
      · simpa only [pair_comm] using hI
      · simpa only [pair_comm] using hmI
      · simpa only [pair_comm] using hbI
  choose t u ht using hsheetdata
  refine ⟨p, hps, hpR, hJball, hJR, hJreg, hmiss, hJarc, hlink, t, u, ?_⟩
  intro i
  obtain ⟨htf, huf, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI, hneg, hpos⟩ := ht i
  let I := (M (sheet i)).barycentricDualBlock s
  have hIs : I.space = J.space ∩ (M (sheet i)).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M (sheet i)) (hMK (sheet i)) s).symm
  have hIq : I.space ∩ q = {(t i).centroid ℝ id, (u i).centroid ℝ id} := by
    rw [← J.link_space_eq_inter_of_closedStar_eq I
      (K.barycentricDualBlock_mono_of_subcomplex (M (sheet i)) (hMK (sheet i)) s) m
      ((M (sheet i)).barycentricDualBlock_closedStar_faceCentroid (hsSi i))]
    exact hbI
  have hzero : J.space ∩ {z | B p (g z) i.castSucc = 0} = I.space := by
    rw [hIs]
    ext z
    constructor
    · rintro ⟨hz, hzi⟩
      exact ⟨hz, (hsheet i z (hJK hz)).mpr
        ((hsheets i (g z) (hsource (hJstar hz))).mpr ⟨interior_subset (hJR hz), hzi⟩)⟩
    · rintro ⟨hz, hzi⟩
      exact ⟨hz, ((hsheets i (g z) (hsource (hJstar hz))).mp
        ((hsheet i z (hJK hz)).mp hzi)).2⟩
  have hqzero : q ∩ {z | B p (g z) i.castSucc = 0} =
      {(t i).centroid ℝ id, (u i).centroid ℝ id} := by
    rw [← hIq, ← hzero]
    ext z
    exact ⟨fun h => ⟨⟨hJball.1 h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  exact ⟨htf, huf, hst, hsu, htc, huc, htu, hco, hIs, hI, hmI, hIq, hzero,
    hqzero, hneg, hpos⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeJointQuarters
section
set_option maxHeartbeats 1200000
/-!
# All four actual quarters of an original signed-tube joint

The original model constructs its joint disk and both whole sheet
intervals internally. The actual centroid edges give the four radii.
Two checked signed disk cuts produce the literal quarters and their
complete outer arcs. No joint, interval, radius or disk is supplied.
The same actual cofaces determine the two independent sign changes
in either endpoint chart, without changing the original sheet labels.
See signed-tube B4, sections4--5, Hudson pp.12--19,58--63 and Alexander
pp.6--8.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Construct the complete signed quarters, literal centroid radii and
outer arcs of the same actual original-edge joint. All sheet contacts
and quarter intersections are whole-set equalities. See the approved
signed-tube B4 application, sections4--5. -/
theorem exists_original_signed_tube_joint_quarters
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.barycentricDualBlock s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).barycentricDualBlock s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      (p : E) ∈ s ∧ (g p : X) ∈ interior R ∧
      IsFinitePLBallPair P2 J.space q ∧
      MapsTo (fun z => (g z : X)) J.space (interior R) ∧
      J.space = ((M reg).barycentricDualBlock s).space ∧
      Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
      (∀ v ∈ s, J.space ⊆ ((K.barycentricDualBlock {v}).link v).space) ∧
      I 0 ∩ I 1 = {m} ∧
      (∀ i : Fin 2,
        I i = J.space ∩ (M (sheet i)).space ∧
        IsFinitePLBallPair ℝ (I i) {a i false, a i true} ∧
        I i = rad i false ∪ rad i true ∧
        (∀ v ∈ (M (sheet i)).faces, s ⊆ v → v.card = 3 →
          v = T i false ∨ v = T i true) ∧
        ∀ sign : Bool,
          T i sign ∈ (M (sheet i)).faces ∧ s ⊆ T i sign ∧ (T i sign).card = 3 ∧
          a i sign ≠ m ∧ IsFinitePLBallPair ℝ (rad i sign) {m, a i sign} ∧
          rad i sign ∩ q = {a i sign} ∧
          rad i sign = I i ∩ {z | if sign then 0 ≤ B p (g z) i.rev.castSucc
            else B p (g z) i.rev.castSucc ≤ 0} ∧
          if sign then 0 < B p (g (a i sign)) i.rev.castSucc
            else B p (g (a i sign)) i.rev.castSucc < 0) ∧
      (∀ eps delta : Bool,
        let U := rad 0 delta ∪ rad 1 eps
        let O := Q eps delta ∩ q
        IsFinitePLBallPair P2 (Q eps delta) (O ∪ U) ∧
        IsFinitePLBallPair ℝ U {a 0 delta, a 1 eps} ∧
        IsFinitePLBallPair ℝ O {a 0 delta, a 1 eps} ∧ U ∩ O = {a 0 delta, a 1 eps} ∧
        Q eps delta ∩ (M (sheet 0)).space = rad 0 delta ∧
        Q eps delta ∩ (M (sheet 1)).space = rad 1 eps ∧
        rad 0 delta ∩ rad 1 eps = {m}) ∧
      (∀ eps delta : Bool,
        Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
        Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
        Q eps delta ∩ Q (!eps) (!delta) = {m}) ∧
      (⋃ eps : Bool, ⋃ delta : Bool, Q eps delta) = J.space ∧
      ∀ v : (M arc).vertices, (v : E) ∈ s → ∃ eta : Fin 2 → Bool,
        (∀ i : Fin 2,
          if eta i then
            B v (g (a i.rev false)) i.castSucc < 0 ∧
              0 < B v (g (a i.rev true)) i.castSucc
          else
            0 < B v (g (a i.rev false)) i.castSucc ∧
              B v (g (a i.rev true)) i.castSucc < 0) ∧
        ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
          ((if sign then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
            if (if eta i then sign else !sign) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0) := by
  classical
  let J := K.barycentricDualBlock s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  let I := fun i : Fin 2 => ((M (sheet i)).barycentricDualBlock s).space
  obtain ⟨p, hps, hpR, hJ, hJR, hJreg, hmiss, hJarc, hlinks, t, u, ht⟩ :=
    exists_original_signed_tube_joint_intervals hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard
  let T : Fin 2 → Bool → Finset E := fun i sign => if sign then u i else t i
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ m (a i sign)
  let lam : Fin 2 → E → ℝ := fun i z => B p (g z) i.castSucc
  let side : Bool → ℝ → Prop := fun sign x => if sign then 0 ≤ x else x ≤ 0
  let Q : Bool → Bool → Set E := fun eps delta =>
    {z | z ∈ J.space ∧ side eps (lam 0 z) ∧ side delta (lam 1 z)}
  have hJK : J.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le s)).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hJstar : J.space ⊆ (K.closedStar p).space := by
    intro z hz
    have hV := space_subset_of_le (K.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hV
    obtain ⟨w, hw, hvw⟩ := K.exists_original_star_face_of_vertex_dual_face hpK hv
    exact (K.closedStar p).convexHull_subset_space hw (hvw hzv)
  have hcont (i : Fin 2) : ContinuousOn (lam i) J.space :=
    (continuous_apply i.castSucc).comp_continuousOn
      ((B p).continuousOn.comp (hgPL.continuousOn.mono hJK)
        (fun _ hz => (hB p).1 (hJstar hz)))
  have hIs (i : Fin 2) : I i = J.space ∩ (M (sheet i)).space := by
    obtain ⟨_, _, _, _, _, _, _, _, hIs, _⟩ := ht i
    exact hIs
  have hIball (i : Fin 2) : IsFinitePLBallPair ℝ (I i) {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hI, _⟩ := ht i
    exact hI
  have hmI (i : Fin 2) : m ∈ I i \ {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm, _⟩ := ht i
    exact hm
  have hIq (i : Fin 2) : I i ∩ q = {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := ht i
    exact heq
  have hzero (i : Fin 2) : J.space ∩ {z | lam i z = 0} = I i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := ht i
    exact heq
  have hqzero (i : Fin 2) : q ∩ {z | lam i z = 0} = {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := ht i
    exact heq
  have hstrict (i : Fin 2) (sign : Bool) :
      if sign then 0 < lam i.rev (a i sign) else lam i.rev (a i sign) < 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, hp⟩ := ht i
    cases sign
    · exact hn
    · exact hp
  have hcoface (i : Fin 2) (sign : Bool) :
      T i sign ∈ (M (sheet i)).faces ∧ s ⊆ T i sign ∧ (T i sign).card = 3 := by
    obtain ⟨htf, huf, hst, hsu, htc, huc, _⟩ := ht i
    cases sign
    · exact ⟨htf, hst, htc⟩
    · exact ⟨huf, hsu, huc⟩
  have hISub (i : Fin 2) : I i ⊆ J.space := (hIs i).subset.trans inter_subset_left
  have hmzero (i : Fin 2) : lam i m = 0 := ((hzero i).symm.subset (hmI i).1).2
  have hcrossI : I 0 ∩ I 1 = {m} := by
    apply Subset.antisymm
    · intro z hz
      have hz0 := (hzero 0).symm.subset hz.1
      have hz1 := (hzero 1).symm.subset hz.2
      exact hJarc.subset ⟨hz0.1, (harc z (hJK hz0.1)).mpr
        (((hB p).2.2.1 (g z) ((hB p).1 (hJstar hz0.1))).mpr
          ⟨interior_subset (hJR hz0.1), hz0.2, hz1.2⟩)⟩
    · rintro z rfl
      exact ⟨(hmI 0).1, (hmI 1).1⟩
  have hane (i : Fin 2) (sign : Bool) : a i sign ≠ m := by
    intro he
    apply (hmI i).2
    cases sign
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  have hab (i : Fin 2) : a i false ≠ a i true := by
    intro he
    have hn := hstrict i false
    have hp := hstrict i true
    change lam i.rev (a i false) < 0 at hn
    change 0 < lam i.rev (a i true) at hp
    rw [he] at hn
    exact (not_lt_of_gt hp) hn
  have haq (i : Fin 2) (sign : Bool) : a i sign ∈ q := by
    apply ((hIq i).symm.subset ?_).2
    cases sign
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hRsub (i : Fin 2) (sign : Bool) : rad i sign ⊆ I i := by
    let N := M (sheet i)
    obtain ⟨hTf, hsT, _⟩ := hcoface i sign
    have hsN : s ∈ N.faces := N.down_closed hTf hsT ((M arc).nonempty_of_mem_faces hs)
    have hedge : ({m, a i sign} : Finset E) ∈ (N.barycentricDualBlock s).faces := by
      refine ⟨(N.barycentric_centroid_pair_face_iff ⟨s, hsN⟩ ⟨T i sign, hTf⟩).mpr
        (Or.inl hsT), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · exact ⟨s, hsN, Subset.rfl, hz.symm⟩
      · exact ⟨T i sign, hTf, hsT, (Finset.mem_singleton.mp hz).symm⟩
    simpa only [Finset.coe_pair, convexHull_pair] using
      (N.barycentricDualBlock s).convexHull_subset_space hedge
  have hRball (i : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (rad i sign) {m, a i sign} := by
    have hb := (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
      (ContinuousAffineMap.lineMap m (a i sign))
      (AffineMap.lineMap_injective ℝ (hane i sign).symm).injOn
    change IsFinitePLBallPair ℝ ((AffineMap.lineMap m (a i sign)) '' Icc (0 : ℝ) 1)
      ((AffineMap.lineMap m (a i sign)) '' ({0, 1} : Set ℝ)) at hb
    rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] at hb
    exact hb
  have hmR (i : Fin 2) (sign : Bool) : m ∈ rad i sign := left_mem_segment ℝ _ _
  have haR (i : Fin 2) (sign : Bool) : a i sign ∈ rad i sign := right_mem_segment ℝ _ _
  have hRzero (i : Fin 2) (sign : Bool) :
      rad i sign ∩ {z | lam i.rev z = 0} ⊆ ({m} : Set E) := by
    intro z hz
    have hzI := hRsub i sign hz.1
    have hzr := (hzero i.rev).subset ⟨hISub i hzI, hz.2⟩
    fin_cases i
    · exact hcrossI.subset ⟨hzI, hzr⟩
    · exact hcrossI.subset ⟨hzr, hzI⟩
  have hRside (i : Fin 2) (sign : Bool) :
      ∀ z ∈ rad i sign, side sign (lam i.rev z) := by
    have hz : rad i sign ∩ {z | lam i.rev z = 0} ⊆ {m, a i sign} :=
      fun z hz => Or.inl (hRzero i sign hz)
    cases sign
    · exact (hRball i false).mapsTo_nonpos_of_zeros_in_boundary (lam i.rev)
        ((hcont i.rev).mono ((hRsub i false).trans (hISub i))) hz
        ⟨a i false, haR i false, hstrict i false⟩
    · exact (hRball i true).mapsTo_nonneg_of_zeros_in_boundary (lam i.rev)
        ((hcont i.rev).mono ((hRsub i true).trans (hISub i))) hz
        ⟨a i true, haR i true, hstrict i true⟩
  have hRopp (i : Fin 2) : rad i false ∩ rad i true = {m} := by
    apply Subset.antisymm
    · exact fun z hz => hRzero i false
        ⟨hz.1, le_antisymm (hRside i false z hz.1) (hRside i true z hz.2)⟩
    · rintro z rfl
      exact ⟨hmR i false, hmR i true⟩
  have hIunion (i : Fin 2) : I i = rad i false ∪ rad i true := by
    have hinter : segment ℝ (a i false) m ∩ segment ℝ m (a i true) = {m} := by
      simpa only [rad, segment_symm (𝕜 := ℝ) (a i false) m] using hRopp i
    have hb := isFinitePLBallPair_two_segments (hane i false) (hane i true).symm hinter
    have hb' : IsFinitePLBallPair ℝ (rad i false ∪ rad i true) {a i false, a i true} := by
      simpa only [rad, segment_symm (𝕜 := ℝ) (a i false) m] using hb
    exact (hb'.eq_of_subset_with_same_endpoints (hIball i)
      (union_subset (hRsub i false) (hRsub i true)) (hab i)).symm
  have hRcut (i : Fin 2) (sign : Bool) :
      rad i sign = I i ∩ {z | side sign (lam i.rev z)} := by
    apply Subset.antisymm
    · exact fun z hz => ⟨hRsub i sign hz, hRside i sign z hz⟩
    · rintro z ⟨hz, hzs⟩
      rcases (hIunion i).subset hz with hn | hp
      · cases sign
        · exact hn
        · have he : z = m := hRzero i false
            ⟨hn, le_antisymm (hRside i false z hn) hzs⟩
          exact he.symm ▸ hmR i true
      · cases sign
        · have he : z = m := hRzero i true
            ⟨hp, le_antisymm hzs (hRside i true z hp)⟩
          exact he.symm ▸ hmR i false
        · exact hp
  have hRrim (i : Fin 2) (sign : Bool) : rad i sign ∩ q = {a i sign} := by
    apply Subset.antisymm
    · rintro z ⟨hz, hzq⟩
      rcases (hIq i).subset ⟨hRsub i sign hz, hzq⟩ with hn | hp
      · cases sign
        · exact hn
        · have hs := hRside i true z hz
          rw [hn] at hs
          exact (not_le_of_gt (hstrict i false) hs).elim
      · cases sign
        · have hs := hRside i false z hz
          rw [hp] at hs
          exact (not_le_of_gt (hstrict i true) hs).elim
        · exact hp
    · rintro z rfl
      exact ⟨haR i sign, haq i sign⟩
  have hRcross (eps delta : Bool) : rad 0 delta ∩ rad 1 eps = {m} := by
    apply Subset.antisymm
    · exact fun z hz => hcrossI.subset ⟨hRsub 0 delta hz.1, hRsub 1 eps hz.2⟩
    · rintro z rfl
      exact ⟨hmR 0 delta, hmR 1 eps⟩
  let D := fun eps : Bool => J.space ∩ {z | side eps (lam 0 z)}
  let bD := fun eps : Bool => (q ∩ {z | side eps (lam 0 z)}) ∪ I 0
  have hD (eps : Bool) : IsFinitePLBallPair P2 (D eps) (bD eps) := by
    have hh := hJ.signed_halves_of_zero_arc (lam 0) (hcont 0) (hIball 0) (hab 0)
      (hzero 0) (hqzero 0) ⟨a 1 false, haq 1 false, hstrict 1 false⟩
      ⟨a 1 true, haq 1 true, hstrict 1 true⟩
    cases eps
    · exact hh.1
    · change IsFinitePLBallPair P2 (J.space ∩ {z | 0 ≤ lam 0 z})
        ((q ∩ {z | 0 ≤ lam 0 z}) ∪ I 0)
      rw [union_comm]
      exact hh.2
  have hDzero (eps : Bool) : D eps ∩ {z | lam 1 z = 0} = rad 1 eps := by
    rw [hRcut 1 eps]
    ext z
    exact ⟨fun h => ⟨(hzero 1).subset ⟨h.1.1, h.2⟩, h.1.2⟩,
      fun h => ⟨⟨((hzero 1).symm.subset h.1).1, h.2⟩, ((hzero 1).symm.subset h.1).2⟩⟩
  have hbDzero (eps : Bool) : bD eps ∩ {z | lam 1 z = 0} = {m, a 1 eps} := by
    apply Subset.antisymm
    · rintro z ⟨(hz | hz), hz1⟩
      · have hzR := (hRcut 1 eps).symm.subset
          ⟨(hzero 1).subset ⟨hJ.1 hz.1, hz1⟩, hz.2⟩
        exact Or.inr ((hRrim 1 eps).subset ⟨hzR, hz.1⟩)
      · exact Or.inl (hcrossI.subset ⟨hz, (hzero 1).subset ⟨hISub 0 hz, hz1⟩⟩)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inr (hmI 0).1, hmzero 1⟩
      · exact ⟨Or.inl ⟨haq 1 eps, hRside 1 eps _ (haR 1 eps)⟩,
          ((hzero 1).symm.subset (hRsub 1 eps (haR 1 eps))).2⟩
  have hQball (eps delta : Bool) : IsFinitePLBallPair P2 (Q eps delta)
      ((Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps)) := by
    have hh := (hD eps).signed_halves_of_zero_arc (lam 1)
      ((hcont 1).mono inter_subset_left) (hRball 1 eps) (hane 1 eps).symm
      (hDzero eps) (hbDzero eps)
      ⟨a 0 false, Or.inr (hRsub 0 false (haR 0 false)), hstrict 0 false⟩
      ⟨a 0 true, Or.inr (hRsub 0 true (haR 0 true)), hstrict 0 true⟩
    have hb : IsFinitePLBallPair P2 (D eps ∩ {z | side delta (lam 1 z)})
        ((bD eps ∩ {z | side delta (lam 1 z)}) ∪ rad 1 eps) := by
      cases delta
      · exact hh.1
      · change IsFinitePLBallPair P2 (D eps ∩ {z | 0 ≤ lam 1 z})
          ((bD eps ∩ {z | 0 ≤ lam 1 z}) ∪ rad 1 eps)
        rw [union_comm]
        exact hh.2
    have hcarrier : D eps ∩ {z | side delta (lam 1 z)} = Q eps delta := by
      ext z
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have houter : (q ∩ {z | side eps (lam 0 z)}) ∩ {z | side delta (lam 1 z)} =
        Q eps delta ∩ q := by
      ext z
      exact ⟨fun h => ⟨⟨hJ.1 h.1.1, h.1.2, h.2⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, h.1.2.1⟩, h.1.2.2⟩⟩
    have hrim : (bD eps ∩ {z | side delta (lam 1 z)}) ∪ rad 1 eps =
        (Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps) := by
      have hrad : rad 0 delta = I 0 ∩ {z | side delta (lam 1 z)} := hRcut 0 delta
      change (((q ∩ {z | side eps (lam 0 z)}) ∪ I 0) ∩
        {z | side delta (lam 1 z)}) ∪ rad 1 eps = _
      rw [union_inter_distrib_right, houter, ← hrad, union_assoc]
    simpa only [hcarrier, hrim] using hb
  have hQsheet0 (eps delta : Bool) : Q eps delta ∩ (M (sheet 0)).space = rad 0 delta := by
    rw [hRcut 0 delta, hIs 0]
    ext z
    constructor
    · exact fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩
    · intro h
      have hz0 : lam 0 z = 0 := ((hzero 0).symm.subset ((hIs 0).symm.subset h.1)).2
      refine ⟨⟨h.1.1, ?_, h.2⟩, h.1.2⟩
      cases eps <;> simp [side, hz0]
  have hQsheet1 (eps delta : Bool) : Q eps delta ∩ (M (sheet 1)).space = rad 1 eps := by
    rw [hRcut 1 eps, hIs 1]
    ext z
    constructor
    · exact fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩
    · intro h
      have hz1 : lam 1 z = 0 := ((hzero 1).symm.subset ((hIs 1).symm.subset h.1)).2
      refine ⟨⟨h.1.1, h.2, ?_⟩, h.1.2⟩
      cases delta <;> simp [side, hz1]
  have hR0Q (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hz => ((hQsheet0 eps delta).symm.subset hz).1
  have hR1Q (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hz => ((hQsheet1 eps delta).symm.subset hz).1
  have hcompare (v : (M arc).vertices) (hvs : (v : E) ∈ s) :
      ∃ eta : Fin 2 → Bool,
        (∀ i : Fin 2,
          if eta i then
            B v (g (a i.rev false)) i.castSucc < 0 ∧
              0 < B v (g (a i.rev true)) i.castSucc
          else
            0 < B v (g (a i.rev false)) i.castSucc ∧
              B v (g (a i.rev true)) i.castSucc < 0) ∧
        ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
          (side sign (lam i z) ↔
            side (if eta i then sign else !sign) (B v (g z) i.castSucc)) := by
    let mu : Fin 2 → E → ℝ := fun i z => B v (g z) i.castSucc
    have hvK : (v : E) ∈ K.vertices := hMK arc v.property
    have hstarK : (K.closedStar v).space ⊆ K.space := space_subset_of_le (fun _ ht => ht.1)
    have hJstarv : J.space ⊆ (K.closedStar v).space := by
      intro z hz
      have hV := space_subset_of_le (K.barycentricDualBlock_antitone
        (Finset.singleton_subset_iff.mpr hvs)) hz
      obtain ⟨w, hw, hzw⟩ := mem_space_iff.mp hV
      obtain ⟨t, ht, hwt⟩ := K.exists_original_star_face_of_vertex_dual_face hvK hw
      exact (K.closedStar v).convexHull_subset_space ht (hwt hzw)
    have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
      rw [← hH (g z)]
      have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
      rw [he, H.apply_symm_apply]
    have hvinj : InjOn (fun z => B v (g z)) (K.closedStar v).space := by
      intro x hx y hy he
      have hxy : (g x : X) = (g y : X) := (B v).injOn ((hB v).1 hx) ((hB v).1 hy) he
      exact (hFg x (hstarK hx)).symm.trans ((congrArg F hxy).trans (hFg y (hstarK hy)))
    have hvcont (i : Fin 2) : ContinuousOn (mu i) J.space :=
      (continuous_apply i.castSucc).comp_continuousOn
        ((B v).continuousOn.comp (hgPL.continuousOn.mono hJK)
          (fun _ hz => (hB v).1 (hJstarv hz)))
    have hvzero (i : Fin 2) : J.space ∩ {z | mu i z = 0} = I i := by
      rw [hIs]
      ext z
      constructor
      · rintro ⟨hz, hzi⟩
        exact ⟨hz, (hsheet i z (hJK hz)).mpr
          (((hB v).2.2.2 i (g z) ((hB v).1 (hJstarv hz))).mpr
            ⟨interior_subset (hJR hz), hzi⟩)⟩
      · rintro ⟨hz, hzi⟩
        exact ⟨hz, (((hB v).2.2.2 i (g z) ((hB v).1 (hJstarv hz))).mp
          ((hsheet i z (hJK hz)).mp hzi)).2⟩
    have hsigns (i : Fin 2) : ∃ eta : Bool,
        if eta then mu i (a i.rev false) < 0 ∧ 0 < mu i (a i.rev true)
          else 0 < mu i (a i.rev false) ∧ mu i (a i.rev true) < 0 := by
      let N := (M (sheet i.rev)).closedStar v
      let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj i.castSucc).prod
        (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
      let ell : E → P2 := fun z => r (B v (g z))
      have hNK : N ≤ K.closedStar v := fun _ hw =>
        ⟨hMK (sheet i.rev) hw.1, hMK (sheet i.rev) hw.2⟩
      have hNz (z : E) (hz : z ∈ N.space) : B v (g z) i.rev.castSucc = 0 := by
        have hzstar := space_subset_of_le hNK hz
        have hzS := space_subset_of_le (show N ≤ M (sheet i.rev) from fun _ hw => hw.1) hz
        exact (((hB v).2.2.2 i.rev (g z) ((hB v).1 hzstar)).mp
          ((hsheet i.rev z (hstarK hzstar)).mp hzS)).2
      have hell : N.AffineOnFaces ell :=
        (show N.AffineOnFaces (fun z => B v (g z)) from
          fun w hw => (hB v).2.1 w (hNK hw)).postcomp r
      have helli : InjOn ell N.space := by
        intro x hx y hy he
        apply hvinj (space_subset_of_le hNK hx) (space_subset_of_le hNK hy)
        have hf0 := congrArg Prod.fst he
        have hf1 := congrArg Prod.snd he
        ext j
        fin_cases i <;> fin_cases j
        · exact hf0
        · exact (hNz x hx).trans (hNz y hy).symm
        · exact hf1
        · exact (hNz x hx).trans (hNz y hy).symm
        · exact hf0
        · exact hf1
      obtain ⟨htf, hst, htc⟩ := hcoface i.rev false
      obtain ⟨huf, hsu, huc⟩ := hcoface i.rev true
      have hsf : s ∈ (M (sheet i.rev)).faces :=
        (M (sheet i.rev)).down_closed htf hst ((M arc).nonempty_of_mem_faces hs)
      have hsN : s ∈ N.faces :=
        ⟨hsf, by simpa only [Finset.insert_eq_of_mem hvs] using hsf⟩
      have htN : T i.rev false ∈ N.faces :=
        ⟨htf, by simpa only [Finset.insert_eq_of_mem (hst hvs)] using htf⟩
      have huN : T i.rev true ∈ N.faces :=
        ⟨huf, by simpa only [Finset.insert_eq_of_mem (hsu hvs)] using huf⟩
      have htu : T i.rev false ≠ T i.rev true :=
        fun he => hab i.rev (congrArg (fun w : Finset E => w.centroid ℝ id) he)
      have hsign := hell.opposite_centroid_signs helli hsN htN huN
        (by simpa using hcard) (by simpa using htc) (by simpa using huc)
        hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
        (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
        (by
          intro z hzs
          have hzstar : z ∈ (K.closedStar v).space :=
            (K.closedStar v).subset_space
              ⟨hMK arc hs, by simpa only [Finset.insert_eq_of_mem hvs] using hMK arc hs⟩ hzs
          have hzA := (harc z (hstarK hzstar)).mp ((M arc).subset_space hs hzs)
          have hz0 := (((hB v).2.2.1 (g z) ((hB v).1 hzstar)).mp hzA).2
          change B v (g z) i.castSucc = 0
          fin_cases i
          · exact hz0.1
          · exact hz0.2)
      change (mu i (a i.rev false) < 0 ∧ 0 < mu i (a i.rev true)) ∨
        (0 < mu i (a i.rev false) ∧ mu i (a i.rev true) < 0) at hsign
      exact hsign.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
    choose eta heta using hsigns
    have hhalfsign (i : Fin 2) (sign : Bool) :
        MapsTo (mu i) (J.space ∩ {z | side sign (lam i z)})
          {y | side (if eta i then sign else !sign) y} := by
      have hh := hJ.signed_halves_of_zero_arc (lam i) (hcont i) (hIball i) (hab i)
        (hzero i) (hqzero i)
        ⟨a i.rev false, haq i.rev false, by
          simpa only [Fin.rev_rev, Bool.false_eq_true, if_false] using hstrict i.rev false⟩
        ⟨a i.rev true, haq i.rev true, by
          simpa only [Fin.rev_rev, if_true] using hstrict i.rev true⟩
      have hd : IsFinitePLBallPair P2 (J.space ∩ {z | side sign (lam i z)})
          ((q ∩ {z | side sign (lam i z)}) ∪ I i) := by
        cases sign
        · exact hh.1
        · change IsFinitePLBallPair P2 (J.space ∩ {z | 0 ≤ lam i z})
            ((q ∩ {z | 0 ≤ lam i z}) ∪ I i)
          rw [union_comm]
          exact hh.2
      have hz : (J.space ∩ {z | side sign (lam i z)}) ∩ {z | mu i z = 0} ⊆
          (q ∩ {z | side sign (lam i z)}) ∪ I i :=
        fun z hz => Or.inr ((hvzero i).subset ⟨hz.1.1, hz.2⟩)
      have hw : a i.rev sign ∈ J.space ∩ {z | side sign (lam i z)} :=
        ⟨hISub i.rev (hRsub i.rev sign (haR i.rev sign)), by
          change side sign (lam i (a i.rev sign))
          simpa only [Fin.rev_rev] using hRside i.rev sign _ (haR i.rev sign)⟩
      have hi := heta i
      cases he : eta i <;> cases sign
      · change MapsTo (mu i) _ (Ici 0)
        exact hd.mapsTo_nonneg_of_zeros_in_boundary (mu i) ((hvcont i).mono inter_subset_left)
          hz ⟨a i.rev false, hw, (show 0 < mu i (a i.rev false) ∧
            mu i (a i.rev true) < 0 from by
              simpa only [he, Bool.false_eq_true, if_false] using hi).1⟩
      · change MapsTo (mu i) _ (Iic 0)
        exact hd.mapsTo_nonpos_of_zeros_in_boundary (mu i) ((hvcont i).mono inter_subset_left)
          hz ⟨a i.rev true, hw, (show 0 < mu i (a i.rev false) ∧
            mu i (a i.rev true) < 0 from by
              simpa only [he, Bool.false_eq_true, if_false] using hi).2⟩
      · change MapsTo (mu i) _ (Iic 0)
        exact hd.mapsTo_nonpos_of_zeros_in_boundary (mu i) ((hvcont i).mono inter_subset_left)
          hz ⟨a i.rev false, hw, (show mu i (a i.rev false) < 0 ∧
            0 < mu i (a i.rev true) from by simpa only [he, if_true] using hi).1⟩
      · change MapsTo (mu i) _ (Ici 0)
        exact hd.mapsTo_nonneg_of_zeros_in_boundary (mu i) ((hvcont i).mono inter_subset_left)
          hz ⟨a i.rev true, hw, (show mu i (a i.rev false) < 0 ∧
            0 < mu i (a i.rev true) from by simpa only [he, if_true] using hi).2⟩
    refine ⟨eta, heta, ?_⟩
    intro i sign z hz
    refine ⟨fun h => hhalfsign i sign ⟨hz, h⟩, ?_⟩
    intro h
    by_cases hside : side sign (lam i z)
    · exact hside
    have hother : side (!sign) (lam i z) := by
      cases sign
      · exact le_of_lt (lt_of_not_ge hside)
      · exact le_of_lt (lt_of_not_ge hside)
    have hw : side (if eta i then !sign else !(!sign)) (mu i z) :=
      hhalfsign i (!sign) ⟨hz, hother⟩
    have hnot : (if eta i then !sign else !(!sign)) = !(if eta i then sign else !sign) := by
      cases eta i <;> rfl
    rw [hnot] at hw
    have hboth (d : Bool) (x : ℝ) (ha : side d x) (hb : side (!d) x) : x = 0 := by
      cases d
      · exact le_antisymm ha hb
      · exact le_antisymm hb ha
    have hmu := hboth (if eta i then sign else !sign) (mu i z) h hw
    have hz0 : lam i z = 0 := ((hzero i).symm.subset ((hvzero i).subset ⟨hz, hmu⟩)).2
    cases sign <;> simp only [side, hz0, le_rfl, if_true, Bool.false_eq_true, if_false]
  refine ⟨p, T, hps, hpR, hJ, hJR, hJreg, hmiss, hJarc, hlinks, hcrossI,
    ?_, ?_, ?_, ?_, hcompare⟩
  · intro i
    refine ⟨hIs i, hIball i, hIunion i, ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, hco, _⟩ := ht i
      exact hco
    · intro sign
      exact ⟨(hcoface i sign).1, (hcoface i sign).2.1, (hcoface i sign).2.2,
        hane i sign, hRball i sign, hRrim i sign, hRcut i sign, hstrict i sign⟩
  · intro eps delta
    let U := rad 0 delta ∪ rad 1 eps
    let O := Q eps delta ∩ q
    have hUQ : U ⊆ Q eps delta := union_subset (hR0Q eps delta) (hR1Q eps delta)
    have hUball : IsFinitePLBallPair ℝ U {a 0 delta, a 1 eps} := by
      have hinter : segment ℝ (a 0 delta) m ∩ segment ℝ m (a 1 eps) = {m} := by
        simpa only [rad, segment_symm (𝕜 := ℝ) (a 0 delta) m] using hRcross eps delta
      have hb := isFinitePLBallPair_two_segments (hane 0 delta) (hane 1 eps).symm hinter
      simpa only [rad, segment_symm (𝕜 := ℝ) (a 0 delta) m] using hb
    have hends : a 0 delta ≠ a 1 eps := by
      intro he
      exact hane 0 delta ((hRcross eps delta).subset
        ⟨haR 0 delta, he.symm ▸ haR 1 eps⟩)
    have hUO : U ∩ O = {a 0 delta, a 1 eps} := by
      apply Subset.antisymm
      · rintro z ⟨hz | hz, _, hzq⟩
        · exact Or.inl ((hRrim 0 delta).subset ⟨hz, hzq⟩)
        · exact Or.inr ((hRrim 1 eps).subset ⟨hz, hzq⟩)
      · rintro z (rfl | rfl)
        · exact ⟨Or.inl (haR 0 delta), hR0Q eps delta (haR 0 delta), haq 0 delta⟩
        · exact ⟨Or.inr (haR 1 eps), hR1Q eps delta (haR 1 eps), haq 1 eps⟩
    obtain ⟨O', hO', hwhole, hinter⟩ := (hQball eps delta).exists_boundary_arc_complement
      hUball subset_union_right hends
    have hOeq : O' = O := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzU : z ∈ U
        · exact (hUO.symm.subset (hinter.subset ⟨hzU, hz⟩)).2
        · exact (hwhole.subset (Or.inr hz)).resolve_right hzU
      · intro z hz
        by_cases hzU : z ∈ U
        · exact hO'.1 (hUO.subset ⟨hzU, hz⟩)
        · exact (hwhole.symm.subset (Or.inl hz)).resolve_left hzU
    have hOball : IsFinitePLBallPair ℝ O {a 0 delta, a 1 eps} := by
      rw [← hOeq]
      exact hO'
    exact ⟨hQball eps delta, hUball, hOball, hUO,
      hQsheet0 eps delta, hQsheet1 eps delta, hRcross eps delta⟩
  · intro eps delta
    have hboth (sign : Bool) {x : ℝ} (hs : side sign x) (ht : side (!sign) x) : x = 0 := by
      cases sign
      · exact le_antisymm hs ht
      · exact le_antisymm ht hs
    have hmidQ (ep de : Bool) : m ∈ Q ep de := by
      refine ⟨hISub 0 (hmI 0).1, ?_, ?_⟩
      · cases ep <;> simp [side, hmzero]
      · cases de <;> simp [side, hmzero]
    refine ⟨?_, ?_, ?_⟩
    · apply Subset.antisymm
      · intro z hz
        have hz1 := hboth delta hz.1.2.2 hz.2.2.2
        apply (hQsheet1 eps delta).subset
        exact ⟨hz.1, ((hIs 1).subset ((hzero 1).subset ⟨hz.1.1, hz1⟩)).2⟩
      · exact fun z hz => ⟨hR1Q eps delta hz, hR1Q eps (!delta) hz⟩
    · apply Subset.antisymm
      · intro z hz
        have hz0 := hboth eps hz.1.2.1 hz.2.2.1
        apply (hQsheet0 eps delta).subset
        exact ⟨hz.1, ((hIs 0).subset ((hzero 0).subset ⟨hz.1.1, hz0⟩)).2⟩
      · exact fun z hz => ⟨hR0Q eps delta hz, hR0Q (!eps) delta hz⟩
    · apply Subset.antisymm
      · intro z hz
        exact hcrossI.subset ⟨(hzero 0).subset ⟨hz.1.1, hboth eps hz.1.2.1 hz.2.2.1⟩,
          (hzero 1).subset ⟨hz.1.1, hboth delta hz.1.2.2 hz.2.2.2⟩⟩
      · rintro z rfl
        exact ⟨hmidQ eps delta, hmidQ (!eps) (!delta)⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨eps, hz⟩ := mem_iUnion.mp hz
      obtain ⟨delta, hz⟩ := mem_iUnion.mp hz
      exact hz.1
    · intro hz
      have hsign (x : ℝ) : ∃ sign : Bool, side sign x := by
        rcases le_total x 0 with hx | hx
        · exact ⟨false, hx⟩
        · exact ⟨true, hx⟩
      obtain ⟨eps, heps⟩ := hsign (lam 0 z)
      obtain ⟨delta, hdelta⟩ := hsign (lam 1 z)
      exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hz, heps, hdelta⟩⟩

end PoincareMT.M76.Dehn
end
