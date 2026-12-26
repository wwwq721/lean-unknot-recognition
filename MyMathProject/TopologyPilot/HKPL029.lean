-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homeomorph.TransferInstance
import Mathlib.Topology.Homotopy.Lifting
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL024
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL028

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionComplementInterior
section
/-!
# The actual interior of a closed ball difference

Project a horizontal finite PL ball to its base and identify
the interior of the closed difference of regular closed sets.
These operations identify the actual open region constructed
by nested spherical excision. See Alexander 1924, p. 7 and
M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

/-- Removing a regular closed set from a closed carrier and
taking closure has precisely the expected open interior.
No manifold or dimension premise is needed for this identity.
See Alexander p. 7 and M76 derivation 247. -/
theorem interior_closure_sdiff_of_closure_interior_eq
    {X : Type*} [TopologicalSpace X] {B s : Set X}
    (hB : IsClosed B) (hs : closure (interior s) = s) :
    interior (closure (B \ s)) = interior B \ s := by
  have hclosed : IsClosed s := hs ▸ isClosed_closure
  have hCB : closure (B \ s) ⊆ B := closure_minimal sdiff_subset hB
  have havoid : closure (B \ s) ⊆ (interior s)ᶜ :=
    closure_minimal (fun _ hx hxi => hx.2 (interior_subset hxi))
      isOpen_interior.isClosed_compl
  have hinter := interior_mono havoid
  rw [interior_compl, hs] at hinter
  apply Subset.antisymm
  · exact fun _ hx => ⟨interior_mono hCB hx, hinter hx⟩
  · exact interior_maximal
      (fun _ hx => subset_closure ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.sdiff hclosed)

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The first-coordinate projection transports a horizontal
finite PL ball to its exact base ball and boundary. Injectivity
is required only on the horizontal carrier.
See Alexander p. 7 and M76 derivation 247. -/
theorem IsFinitePLBallPair.of_prod_singleton {s b : Set E} {z : F}
    (hs : IsFinitePLBallPair V (s ×ˢ {z}) (b ×ˢ {z})) :
    IsFinitePLBallPair V s b := by
  let a : E × F →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  have ha : InjOn a (s ×ˢ {z}) := by
    intro x hx y hy hxy
    exact Prod.ext hxy ((mem_singleton_iff.mp hx.2).trans
      (mem_singleton_iff.mp hy.2).symm)
  have hball := hs.affine_image a ha
  change IsFinitePLBallPair V (Prod.fst '' (s ×ˢ {z}))
    (Prod.fst '' (b ×ˢ {z})) at hball
  simpa only [fst_image_prod _ (singleton_nonempty z)] using hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.AlexanderRegionOpenExcision
section
/-!
# The actual open region in nested Alexander surgery

The region between the two capped spheres is exactly the
outer open region minus the inner closed region. The two
constructed finite PL balls certify its bounded closure and
its literal spherical exterior with the same boundary.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Nested capped regions produce an actual nonempty connected
open region with both required ball certificates. Its identity
as the region between them is proved from the interiors of the
constructed balls. See Alexander p. 7 and M76 derivation 247. -/
theorem alexander_nested_open_region_balls {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1})) :
    IsOpen (V \ closure U) ∧ IsConnected (V \ closure U) ∧
      frontier (V \ closure U) = b ∪ c ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (V \ closure U)) (b ∪ c) ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ (V \ closure U) ×ˢ {1})
        ((b ∪ c) ×ˢ {1}) := by
  have hmodel : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have hRtop := alexander_nested_spherical_ball_excision hdim hb hc hd hbc hbd hcd
    hU hV hUV hVD hUf hVf hUB hVB hUE hVE
  have hR := hRtop.of_prod_singleton
  have hVint : interior (closure V) = V := by
    rw [hVB.interior_eq_sdiff_of_finrank_eq hmodel, ← hVf,
      closure_sdiff_frontier, hV.interior_eq]
  have hRint : interior (closure (closure V \ closure U)) = V \ closure U := by
    rw [interior_closure_sdiff_of_closure_interior_eq isClosed_closure
      (hUB.closure_interior_of_finrank_eq hmodel), hVint]
  have hRcl : closure (V \ closure U) = closure (closure V \ closure U) := by
    rw [← hRint]
    exact hR.closure_interior_of_finrank_eq hmodel
  have hRfront : frontier (V \ closure U) = b ∪ c := by
    rw [← hRint]
    exact hR.frontier_interior_of_finrank_eq hmodel
  have hRconn : IsConnected (V \ closure U) :=
    hRint ▸ hR.isConnected_interior_of_finrank_eq hmodel
  have hUD : closure U ⊆ D := (closure_mono hUV).trans (hVD.trans interior_subset)
  have hO := alexander_nested_spherical_ball_attachment hb hc hd hbc hbd hcd
    hV hUV hUD hUf hVf hUB hVE
  have hUtop : closure U ×ˢ {(1 : ℝ)} ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1) :=
    prod_singleton_one_subset_frontier_cylinder hUD
  have hOeq : (closure U ×ˢ {(1 : ℝ)}) ∪
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) =
      frontier (D ×ˢ Icc (-1 : ℝ) 1) \ (V \ closure U) ×ˢ {1} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hUtop hx, fun hxW => hxW.1.2 hx.1⟩
      · exact ⟨hx.1, fun hxW => hx.2 ⟨hxW.1.1, hxW.2⟩⟩
    · intro hx
      by_cases hxV : x ∈ V ×ˢ {(1 : ℝ)}
      · exact Or.inl ⟨by
          by_contra hxU
          exact hx.2 ⟨⟨hxV.1, hxU⟩, hxV.2⟩, hxV.2⟩
      · exact Or.inr ⟨hx.1, hxV⟩
  refine ⟨hV.sdiff isClosed_closure, hRconn, hRfront, ?_, ?_⟩
  · exact hRcl.symm ▸ hR
  · exact hOeq ▸ hO

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.AlexanderRegionAssembly
section
/-!
# Combining the actual regions after Alexander cap surgery

The planar-cap incidence trichotomy and the constructed
attachment and excision balls produce both sides of the
original sphere. The inductive ball certificates themselves
give the needed connectedness and boundedness of the capped
regions. See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Two capped spheres whose actual regions already have
both finite PL ball certificates yield one actual region
bounded by the uncapped sphere, with both ball certificates
inside the same containing spherical cylinder. The incidence
alternatives and the region topology are derived internally.
See Alexander p. 7 and M76 derivation 247. -/
theorem exists_alexander_uncapped_region_balls {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (hdplane : d ⊆ {x | A x = a})
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : IsCompact D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    ∃ W : Set E, IsOpen W ∧ IsConnected W ∧ frontier W = b ∪ c ∧
      closure W ⊆ interior D ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure W) (b ∪ c) ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ W ×ˢ {1}) ((b ∪ c) ×ˢ {1}) := by
  have hmodel : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have hUreg : interior (closure U) = U := by
    rw [hUB.interior_eq_sdiff_of_finrank_eq hmodel, ← hUf,
      closure_sdiff_frontier, hU.interior_eq]
  have hVreg : interior (closure V) = V := by
    rw [hVB.interior_eq_sdiff_of_finrank_eq hmodel, ← hVf,
      closure_sdiff_frontier, hV.interior_eq]
  have hUc : IsConnected U := hUreg ▸ hUB.isConnected_interior_of_finrank_eq hmodel
  have hVc : IsConnected V := hVreg ▸ hVB.isConnected_interior_of_finrank_eq hmodel
  have hUb : Bornology.IsBounded U := hUB.isCompact.isBounded.subset subset_closure
  have hVb : Bornology.IsBounded V := hVB.isCompact.isBounded.subset subset_closure
  rcases alexander_bounded_region_incidence_open hb hc hbc hbd hcd A v hv hdplane
    hU hV hUb hVb hUc hVc hUf hVf with hinter | hUV | hVU
  · obtain ⟨hWc, hWf, hWB, hWE⟩ := alexander_attached_open_region_balls
      hdim hb hc hd hbd hcd hU hV hUD hVD hUf hVf hinter hUB hVB hUE hVE
      K hK hD hcv hne hKD
    refine ⟨interior (closure U ∪ closure V), isOpen_interior, hWc, hWf,
      ?_, hWB, hWE⟩
    exact (closure_minimal interior_subset (isClosed_closure.union isClosed_closure)).trans
      (union_subset hUD hVD)
  · obtain ⟨hW, hWc, hWf, hWB, hWE⟩ := alexander_nested_open_region_balls
      hdim hb hc hd hbc hbd hcd hU hV hUV hVD hUf hVf hUB hVB hUE hVE
    exact ⟨V \ closure U, hW, hWc, hWf, (closure_mono sdiff_subset).trans hVD, hWB, hWE⟩
  · obtain ⟨hW, hWc, hWf, hWB, hWE⟩ := alexander_nested_open_region_balls
      hdim hc hb hd ((inter_comm _ _).trans hbc) hcd hbd hV hU hVU hUD
      hVf hUf hVB hUB hVE hUE
    rw [union_comm c b] at hWf hWB hWE
    exact ⟨U \ closure V, hW, hWc, hWf, (closure_mono sdiff_subset).trans hUD, hWB, hWE⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.BoundedRegionSphericalTransport
section
/-!+# Finite PL transport on a polyhedral spherical completion

An ambient deformation preserving a containing polyhedron extends
by the identity in one extra coordinate. It preserves the cylinder
frontier and exactly transports its complementary-side expressions.
For a compact convex cylinder this is a polyhedral spherical model.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Universal finite-polyhedron PL regularity survives product
with an identity map. Project the compact carrier, compose on a
finite neighborhood of its projection, and append the unchanged
affine coordinate. See Alexander p. 7 and derivation 247. -/
theorem finitePL_prod_refl_on_finite_polyhedron (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space)
    (L : SimplicialComplex ℝ (E × F)) (hL : L.faces.Finite) :
    FinitePiecewiseAffineOn (H.prodCongr (Homeomorph.refl F) : E × F → E × F)
      L.space := by
  let a : E × F →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  have hcompact : IsCompact (a '' L.space) :=
    (L.isCompact_space_of_finite hL).image a.continuous
  obtain ⟨K, hK, hprojK, _⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed hcompact
      isOpen_univ (subset_univ _)
  have hfirst : FinitePiecewiseAffineOn (H ∘ a) L.space :=
    (hH K hK).comp ((L.affineOnFaces_affine a).finitePiecewiseAffineOn hL)
      (fun x hx => interior_subset (hprojK (mem_image_of_mem a hx)))
  obtain ⟨R, hR, hRL, hfaces⟩ := hfirst
  refine ⟨R, hR, hRL, fun s hs => ?_⟩
  obtain ⟨b, hb⟩ := hfaces s hs
  refine ⟨b.prod (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap, ?_⟩
  intro x hx
  exact congrArg (fun y : E => (y, x.2)) (hb hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Fixing the complement of a set forces an ambient
homeomorphism to preserve the whole set. This supplies the
containing-polyhedron condition for supported deformations.
See Alexander p. 7 and M76 derivation 247. -/
theorem image_eq_self_of_eqOn_compl (H : E ≃ₜ E) {C : Set E}
    (hfix : EqOn H id Cᶜ) : H '' C = C := by
  have hcompl : (H '' C)ᶜ = Cᶜ :=
    (H.image_compl C).symm.trans hfix.image_eq_self
  simpa only [compl_compl] using congrArg (fun s : Set E => sᶜ) hcompl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The product extension preserves the exact cylinder
frontier when the original map preserves its base. Convexity
is not needed for this carrier identity. See derivation 247. -/
theorem image_prod_frontier_of_image_eq (H : E ≃ₜ E) {C : Set E}
    (hC : H '' C = C) (D : Set F) :
    H.prodCongr (Homeomorph.refl F) '' frontier (C ×ˢ D) = frontier (C ×ˢ D) := by
  have hprod : H.prodCongr (Homeomorph.refl F) '' (C ×ˢ D) = C ×ˢ D := by
    change Prod.map H id '' (C ×ˢ D) = C ×ˢ D
    rw [prodMap_image_prod, hC, image_id]
  exact ((H.prodCongr (Homeomorph.refl F)).image_frontier (C ×ˢ D)).trans
    (congrArg frontier hprod)

omit [FiniteDimensional ℝ F] in
/-- The actual product map restricts to a finite PL
self-homeomorphism of the finite cylinder frontier, with its
values on every face retained. See Alexander p. 7 and
M76 derivation 247. -/
theorem exists_finitePL_cylinder_frontier_homeomorph (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space)
    {C : Set E} (hC : H '' C = C) (D : Set F)
    (L : SimplicialComplex ℝ (E × F)) (hL : L.faces.Finite)
    (hLs : L.space = frontier (C ×ˢ D)) :
    ∃ G : frontier (C ×ˢ D) ≃ₜ frontier (C ×ˢ D), G.IsFinitePL ∧
      ∀ x, (G x : E × F) = (H (x : E × F).1, (x : E × F).2) := by
  let P := H.prodCongr (Homeomorph.refl F)
  have hPs : P '' frontier (C ×ˢ D) = frontier (C ×ˢ D) :=
    H.image_prod_frontier_of_image_eq hC D
  have hP : (P.image (frontier (C ×ˢ D))).IsFinitePL := by
    refine ⟨P, ?_, fun _ => rfl⟩
    rw [← hLs]
    exact H.finitePL_prod_refl_on_finite_polyhedron hH L hL
  let G := (P.image (frontier (C ×ˢ D))).trans (Homeomorph.setCongr hPs)
  exact ⟨G, hP.setCongr rfl hPs, fun _ => rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The product extension commutes exactly with the affine
embedding into any fixed horizontal face. This applies to the
surface, cap and either chosen region. See derivation 247. -/
theorem image_prod_refl_face_image (H : E ≃ₜ E) (z : F) (s : Set E) :
    H.prodCongr (Homeomorph.refl F) '' ((fun x : E => (x, z)) '' s) =
      (fun x : E => (x, z)) '' (H '' s) := by
  rw [image_image, image_image]
  rfl

/-- Finite PL ball assertions for the exact complementary
closed side in a cylinder frontier are preserved by the actual
ambient deformation. In the spherical application the original
region and surface lie in the interior of the top face. This
adapter transports a ball certificate; it does not assume an
unbounded Euclidean exterior is a ball. See Alexander p. 7 and
M76 derivation 247. -/
theorem isFinitePLBallPair_cylinderComplement_image_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space)
    {C : Set E} (hC : H '' C = C) (D : Set F) (z : F) (U S : Set E) :
    IsFinitePLBallPair V
        (frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' (H '' U))
        ((fun x : E => (x, z)) '' (H '' S)) ↔
      IsFinitePLBallPair V (frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' U)
        ((fun x : E => (x, z)) '' S) := by
  let P := H.prodCongr (Homeomorph.refl F)
  have hP : ∀ (L : SimplicialComplex ℝ (E × F)), L.faces.Finite →
      FinitePiecewiseAffineOn (P : E × F → E × F) L.space :=
    H.finitePL_prod_refl_on_finite_polyhedron hH
  have hcarrier : P '' (frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' U) =
      frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' (H '' U) := by
    rw [image_sdiff P.injective, H.image_prod_frontier_of_image_eq hC D,
      H.image_prod_refl_face_image]
  have hboundary : P '' ((fun x : E => (x, z)) '' S) =
      (fun x : E => (x, z)) '' (H '' S) := H.image_prod_refl_face_image z S
  rw [← hcarrier, ← hboundary]
  constructor
  · intro hball
    have hpre := hball.preimage_of_finitePL_on_finite_polyhedra P hP
    simpa only [P.preimage_image] using hpre
  · intro hball
    exact hball.image_of_finitePL_on_finite_polyhedra P hP

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionPullback
section
/-!
# Pulling back the actual inductive region

An ambient finite PL deformation preserving the containing
polyhedron transports a region's closure, frontier and both
ball certificates back to the original sphere. Its spherical
exterior is transported by the same map times the identity.
See Alexander 1924, pp. 7--8 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull back both certificates of the same actual open
region through the supplied ambient map. The containing
polyhedron and its interior are preserved exactly.
See Alexander pp. 7--8 and M76 derivation 247. -/
theorem pullback_spherical_region_balls (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space)
    {D U S : Set E} (hHD : H '' D = D)
    (hU : IsOpen U) (hUD : closure U ⊆ interior D)
    (hUf : frontier U = H '' S)
    (hUB : IsFinitePLBallPair F (closure U) (H '' S))
    (hUE : IsFinitePLBallPair F
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((H '' S) ×ˢ {1})) :
    IsOpen (H ⁻¹' U) ∧ frontier (H ⁻¹' U) = S ∧
      closure (H ⁻¹' U) ⊆ interior D ∧
      IsFinitePLBallPair F (closure (H ⁻¹' U)) S ∧
      IsFinitePLBallPair F
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ (H ⁻¹' U) ×ˢ {1}) (S ×ˢ {1}) := by
  have hpreD : H ⁻¹' D = D := by
    exact (congrArg (fun s : Set E => H ⁻¹' s) hHD.symm).trans (H.preimage_image D)
  have hpreInt : H ⁻¹' interior D = interior D := by
    rw [H.preimage_interior, hpreD]
  have hpreBound : closure (H ⁻¹' U) ⊆ interior D := by
    rw [← H.preimage_closure]
    exact (preimage_mono hUD).trans hpreInt.subset
  have hpreFront : frontier (H ⁻¹' U) = S := by
    rw [← H.preimage_frontier, hUf, H.preimage_image]
  have hB := hUB.preimage_of_finitePL_on_finite_polyhedra H hH
  rw [H.preimage_closure, H.preimage_image] at hB
  have hEiff := H.isFinitePLBallPair_cylinderComplement_image_iff (V := F)
    hH hHD (Icc (-1 : ℝ) 1) (1 : ℝ) (H ⁻¹' U) S
  simp only [← Set.prod_singleton, H.image_preimage] at hEiff
  exact ⟨hU.preimage H.continuous, hpreFront, hpreBound, hB, hEiff.mp hUE⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.AlexanderRegionDeformedAssembly
section
/-!
# Uncapping the actual deformed inductive regions

Pull each certified inductive region back through its own
actual surgery map, then apply the proved bounded-region
assembly. The universal finite PL certificates retain the
entire balls and the same containing spherical cylinder.
See Alexander 1924, pp. 7--8 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The two actual deformed capped regions supply both ball
certificates for an actual region bounded by the original
uncapped sphere. Each supplied ambient map is used unchanged
for the inverse transport. See Alexander pp. 7--8 and
M76 derivation 247. -/
theorem exists_alexander_region_balls_of_deformed_caps {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (hdplane : d ⊆ {x | A x = a})
    (H G : E ≃ₜ E)
    (hH : ∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) L.space)
    (hG : ∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
      FinitePiecewiseAffineOn (G : E → E) L.space)
    (hHD : H '' D = D) (hGD : G '' D = D)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = H '' (b ∪ d)) (hVf : frontier V = G '' (c ∪ d))
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (H '' (b ∪ d)))
    (hVB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure V) (G '' (c ∪ d)))
    (hUE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((H '' (b ∪ d)) ×ˢ {1}))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((G '' (c ∪ d)) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : IsCompact D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    ∃ W : Set E, IsOpen W ∧ IsConnected W ∧ frontier W = b ∪ c ∧
      closure W ⊆ interior D ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure W) (b ∪ c) ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ W ×ˢ {1}) ((b ∪ c) ×ˢ {1}) := by
  obtain ⟨hU', hUf', hUD', hUB', hUE'⟩ :=
    H.pullback_spherical_region_balls hH hHD hU hUD hUf hUB hUE
  obtain ⟨hV', hVf', hVD', hVB', hVE'⟩ :=
    G.pullback_spherical_region_balls hG hGD hV hVD hVf hVB hVE
  exact exists_alexander_uncapped_region_balls hdim hb hc hd hbc hbd hcd
    A v hv hdplane hU' hV' hUD' hVD' hUf' hVf' hUB' hVB' hUE' hVE'
    K hK hD hcv hne hKD

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.AlexanderRegionCertificates
section
/-!
# Actual paired region certificates for Alexander induction

The property retains one literal open bounded region and the
complete complementary closed side in a fixed outer cylinder.
The actual same-map cap reconstruction preserves this property.
See Alexander 1924, pp. 6--8 and M76 derivations 247 and 278c.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual open region of a surface has both finite PL
three-ball certificates inside one prescribed outer region.
The second ball is the literal closed complementary side
in that outer cylinder's frontier. See Alexander pp. 7--8
and M76 derivation 278c. -/
def HasAlexanderRegionBalls (S C : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ frontier U = S ∧
    closure U ⊆ interior C ∧
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) S ∧
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) (S ×ˢ {1})

variable [FiniteDimensional ℝ E]

/-- Two actual same-map capped region certificates give
the uncapped certificate in that same outer body. The
checked reconstruction derives all bounded-region incidence
internally. See Alexander pp. 7--8 and M76 derivation 278c. -/
theorem HasAlexanderRegionBalls.of_deformed_caps {b c d rim C : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b rim)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c rim)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d rim)
    (hbc : b ∩ c = rim) (hbd : b ∩ d = rim) (hcd : c ∩ d = rim)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (hdplane : d ⊆ {x | A x = a})
    (H G : E ≃ₜ E)
    (hH : ∀ K : SimplicialComplex ℝ E, K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space)
    (hG : ∀ K : SimplicialComplex ℝ E, K.faces.Finite →
      FinitePiecewiseAffineOn (G : E → E) K.space)
    (hHC : H '' C = C) (hGC : G '' C = C)
    (hleft : HasAlexanderRegionBalls (H '' (b ∪ d)) C)
    (hright : HasAlexanderRegionBalls (G '' (c ∪ d)) C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hC : IsCompact C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hKC : K.space = C) : HasAlexanderRegionBalls (b ∪ c) C := by
  obtain ⟨U, hU, _, hUf, hUC, hUB, hUE⟩ := hleft
  obtain ⟨V, hV, _, hVf, hVC, hVB, hVE⟩ := hright
  exact exists_alexander_region_balls_of_deformed_caps hdim hb hc hd hbc hbd hcd
    A v hv hdplane H G hH hG hHC hGC hU hV hUC hVC hUf hVf hUB hVB hUE hVE
    K hK hC hcv hne hKC

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.TerminalHeightRegionBalls
section
/-!
# Both actual region balls after terminal height attachment

The two bounded height fillings and their literal spherical
exteriors give the four ball certificates for protected
excision. Their complete shared disk determines both surface
side disks internally. The resulting region is the interior
of the actual union, in the same prescribed outer cylinder.
See Alexander 1924, pp. 6--8 and M76 derivation 248g.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Join lower and upper actual height fillings and their
certified exteriors into the two region balls for the original
whole surface. The witness region is the interior of their
literal union, and the exterior remains in the prescribed
original cylinder. See Alexander pp. 6--8 and derivation248g. -/
theorem HasAlexanderRegionBalls.of_height_cut_contact
    {B T s d C : Set E} (A : E → ℝ) {c : ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (d ∪ (s ∩ {x | A x ≤ c})))
    (hT : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) T (d ∪ (s ∩ {x | c ≤ A x})))
    (hBE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {1})
      ((d ∪ (s ∩ {x | A x ≤ c})) ×ˢ {(1 : ℝ)}))
    (hTE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1})
      ((d ∪ (s ∩ {x | c ≤ A x})) ×ˢ {(1 : ℝ)}))
    (hd : IsFinitePLBallPair (ℝ × ℝ) d (s ∩ {x | A x = c}))
    (hdplane : d ⊆ {x | A x = c}) (hdcontact : d ∩ s = s ∩ {x | A x = c})
    (hBbelow : B ⊆ {x | A x ≤ c}) (hTabove : T ⊆ {x | c ≤ A x})
    (hTcut : T ∩ {x | A x = c} = d)
    (hlower : (s ∩ {x | A x < c}).Nonempty)
    (hupper : (s ∩ {x | c < A x}).Nonempty)
    (hBC : B ⊆ interior C) (hTC : T ⊆ interior C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hC : IsCompact C) (hCcv : Convex ℝ C) (hCne : (interior C).Nonempty)
    (hKC : K.space = C) : HasAlexanderRegionBalls s C := by
  let b := s ∩ {x | A x ≤ c}
  let t := s ∩ {x | c ≤ A x}
  let q := s ∩ {x | A x = c}
  have hmodel : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have hmodel3 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hbd : b ∩ d = q := by
    apply Subset.antisymm
    · exact fun _ hx => hdcontact.subset ⟨hx.2, hx.1.1⟩
    · intro x hx
      have hxc : A x = c := hx.2
      exact ⟨⟨hx.1, hxc.le⟩, hd.1 hx⟩
  have htd : t ∩ d = q := by
    apply Subset.antisymm
    · exact fun _ hx => hdcontact.subset ⟨hx.2, hx.1.1⟩
    · intro x hx
      have hxc : A x = c := hx.2
      exact ⟨⟨hx.1, hxc.symm.le⟩, hd.1 hx⟩
  have hB' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (b ∪ d) := by
    simpa only [b, union_comm] using hB
  have hT' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) T (t ∪ d) := by
    simpa only [t, union_comm] using hT
  have hbout : ((b ∪ d) \ d).Nonempty := by
    obtain ⟨x, hxs, hxc⟩ := hlower
    change A x < c at hxc
    exact ⟨x, Or.inl ⟨hxs, hxc.le⟩, fun hx => hxc.ne (hdplane hx)⟩
  have htout : ((t ∪ d) \ d).Nonempty := by
    obtain ⟨x, hxs, hcx⟩ := hupper
    change c < A x at hcx
    exact ⟨x, Or.inl ⟨hxs, hcx.le⟩, fun hx => hcx.ne' (hdplane hx)⟩
  have hside {R w : Set E}
      (hR : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) R (w ∪ d))
      (hwd : w ∩ d = q) (hout : ((w ∪ d) \ d).Nonempty) :
      IsFinitePLBallPair (ℝ × ℝ) w q := by
    have h := hR.boundary_disk_complement hmodel3 hd subset_union_right hout
    change IsFinitePLBallPair (ℝ × ℝ) ((w ∪ d) \ (d \ q)) q at h
    have hremain : (w ∪ d) \ (d \ q) = w := by
      ext x
      have hwdx : (x ∈ w ∧ x ∈ d) ↔ x ∈ q := Set.ext_iff.mp hwd x
      change ((x ∈ w ∨ x ∈ d) ∧ ¬ (x ∈ d ∧ x ∉ q)) ↔ x ∈ w
      tauto
    rwa [hremain] at h
  have hb := hside hB' hbd hbout
  have ht := hside hT' htd htout
  have hBT : B ∩ T = d := inter_eq_of_height_separation A hBbelow hTabove hTcut
    (subset_union_left.trans hB.1)
  have hclB : closure (interior B) = B := hB'.closure_interior_of_finrank_eq hmodel
  have hclT : closure (interior T) = T := hT'.closure_interior_of_finrank_eq hmodel
  have hBf : frontier (interior B) = b ∪ d := hB'.frontier_interior_of_finrank_eq hmodel
  have hTf : frontier (interior T) = t ∪ d := hT'.frontier_interior_of_finrank_eq hmodel
  have hBcl : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (interior B)) (b ∪ d) := by
    rwa [hclB]
  have hTcl : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (interior T)) (t ∪ d) := by
    rwa [hclT]
  have hBE' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {1}) ((b ∪ d) ×ˢ {(1 : ℝ)}) := by
    simpa only [b, union_comm] using hBE
  have hTE' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1}) ((t ∪ d) ×ˢ {(1 : ℝ)}) := by
    simpa only [t, union_comm] using hTE
  have hcover : b ∪ t = s := by
    ext x
    have h := le_total (A x) c
    change ((x ∈ s ∧ A x ≤ c) ∨ (x ∈ s ∧ c ≤ A x)) ↔ x ∈ s
    tauto
  obtain ⟨hconn, hfront, hbody, hext⟩ := alexander_attached_open_region_balls
    hdim hb ht hd hbd htd isOpen_interior isOpen_interior
    (hclB.symm ▸ hBC) (hclT.symm ▸ hTC) hBf hTf
    (by rwa [hclB, hclT]) hBcl hTcl hBE' hTE' K hK hC hCcv hCne hKC
  simp only [hclB, hclT, hcover] at hconn hfront hbody hext
  have hcontain : closure (interior (B ∪ T)) ⊆ interior C :=
    (closure_minimal interior_subset (hB.isCompact.isClosed.union hT.isCompact.isClosed)).trans
      (union_subset hBC hTC)
  exact ⟨interior (B ∪ T), isOpen_interior, hconn, hfront, hcontain, hbody, hext⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.FiniteClosedCoverLipschitz
section
/-!
# Lipschitz bounds on finite closed covers of convex sets

Finite closed pieces give a uniform local increment bound, and
the one-dimensional fencing inequality propagates it along
segments. This controls the PL deformations in Alexander 1924,
p. 7; see M76 derivation 143.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology NNReal

/-- A right-local increment bound on an interval controls the
distance between its endpoints. No derivative of the map is
required. See M76 derivation 143. -/
theorem dist_endpoints_le_of_local_right_bound {F : Type*} [PseudoMetricSpace F]
    {f : ℝ → F} {a b C : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hlocal : ∀ x ∈ Ico a b, ∀ᶠ y in 𝓝[>] x, dist (f y) (f x) ≤ C * (y - x)) :
    dist (f b) (f a) ≤ C * (b - a) := by
  have hB (x : ℝ) : HasDerivAt (fun t : ℝ => C * (t - a)) C x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul C
  apply image_le_of_liminf_slope_right_le_deriv_boundary
    (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const)) (by simp) (by fun_prop)
    (fun x _ => (hB x).hasDerivWithinAt) ?_ ⟨hab, le_rfl⟩
  intro x hx r hr
  apply Filter.Eventually.frequently
  filter_upwards [hlocal x hx, self_mem_nhdsWithin] with y hy hyx
  have hpos : 0 < y - x := sub_pos.mpr hyx
  have htri := dist_triangle (f y) (f x) (f a)
  rw [slope_def_field]
  apply lt_of_le_of_lt ((div_le_iff₀ hpos).mpr ?_) hr
  change dist (f y) (f a) - dist (f x) (f a) ≤ C * (y - x)
  linarith

/-- A continuous map on a convex set with one fixed Lipschitz
bound for every sufficiently local increment has the same bound
globally. See M76 derivation 143. -/
theorem Convex.lipschitzOnWith_of_local_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {s : Set E} {f : E → F} {K : ℝ≥0} (hs : Convex ℝ s) (hf : ContinuousOn f s)
    (hlocal : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) ≤ K * dist y x) :
    LipschitzOnWith K f s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let a : ℝ → E := AffineMap.lineMap y x
  have hac : Continuous a := (lipschitzWith_lineMap y x).continuous
  have ham : MapsTo a (Icc (0 : ℝ) 1) s := hs.mapsTo_lineMap hy hx
  have hfac : ContinuousOn (f ∘ a) (Icc (0 : ℝ) 1) :=
    hf.comp hac.continuousOn ham
  have hb := dist_endpoints_le_of_local_right_bound zero_le_one hfac
    (C := (K : ℝ) * dist x y) (fun t ht => ?_)
  · simpa [a] using hb
  have htm : a t ∈ s := ham (Ico_subset_Icc_self ht)
  have hev := (hac.continuousWithinAt.tendsto_nhdsWithin ham) (hlocal (a t) htm)
  have hev' : ∀ᶠ z in 𝓝[>] t, dist (f (a z)) (f (a t)) ≤ K * dist (a z) (a t) :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht) hev
  filter_upwards [hev', self_mem_nhdsWithin] with z hz hzt
  change dist (f (a z)) (f (a t)) ≤ (K : ℝ) * dist x y * (z - t)
  have hd : dist (a z) (a t) = (z - t) * dist x y := by
    rw [show a = AffineMap.lineMap y x from rfl, dist_lineMap_lineMap,
      Real.dist_eq, abs_of_pos (sub_pos.mpr hzt), dist_comm y x]
  calc
    _ ≤ (K : ℝ) * dist (a z) (a t) := hz
    _ = _ := by rw [hd]; ring

/-- A continuous map with a common Lipschitz bound on a finite
closed cover of a convex set has that bound on the entire set.
The covering pieces themselves need not be convex.
See Hudson pp. 15--19 and M76 derivation 143. -/
theorem Convex.lipschitzOnWith_of_finite_closed_cover {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F] [Finite ι]
    {s : Set E} {f : E → F} {K : ℝ≥0} (hs : Convex ℝ s) (hf : ContinuousOn f s)
    (u : ι → Set E) (hu : ∀ i, IsClosed (u i)) (hcover : s ⊆ ⋃ i, u i)
    (hbound : ∀ i, LipschitzOnWith K f (s ∩ u i)) : LipschitzOnWith K f s := by
  apply hs.lipschitzOnWith_of_local_bound hf
  intro x hx
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ u i → x ∈ u i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hxi : x ∈ u i
    · exact Filter.Eventually.of_forall fun _ _ => hxi
    · have he : ∀ᶠ y in 𝓝 x, y ∉ u i := (hu i).isOpen_compl.mem_nhds hxi
      exact he.mono fun _ hy hyi => (hy hyi).elim
  have hall' : ∀ᶠ y in 𝓝[s] x, ∀ i, y ∈ u i → x ∈ u i := nhdsWithin_le_nhds hall
  filter_upwards [hall', self_mem_nhdsWithin] with y hy hys
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover hys)
  exact (hbound i).dist_le_mul y ⟨hys, hyi⟩ x ⟨hx, hy i hyi⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLLipschitz
section
/-!
# Lipschitz bounds for finite PL maps on convex carriers

Bound the finitely many affine linear parts and apply closed-cover
gluing. This provides quantitative control for small PL deformations.
See Hudson 1969, pp. 15--19, Alexander 1924, p. 7 and
M76 derivation 143.
-/

set_option autoImplicit false

open Set Geometry
open scoped NNReal BigOperators

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map affine on a finite complex with convex carrier has
a finite Lipschitz constant on that carrier. No ambient dimension
or nonemptiness assumption is needed. See M76 derivation 143. -/
theorem AffineOnFaces.exists_lipschitzOnWith {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.AffineOnFaces f) (hK : K.faces.Finite) (hcv : Convex ℝ K.space) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K.space := by
  classical
  let := hK.fintype
  choose a ha using fun s : K.faces => hf s.val s.property
  let L : ℝ≥0 := ∑ s : K.faces, ‖(a s).contLinear‖₊
  refine ⟨L, hcv.lipschitzOnWith_of_finite_closed_cover (hf.continuousOn hK)
    (fun s : K.faces => convexHull ℝ (s.val : Set E))
    (fun s => s.val.finite_toSet.isClosed_convexHull ℝ) ?_ ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩
  · intro s
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [ha s hx.2, ha s hy.2, dist_eq_norm, dist_eq_norm]
    have heq : (a s).contLinear (x - y) = a s x - a s y :=
      (a s).contLinear_map_vsub x y
    rw [← heq]
    have hL : ‖(a s).contLinear‖ ≤ (L : ℝ) := by
      have hL' : ‖(a s).contLinear‖₊ ≤ L :=
        Finset.single_le_sum (f := fun i : K.faces => ‖(a i).contLinear‖₊)
          (fun _ _ => bot_le) (Finset.mem_univ s)
      exact_mod_cast hL'
    exact ((a s).contLinear.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

end Geometry.SimplicialComplex

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite piecewise-affine map on a convex set is Lipschitz
on that set. See Hudson pp. 15--19 and M76 derivation 143. -/
theorem FinitePiecewiseAffineOn.exists_lipschitzOnWith {f : E → F} {s : Set E}
    (hf : FinitePiecewiseAffineOn f s) (hcv : Convex ℝ s) :
    ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  exact hfaces.exists_lipschitzOnWith hK hcv

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.ZeroExtensionLipschitz
section
/-!
# Zero extension of frontier-zero Lipschitz maps

Closed pasting and a two-piece Lipschitz estimate preserve the
same constant after extension by zero. See the supported
deformations in Alexander 1924, p. 7 and M76 derivation 143.
-/

set_option autoImplicit false

open Set
open scoped NNReal

/-- Extending a Lipschitz map on a closed set by zero preserves
its constant if the entire frontier is zero. The ambient domain
is a real normed vector space; the closed set need not be convex.
See M76 derivation 143. -/
theorem LipschitzOnWith.indicator_of_eq_zero_frontier {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {s : Set E} {f : E → F} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
    (hs : IsClosed s) (hzero : ∀ x ∈ frontier s, f x = 0) :
    LipschitzWith L (s.indicator f) := by
  classical
  have hc : Continuous (s.indicator f) := continuous_indicator hzero (by
    rw [hs.closure_eq]
    exact hf.continuousOn)
  have hfix : EqOn (s.indicator f) (fun _ => 0) (closure sᶜ) := by
    intro x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, hzero x]
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hxs, hx⟩
    · exact indicator_of_notMem hxs f
  apply lipschitzOnWith_univ.mp
  apply convex_univ.lipschitzOnWith_of_finite_closed_cover hc.continuousOn
    (fun i : Bool => if i then s else closure sᶜ) ?_ ?_ ?_
  · intro i
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact isClosed_closure
    · exact hs
  · intro x _
    by_cases hx : x ∈ s
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, subset_closure hx⟩
  · intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    cases i
    · rw [hfix hx.2, hfix hy.2, dist_self]
      exact mul_nonneg L.coe_nonneg dist_nonneg
    · rw [indicator_of_mem (show x ∈ s from hx.2), indicator_of_mem (show y ∈ s from hy.2)]
      exact hf.dist_le_mul x hx.2 y hy.2
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SmallSupportedPLDeformation
section
/-!
# Small supported deformations of convex finite polyhedra

A finite PL displacement vanishing on the full frontier gives,
for every sufficiently small signed parameter, an ambient
homeomorphism preserving the carrier and finite PL on it.
See Alexander 1924, p. 7, Hudson 1969, pp. 15--19 and
M76 derivation 143.
-/

set_option autoImplicit false

open Set Geometry
open scoped NNReal

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A frontier-zero finite PL displacement on a convex carrier
gives small ambient homeomorphisms fixing the complement of the
carrier interior. Each restricts to a finite PL self-homeomorphism
with the prescribed displacement formula. See derivation 143. -/
theorem FinitePiecewiseAffineOn.exists_small_supported_deformation
    {f : E → E} {C : Set E} (hf : FinitePiecewiseAffineOn f C) (hcv : Convex ℝ C)
    (hzero : ∀ x ∈ frontier C, f x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε →
      ∃ H : E ≃ₜ E, (∀ x ∈ C, H x = x + t • f x) ∧
        (∀ x, x ∉ interior C → H x = x) ∧ H '' C = C ∧
        ∃ e : C ≃ₜ C, e.IsFinitePL ∧ ∀ x : C, (e x : E) = H x := by
  classical
  have hfcopy := hf
  obtain ⟨K, hK, hKC, hfaces⟩ := hfcopy
  have hCc : IsClosed C := by
    rw [← hKC]
    exact (K.isCompact_space_of_finite hK).isClosed
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith hcv
  have hu := hL.indicator_of_eq_zero_frontier hCc hzero
  let ε : ℝ := ((L : ℝ) + 1)⁻¹ / 2
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos (inv_pos.mpr hpos) (by norm_num)
  have heq : ε * ((L : ℝ) + 1) = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hεL : ε * (L : ℝ) < 1 := by nlinarith
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hsmall : ‖t‖₊ * L < 1 := by
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact (mul_le_mul_of_nonneg_right ht L.coe_nonneg).trans_lt hεL
  have hscale : LipschitzWith (‖t‖₊ * L) (fun x => t • C.indicator f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hu.norm_sub_le x y) (norm_nonneg t)).trans_eq
      (mul_assoc _ _ _).symm
  obtain ⟨H, hH⟩ := hscale.exists_homeomorph_add hsmall
  have hformula (x : E) (hx : x ∈ C) : H x = x + t • f x := by
    rw [hH, indicator_of_mem hx]
  have hfix (x : E) (hx : x ∉ interior C) : H x = x := by
    have hz : C.indicator f x = 0 := by
      by_cases hxC : x ∈ C
      · rw [indicator_of_mem hxC]
        exact hzero x ⟨subset_closure hxC, hx⟩
      · exact indicator_of_notMem hxC f
    rw [hH, hz, smul_zero, add_zero]
  have hmem (x : E) : H x ∈ C ↔ x ∈ C := by
    constructor
    · intro hx
      by_contra hn
      rw [hfix x (fun hi => hn (interior_subset hi))] at hx
      exact hn hx
    · intro hx
      by_contra hn
      have he : H x = x := H.injective (hfix (H x) (fun hi => hn (interior_subset hi)))
      exact hn (he.symm ▸ hx)
  have himage : H '' C = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).mpr hy
    · intro hx
      refine ⟨H.symm x, (hmem (H.symm x)).mp ?_, H.apply_symm_apply x⟩
      rwa [H.apply_symm_apply]
  let e : C ≃ₜ C := (H.image C).trans (Homeomorph.setCongr himage)
  refine ⟨H, hformula, hfix, himage, e, ?_, fun _ => rfl⟩
  refine ⟨fun x => x + t • f x, ⟨K, hK, hKC, ?_⟩, fun x => hformula x x.property⟩
  intro s hs
  obtain ⟨a, ha⟩ := hfaces s hs
  refine ⟨ContinuousAffineMap.id ℝ E + t • a, ?_⟩
  intro x hx
  change x + t • f x = x + t • a x
  rw [ha hx]

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.General.ZeroChargePairedCapStep
section
/-!
# Continue a height cap and its literal exterior together

A single finite PL cylinder chart supplies the complete surface
sections. A supported vertical displacement, equal to the required
height increment on the whole disk, transports both the lower ball
and its exterior in the same prescribed cylinder. This is the
small-deformation implementation of M76 derivation 321, using the
joint map of derivation 316 for Alexander 1924, pp. 6--8.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.ZeroChargeJoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual disk at one height, using the same joint map at
every height. See M76 derivations 316 and 321. -/
def cylinderSlice {D : Set (E × ℝ)} (e : D ≃ₜ D) (d : Set E) (t : ℝ) :
    Set (E × ℝ) :=
  {z | ∃ p : D, (p : E × ℝ).1 ∈ d ∧ (p : E × ℝ).2 = t ∧ (e p : E × ℝ) = z}

/-- One actual lower filling and its literal complementary ball,
with the complete boundary and the below-height invariant retained.
See Alexander pp. 6--8 and M76 derivation 321. -/
def HasPairedHeightCap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S C d : Set F) (A : F → ℝ) (c : ℝ) : Prop :=
  ∃ B : Set F,
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (d ∪ (S ∩ {x | A x ≤ c})) ∧
    B ⊆ interior C ∧ B ⊆ {x | A x ≤ c} ∧
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {1})
      ((d ∪ (S ∩ {x | A x ≤ c})) ×ˢ {(1 : ℝ)})

/-- The concrete joint cylinder chart admits a uniform ordinary
height step for both cap certificates. The supported cutoff and
ambient conjugate are constructed internally. In particular the
input contains no complementary-ball or cap-deformation supplier.
See Alexander pp. 6--8 and derivations 316 and 321. -/
theorem exists_paired_height_cap_step
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    {r : ℝ} (hr : 0 < r)
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.IsFinitePL)
    (hheight : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (hstart : ∀ p : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)),
      (p : E × ℝ).2 = 0 → e p = p)
    {S C : Set (E × ℝ)} {d q : Set E}
    (hd : IsCompact d) (hdK : d ⊆ interior K.space)
    (hdC : ∀ x ∈ d, (x, (0 : ℝ)) ∈ interior C) (hqd : q ⊆ d)
    (hsection : ∀ p, (e p : E × ℝ) ∈ S ↔ (p : E × ℝ).1 ∈ q)
    (hband : S ∩ {p | p.2 ∈ Icc (-r) r} ⊆ K.space ×ˢ Icc (-r) r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε → a ≤ b →
        HasPairedHeightCap S C (cylinderSlice e d a) Prod.snd a →
          HasPairedHeightCap S C (cylinderSlice e d b) Prod.snd b := by
  classical
  let D : Set (E × ℝ) := K.space ×ˢ Icc (-r) r
  have hDcompact : IsCompact D := (K.isCompact_space_of_finite hK).prod isCompact_Icc
  have hDcv : Convex ℝ D := hcv.prod (convex_Icc (-r) r)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_Icc (show -r < r by linarith)
  obtain ⟨R, hR, hRprod, _⟩ := K.exists_finite_triangulation_prod J hK hJ
  have hRD : R.space = D := by rw [hRprod, hJI]
  obtain ⟨H, hHS, _, _, _, _, _, hHe, _⟩ := he.exists_interior_chart rfl
  let U : Set (E × ℝ) := H.source ∩ H ⁻¹' interior C
  have hU : IsOpen U := H.isOpen_inter_preimage isOpen_interior
  have hUinside : U ⊆ interior D := by
    intro p hp
    exact hHS.subset hp.1
  have hbase : d ×ˢ {(0 : ℝ)} ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    have hpD : (x, (0 : ℝ)) ∈ D :=
      ⟨interior_subset (hdK hx), by constructor <;> linarith⟩
    refine ⟨?_, ?_⟩
    · rw [hHS]
      change (x, (0 : ℝ)) ∈ interior (K.space ×ˢ Icc (-r) r)
      rw [interior_prod_eq, interior_Icc]
      exact ⟨hdK hx, by constructor <;> linarith⟩
    · change H (x, (0 : ℝ)) ∈ interior C
      rw [hHe ⟨(x, 0), hpD⟩, hstart ⟨(x, 0), hpD⟩ rfl]
      exact hdC x hx
  obtain ⟨u, v, _, hv, hdu, h0v, huv⟩ :=
    generalized_tube_lemma hd isCompact_singleton hU hbase
  obtain ⟨η, hη, hηv⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton 0))
  have hstrip : d ×ˢ Icc (-η / 2) (η / 2) ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    apply huv
    refine ⟨hdu hx, hηv ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have habs : |t| ≤ η / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    exact habs.trans_lt (by linarith)
  obtain ⟨g, L, hL, hLU, hg, hgunit, hgoff, hgcont, _, hgbound, _⟩ :=
    SimplicialComplex.exists_locallyPL_supported_graph_extension
      (hd.prod isCompact_Icc) hU hstrip
  let σ : E × ℝ → ℝ := fun p => (g p).1
  have hσL : FinitePiecewiseAffineOn σ L.space :=
    hg.postcomp (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).toContinuousAffineMap
  have hσoff (p : E × ℝ) (hp : p ∉ L.space) : σ p = 0 := by
    dsimp [σ]
    rw [hgoff p hp]
    rfl
  have hσD : FinitePiecewiseAffineOn σ D := by
    rw [← hRD]
    exact hσL.on_finite_polyhedron_of_eq_affine_off hgcont.fst
      (ContinuousAffineMap.const ℝ (E × ℝ) (0 : ℝ)) hσoff R hR
  let f : E × ℝ → E × ℝ := fun p => (0, σ p)
  have hf : FinitePiecewiseAffineOn f D := by
    have hz : FinitePiecewiseAffineOn (fun _ : E × ℝ => (0 : E)) D := by
      rw [← hRD]
      exact (R.affineOnFaces_affine
        (ContinuousAffineMap.const ℝ (E × ℝ) (0 : E))).finitePiecewiseAffineOn hR
    exact hz.prod_mk hσD
  have hfzero (p : E × ℝ) (hp : p ∈ frontier D) : f p = 0 := by
    have hpL : p ∉ L.space := fun h => hp.2 (hUinside (hLU h))
    simp only [f, hσoff p hpL, Prod.mk_zero_zero]
  obtain ⟨ε₀, hε₀, hsmall⟩ := hf.exists_small_supported_deformation hDcv hfzero
  let ε := min (r / 2) (min (η / 2) (ε₀ / 4))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε ≤ r / 2 := min_le_left _ _
  have hεη : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεsmall : ε ≤ ε₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, by linarith, ?_⟩
  intro a b ha hb hab hcap
  let δ := b - a
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have hδsmall : |δ| ≤ ε₀ := by
    rw [abs_of_nonneg hδ]
    have ha' := (abs_le.mp ha).1
    have hb' := (abs_le.mp hb).2
    dsimp [δ]
    linarith
  have haI : a ∈ Icc (-r) r := by
    obtain ⟨hal, hau⟩ := abs_le.mp ha
    constructor <;> linarith
  have hbI : b ∈ Icc (-r) r := by
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    constructor <;> linarith
  obtain ⟨T, hT, hTfix, _, tD, htD, htDval⟩ := hsmall δ hδsmall
  have hTformula (p : E × ℝ) : T p = (p.1, p.2 + δ * σ p) := by
    by_cases hp : p ∈ D
    · rw [hT p hp]
      apply Prod.ext
      · change p.1 + δ • (0 : E) = p.1
        simp
      · rfl
    · have hpL : p ∉ L.space := fun h => hp (interior_subset (hUinside (hLU h)))
      rw [hTfix p (fun hi => hp (interior_subset hi)), hσoff p hpL]
      simp
  have hTfirst (p : E × ℝ) : (T p).1 = p.1 := by rw [hTformula]
  have htDfirst (p : D) : (tD p : E × ℝ).1 = (p : E × ℝ).1 :=
    (congrArg Prod.fst (htDval p)).trans (hTfirst p)
  have hToff (p : E × ℝ) (hp : p ∉ L.space) : T p = p := by
    rw [hTformula, hσoff p hp]
    simp
  have hTunit (x : E) (hx : x ∈ d) : T (x, a) = (x, b) := by
    have haη : a ∈ Icc (-η / 2) (η / 2) := by
      obtain ⟨hal, hau⟩ := abs_le.mp (ha.trans hεη)
      constructor <;> linarith
    have hσone : σ (x, a) = 1 := congrArg Prod.fst (hgunit ⟨hx, haη⟩)
    rw [hTformula, hσone]
    congr 1
    dsimp [δ]
    ring
  have hTmono (x : E) :
      StrictMonoOn (fun t : ℝ => (T (x, t)).2) (Icc (-r) r) := by
    have hcont : Continuous (fun t : ℝ => (T (x, t)).2) :=
      continuous_snd.comp (T.continuous.comp (continuous_const.prodMk continuous_id))
    have hinj : Function.Injective (fun t : ℝ => (T (x, t)).2) := by
      intro t s hts
      have heq : T (x, t) = T (x, s) :=
        Prod.ext ((hTfirst (x, t)).trans (hTfirst (x, s)).symm) hts
      exact congrArg Prod.snd (T.injective heq)
    have hlo : T (x, -r) = (x, -r) := by
      apply hTfix
      intro hp
      rw [show D = K.space ×ˢ Icc (-r) r from rfl,
        interior_prod_eq, interior_Icc] at hp
      exact (lt_irrefl (-r)) hp.2.1
    have hhi : T (x, r) = (x, r) := by
      apply hTfix
      intro hp
      rw [show D = K.space ×ˢ Icc (-r) r from rfl,
        interior_prod_eq, interior_Icc] at hp
      exact (lt_irrefl r) hp.2.2
    apply hcont.continuousOn.strictMonoOn_of_injOn_Icc (by linarith) _ hinj.injOn
    rw [hlo, hhi]
    exact neg_le_self hr.le
  have hTcut (p : D) (hpq : (p : E × ℝ).1 ∈ q) :
      (tD p : E × ℝ).2 ≤ b ↔ (p : E × ℝ).2 ≤ a := by
    have hmono := hTmono (p : E × ℝ).1
    have haeq := congrArg Prod.snd (hTunit _ (hqd hpq))
    rw [htDval]
    constructor
    · intro hp
      by_contra hn
      have hlt := hmono haI p.property.2 (lt_of_not_ge hn)
      change (T ((p : E × ℝ).1, a)).2 <
        (T ((p : E × ℝ).1, (p : E × ℝ).2)).2 at hlt
      rw [haeq] at hlt
      exact (not_le_of_gt hlt) hp
    · intro hp
      exact (hmono.monotoneOn p.property.2 haI hp).trans_eq haeq
  let gD : D ≃ₜ D := e.symm.trans (tD.trans e)
  have hgD : gD.IsFinitePL := he.symm.trans (htD.trans he)
  have hgDfront (p : D) (hp : (p : E × ℝ) ∈ frontier D) : gD p = p := by
    have hn : (e.symm p : E × ℝ) ∉ interior D := by
      intro hi
      have hei := he.mem_interior rfl hi
      rw [e.apply_symm_apply] at hei
      exact hp.2 hei
    have htfix : tD (e.symm p) = e.symm p :=
      Subtype.ext ((htDval _).trans (hTfix _ hn))
    change e (tD (e.symm p)) = p
    rw [htfix, e.apply_symm_apply]
  let G : (E × ℝ) ≃ₜ (E × ℝ) := gD.closedExtension hDcompact.isClosed hgDfront
  have hGmem (p : E × ℝ) (hp : p ∈ D) : G p = (gD ⟨p, hp⟩ : E × ℝ) :=
    gD.closedExtension_apply_mem hDcompact.isClosed hgDfront hp
  have hGoff (p : E × ℝ) (hp : p ∉ D) : G p = p :=
    gD.closedExtension_apply_notMem hDcompact.isClosed hgDfront hp
  have hGe (p : D) : G (e p : E × ℝ) = (e (tD p) : E × ℝ) := by
    rw [hGmem _ (e p).property]
    change (e (tD (e.symm (e p))) : E × ℝ) = _
    rw [e.symm_apply_apply]
  have hGfinite : ∀ J : SimplicialComplex ℝ (E × ℝ), J.faces.Finite →
      FinitePiecewiseAffineOn (G : E × ℝ → E × ℝ) J.space := by
    obtain ⟨fG, hfG, hfg⟩ := hgD
    have hGD : FinitePiecewiseAffineOn (G : E × ℝ → E × ℝ) D :=
      hfG.congr (fun p hp => (hfg ⟨p, hp⟩).symm.trans (hGmem p hp).symm)
    exact hGD.homeomorph_on_finite_polyhedron_of_eq_id_off hGoff
  have hGfix (z : E × ℝ) (hz : z ∉ interior C) : G z = z := by
    by_cases hzD : z ∈ D
    · let p : D := e.symm ⟨z, hzD⟩
      have hep : (e p : E × ℝ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzD⟩)
      have hpL : (p : E × ℝ) ∉ L.space := by
        intro hp
        have h := (hLU hp).2
        change H (p : E × ℝ) ∈ interior C at h
        rw [hHe p, hep] at h
        exact hz h
      have htfix : tD p = p := Subtype.ext ((htDval p).trans (hToff p hpL))
      rw [← hep, hGe, htfix]
    · exact hGoff z hzD
  have hGC : G '' C = C := G.image_eq_self_of_eqOn_compl
    (fun z hz => hGfix z (fun hi => hz (interior_subset hi)))
  have hGinterior : G '' interior C = interior C :=
    (G.image_interior C).trans (congrArg interior hGC)
  have hGsublevel : G '' (S ∩ {p | p.2 ≤ a}) = S ∩ {p | p.2 ≤ b} := by
    apply Subset.antisymm
    · rintro z ⟨x, ⟨hxS, hxa⟩, rfl⟩
      by_cases hxD : x ∈ D
      · let p : D := e.symm ⟨x, hxD⟩
        have hep : (e p : E × ℝ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxD⟩)
        have hpq : (p : E × ℝ).1 ∈ q := (hsection p).mp (hep.symm ▸ hxS)
        rw [← hep, hGe]
        refine ⟨(hsection (tD p)).mpr ((htDfirst p).symm ▸ hpq), ?_⟩
        change (e (tD p) : E × ℝ).2 ≤ b
        rw [hheight]
        apply (hTcut p hpq).mpr
        have hpheight : (p : E × ℝ).2 = x.2 := (hheight p).symm.trans (congrArg Prod.snd hep)
        rwa [hpheight]
      · rw [hGoff x hxD]
        exact ⟨hxS, hxa.trans hab⟩
    · intro z hz
      by_cases hzD : z ∈ D
      · let p : D := e.symm ⟨z, hzD⟩
        let w : D := tD.symm p
        have hep : (e p : E × ℝ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzD⟩)
        have htw : tD w = p := tD.apply_symm_apply p
        have hpq : (p : E × ℝ).1 ∈ q := (hsection p).mp (hep.symm ▸ hz.1)
        have hwq : (w : E × ℝ).1 ∈ q := by
          have h := htDfirst w
          rw [htw] at h
          exact h ▸ hpq
        refine ⟨e w, ⟨(hsection w).mpr hwq, ?_⟩, ?_⟩
        · change (e w : E × ℝ).2 ≤ a
          rw [hheight]
          apply (hTcut w hwq).mp
          rw [htw, ← hheight p, hep]
          exact hz.2
        · rw [hGe, htw, hep]
      · have hza : z.2 ≤ a := by
          by_contra hn
          have hzI : z.2 ∈ Icc (-r) r :=
            ⟨haI.1.trans (le_of_lt (lt_of_not_ge hn)), hz.2.trans hbI.2⟩
          exact hzD (hband ⟨hz.1, hzI⟩)
        exact ⟨z, ⟨hz.1, hza⟩, hGoff z hzD⟩
  have hGdisk : G '' cylinderSlice e d a = cylinderSlice e d b := by
    apply Subset.antisymm
    · rintro z ⟨x, ⟨p, hpd, hpa, rfl⟩, rfl⟩
      refine ⟨tD p, (htDfirst p).symm ▸ hpd, ?_, (hGe p).symm⟩
      rw [htDval]
      have heq : (p : E × ℝ) = ((p : E × ℝ).1, a) := Prod.ext rfl hpa
      rw [heq, hTunit _ hpd]
    · rintro z ⟨p, hpd, hpb, rfl⟩
      let p₀ : D := ⟨((p : E × ℝ).1, a), p.property.1, haI⟩
      have htp : tD p₀ = p := by
        apply Subtype.ext
        rw [htDval, hTunit _ hpd]
        exact Prod.ext rfl hpb.symm
      refine ⟨e p₀, ⟨p₀, hpd, rfl, rfl⟩, ?_⟩
      rw [hGe, htp]
  have hGbelow : G '' {p : E × ℝ | p.2 ≤ a} ⊆ {p | p.2 ≤ b} := by
    rintro z ⟨x, hxa, rfl⟩
    change x.2 ≤ a at hxa
    by_cases hxD : x ∈ D
    · let p : D := e.symm ⟨x, hxD⟩
      have hep : (e p : E × ℝ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxD⟩)
      change (G x).2 ≤ b
      rw [← hep, hGe, hheight, htDval, hTformula]
      have hpheight : (p : E × ℝ).2 = x.2 :=
        (hheight p).symm.trans (congrArg Prod.snd hep)
      have hσle : σ p ≤ 1 := (hgbound p).2
      have hmul := mul_le_mul_of_nonneg_left hσle hδ
      dsimp [δ] at hmul ⊢
      rw [hpheight]
      nlinarith
    · rw [hGoff x hxD]
      exact hxa.trans hab
  obtain ⟨B, hB, hBC, hBbelow, hBE⟩ := hcap
  have hboundary :
      G '' (cylinderSlice e d a ∪ (S ∩ {p | p.2 ≤ a})) =
        cylinderSlice e d b ∪ (S ∩ {p | p.2 ≤ b}) := by
    rw [image_union, hGdisk, hGsublevel]
  have hB' := hB.image_of_finitePL_on_finite_polyhedra G hGfinite
  rw [hboundary] at hB'
  have hBE' := G.isFinitePLBallPair_cylinderComplement_image_iff
    (V := (ℝ × ℝ) × ℝ) hGfinite hGC (Icc (-1 : ℝ) 1) (1 : ℝ)
      (interior B) (cylinderSlice e d a ∪ (S ∩ {p | p.2 ≤ a}))
  simp only [← Set.prod_singleton, G.image_interior, hboundary] at hBE'
  refine ⟨G '' B, hB', (image_mono hBC).trans hGinterior.subset,
    (image_mono hBbelow).trans hGbelow, hBE'.mpr hBE⟩

/-- The continued lower cap and the actual terminal cone close
the zero-charge region supplier using checked protected excision.
See Alexander pp. 6--8 and M76 derivations 248g and 321. -/
theorem HasPairedHeightCap.regionBalls_of_terminal
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S C d T : Set F} {A : F → ℝ} {c : ℝ}
    (hcap : HasPairedHeightCap S C d A c)
    (hdim : Module.finrank ℝ F = 3)
    (hT : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) T (d ∪ (S ∩ {x | c ≤ A x})))
    (hTE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1})
      ((d ∪ (S ∩ {x | c ≤ A x})) ×ˢ {(1 : ℝ)}))
    (hd : IsFinitePLBallPair (ℝ × ℝ) d (S ∩ {x | A x = c}))
    (hdplane : d ⊆ {x | A x = c}) (hdcontact : d ∩ S = S ∩ {x | A x = c})
    (hTabove : T ⊆ {x | c ≤ A x}) (hTcut : T ∩ {x | A x = c} = d)
    (hlower : (S ∩ {x | A x < c}).Nonempty)
    (hupper : (S ∩ {x | c < A x}).Nonempty) (hTC : T ⊆ interior C)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (hC : IsCompact C) (hCcv : Convex ℝ C) (hCne : (interior C).Nonempty)
    (hKC : K.space = C) : Set.HasAlexanderRegionBalls S C := by
  obtain ⟨B, hB, hBC, hBbelow, hBE⟩ := hcap
  exact Set.HasAlexanderRegionBalls.of_height_cut_contact A hdim hB hT hBE hTE hd
    hdplane hdcontact hBbelow hTabove hTcut hlower hupper hBC hTC K hK hC hCcv hCne hKC

end PoincareMT.M76.ZeroChargeJoint
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineCylinderExterior
section
/-!
# Affine transport of complete cylinder exteriors

One spatial affine homeomorphism transports the entire outer
cylinder, its frontier, the removed body interior and the
specified top-face boundary. The extra coordinate is fixed.
See Alexander 1924, pp. 6--8 and M76 derivation 248f.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transport a cylinder exterior and its whole specified
horizontal boundary by one spatial affine homeomorphism.
The outer body and removed interior are both transported.
Empty sets and arbitrary time sets are allowed. See Alexander
pp. 6--8 and M76 derivation 248f. -/
theorem IsFinitePLBallPair.affine_cylinderExterior
    {C B b : Set E} {D : Set ℝ} {z : ℝ}
    (hball : IsFinitePLBallPair V (frontier (C ×ˢ D) \ interior B ×ˢ {z})
      (b ×ˢ {z})) (e : E ≃ᴬ[ℝ] F) :
    IsFinitePLBallPair V
      (frontier ((e '' C) ×ˢ D) \ interior (e '' B) ×ˢ {z}) ((e '' b) ×ˢ {z}) := by
  let G := e.prodCongr (ContinuousAffineEquiv.refl ℝ ℝ)
  have hprod (s : Set E) (t : Set ℝ) : G '' (s ×ˢ t) = (e '' s) ×ˢ t := by
    change Prod.map e id '' (s ×ˢ t) = (e '' s) ×ˢ t
    rw [prodMap_image_prod, image_id]
  have hfront : G '' frontier (C ×ˢ D) = frontier ((e '' C) ×ˢ D) :=
    (G.toHomeomorph.image_frontier (C ×ˢ D)).trans (congrArg frontier (hprod C D))
  have hinter : e '' interior B = interior (e '' B) := e.toHomeomorph.image_interior B
  have hcarrier : G '' (frontier (C ×ˢ D) \ interior B ×ˢ {z}) =
      frontier ((e '' C) ×ˢ D) \ interior (e '' B) ×ˢ {z} := by
    rw [image_sdiff G.injective, hfront, hprod, hinter]
  have himage := hball.affine_image G.toContinuousAffineMap G.injective.injOn
  change IsFinitePLBallPair V (G '' (frontier (C ×ˢ D) \ interior B ×ˢ {z}))
    (G '' (b ×ˢ {z})) at himage
  rwa [hcarrier, hprod] at himage

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ZeroChargeAffineHeightStep
section
/-!
# The paired ordinary step in the original affine height

One continuous affine coordinate equivalence transports the actual
lower ball and its literal cylinder exterior together. Complete slice
rims and planar disk uniqueness identify every transported disk with
the original fixed disk family. The normalized paired-step theorem
is then applied without a new local-step or disk-matching hypothesis.
See Alexander 1924, pp. 6--8 and M76 derivations 316, 321 and 323.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.ZeroChargeJoint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Actual global affine coordinates for a nonconstant height at the
selected cut, with the inverse height retained numerically. See
Alexander pp. 6--8 and M76 derivations 124 and 323. -/
theorem exists_affine_height_coordinates (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) (c : ℝ) :
    ∃ f : (E × ℝ) ≃ᴬ[ℝ] F,
      (∀ p, A (f p) = c + p.2) ∧ ∀ y, (f.symm y).2 = A y - c := by
  classical
  let B := A - AffineMap.const ℝ F c
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  obtain ⟨a, R, hleft, hright, ha⟩ := B.exists_zeroLevel_coordinates (F := E) hB hdim
  obtain ⟨v, hv⟩ := (LinearMap.surjective hA) (1 : ℝ)
  have haheight (x : E) : A (a x) = c := by
    have h := ha x
    change A (a x) - c = 0 at h
    linarith
  let g : (E × ℝ) →ᵃ[ℝ] F :=
    a.toAffineMap.comp (LinearMap.fst ℝ E ℝ).toAffineMap +
      ((LinearMap.snd ℝ E ℝ).smulRight v).toAffineMap
  have hg (p : E × ℝ) : g p = a p.1 + p.2 • v := rfl
  have hgheight (p : E × ℝ) : A (g p) = c + p.2 := by
    rw [hg, add_comm (a p.1)]
    change A (p.2 • v +ᵥ a p.1) = c + p.2
    rw [A.map_vadd, map_smul, hv, haheight]
    change p.2 * 1 + c = c + p.2
    ring
  have hginj : Function.Injective g := by
    intro p q hpq
    have ht : p.2 = q.2 := by
      have h := congrArg A hpq
      rw [hgheight, hgheight] at h
      linarith
    have hfirst : a p.1 = a q.1 := by
      rw [hg, hg, ht] at hpq
      exact add_right_cancel hpq
    exact Prod.ext (hleft.injective hfirst) ht
  have hgsurj : Function.Surjective g := by
    intro y
    let t := A y - c
    let z := y - t • v
    have hyz : y - z = t • v := by dsimp [z]; abel
    have hzA : A z = c := by
      have h := A.linearMap_vsub y z
      change A.linear (y - z) = A y - A z at h
      rw [hyz, map_smul, hv] at h
      change t * 1 = A y - A z at h
      dsimp [t] at h
      linarith
    have hzB : z ∈ {x | B x = 0} := by
      change A z - c = 0
      exact sub_eq_zero.mpr hzA
    refine ⟨(R z, t), ?_⟩
    rw [hg, hright hzB]
    exact sub_add_cancel y (t • v)
  let f := (AffineEquiv.ofBijective ⟨hginj, hgsurj⟩).toContinuousAffineEquiv
  have hf (p : E × ℝ) : A (f p) = c + p.2 := hgheight p
  refine ⟨f, hf, ?_⟩
  intro y
  have h := hf (f.symm y)
  rw [f.apply_symm_apply] at h
  linarith

/-- Transport the same lower ball and its entire prescribed cylinder
exterior under an affine coordinate change. The exact sublevel
equivalence identifies the complete boundary, not only its rim.
See Alexander pp. 6--8 and M76 derivation 323. -/
theorem HasPairedHeightCap.affine_image {S C d : Set E} {A : E → ℝ} {a : ℝ}
    (hcap : HasPairedHeightCap S C d A a) (f : E ≃ᴬ[ℝ] F)
    (A' : F → ℝ) (b : ℝ) (hcut : ∀ x, A' (f x) ≤ b ↔ A x ≤ a) :
    HasPairedHeightCap (f '' S) (f '' C) (f '' d) A' b := by
  obtain ⟨B, hB, hBC, hBbelow, hBE⟩ := hcap
  have hsublevel : f '' (S ∩ {x | A x ≤ a}) = (f '' S) ∩ {y | A' y ≤ b} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, (hcut x).mpr hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxb⟩
      exact ⟨x, ⟨hx, (hcut x).mp hxb⟩, rfl⟩
  have hboundary : f '' (d ∪ (S ∩ {x | A x ≤ a})) =
      (f '' d) ∪ ((f '' S) ∩ {y | A' y ≤ b}) := by
    rw [image_union, hsublevel]
  have hball := hB.affine_image f.toContinuousAffineMap f.injective.injOn
  change IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (f '' B)
    (f '' (d ∪ (S ∩ {x | A x ≤ a}))) at hball
  have hexterior := hBE.affine_cylinderExterior f
  rw [hboundary] at hball hexterior
  refine ⟨f '' B, hball, ?_, ?_, hexterior⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (f.toHomeomorph.image_interior C).subset ⟨x, hBC hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hcut x).mpr (hBbelow hx)

/-- The original and normalized paired caps correspond under the one
actual affine height chart, including their literal cylinder exteriors.
See Alexander pp. 6--8 and M76 derivation 323. -/
theorem hasPairedHeightCap_affine_height_iff
    (f : (E × ℝ) ≃ᴬ[ℝ] F) (A : F → ℝ) (c t : ℝ)
    (hheight : ∀ p, A (f p) = c + p.2) {S C : Set F} {d : Set (E × ℝ)} :
    HasPairedHeightCap S C (f '' d) A (c + t) ↔
      HasPairedHeightCap (f ⁻¹' S) (f ⁻¹' C) d Prod.snd t := by
  constructor
  · intro h
    have hcut (y : F) : (f.symm y).2 ≤ t ↔ A y ≤ c + t := by
      have hh := hheight (f.symm y)
      rw [f.apply_symm_apply] at hh
      constructor <;> intro hy <;> linarith
    have hback := h.affine_image f.symm Prod.snd t hcut
    simpa only [f.image_symm, f.preimage_image] using hback
  · intro h
    have hcut (p : E × ℝ) : A (f p) ≤ c + t ↔ p.2 ≤ t := by
      rw [hheight]
      exact add_le_add_iff_left c
    have hforward := h.affine_image f A (c + t) hcut
    simpa only [f.image_preimage] using hforward

/-- Restrict the single joint finite PL cylinder map to an actual
horizontal disk and its entire rim. No new slice parametrization is
chosen. See Alexander pp. 6--8 and M76 derivation 323. -/
theorem isFinitePLBallPair_cylinderSlice (K : SimplicialComplex ℝ E) {r t : ℝ}
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.IsFinitePL) {d q : Set E} (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hdK : d ⊆ K.space) (ht : t ∈ Icc (-r) r) :
    IsFinitePLBallPair (ℝ × ℝ) (cylinderSlice e d t) (cylinderSlice e q t) := by
  let D : Set (E × ℝ) := K.space ×ˢ Icc (-r) r
  let i : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)
  have hi : Function.Injective i := by
    intro x y hxy
    exact congrArg Prod.fst hxy
  have hdi := hd.affine_image i hi.injOn
  have hdiD : i '' d ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hdK hx, ht⟩
  obtain ⟨g, hg, hge⟩ := he
  have hginj : InjOn g D := by
    intro x hx y hy hxy
    have hsub : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hge, hge]
      exact hxy
    exact congrArg Subtype.val (e.injective hsub)
  have himage (s : Set E) (hs : s ⊆ K.space) :
      g '' (i '' s) = cylinderSlice e s t := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨(x, t), hs hx, ht⟩, hx, rfl, hge _⟩
    · rintro ⟨p, hp, hpt, rfl⟩
      refine ⟨(p : E × ℝ), ⟨(p : E × ℝ).1, hp, ?_⟩, (hge p).symm⟩
      exact Prod.ext rfl hpt.symm
  have hpair := hdi.image_of_subset hg hdiD hginj
  rwa [himage d hdK, himage q (hd.1.trans hdK)] at hpair

/-- The full surface and band predicates identify the complete rim
of the transported slice. Planar disk uniqueness then gives equality
with the previously selected actual disk, in the original coordinates.
See Alexander pp. 6--8 and M76 derivation 323. -/
theorem affine_cylinderSlice_eq_disk
    (K : SimplicialComplex ℝ E) {r t c : ℝ}
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.IsFinitePL)
    (heheight : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (f : (E × ℝ) ≃ᴬ[ℝ] F) (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ F = 3) (hcoord : ∀ p, A (f p) = c + p.2)
    {S actual : Set F} {d q : Set E} (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hdK : d ⊆ K.space) (ht : t ∈ Icc (-r) r)
    (hsection : ∀ p, f (e p : E × ℝ) ∈ S ↔ (p : E × ℝ).1 ∈ q)
    (hband : S ∩ {y | A y - c ∈ Icc (-r) r} ⊆ f '' (K.space ×ˢ Icc (-r) r))
    (hactual : IsFinitePLBallPair (ℝ × ℝ) actual (S ∩ {y | A y = c + t}))
    (hactualplane : actual ⊆ {y | A y = c + t}) :
    f '' cylinderSlice e d t = actual := by
  have hrim : f '' cylinderSlice e q t = S ∩ {y | A y = c + t} := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, hpt, rfl⟩, rfl⟩
      refine ⟨(hsection p).mpr hp, ?_⟩
      change A (f (e p : E × ℝ)) = c + t
      rw [hcoord, heheight, hpt]
    · intro hy
      have hyband : A y - c ∈ Icc (-r) r := by
        have heq : A y - c = t := by rw [hy.2]; ring
        rw [heq]
        exact ht
      obtain ⟨z, hz, hzy⟩ := hband ⟨hy.1, hyband⟩
      let p := e.symm ⟨z, hz⟩
      have hepy : f (e p : E × ℝ) = y := by
        change f (e (e.symm ⟨z, hz⟩) : E × ℝ) = y
        rw [e.apply_symm_apply]
        exact hzy
      have hpq : (p : E × ℝ).1 ∈ q := (hsection p).mp (hepy.symm ▸ hy.1)
      have hpt : (p : E × ℝ).2 = t := by
        have h := congrArg A hepy
        rw [hcoord, heheight, hy.2] at h
        linarith
      exact ⟨(e p : E × ℝ), ⟨p, hpq, hpt, rfl⟩, hepy⟩
  have hslice := (isFinitePLBallPair_cylinderSlice K e he hd hdK ht).affine_image
    f.toContinuousAffineMap f.injective.injOn
  change IsFinitePLBallPair (ℝ × ℝ) (f '' cylinderSlice e d t)
    (f '' cylinderSlice e q t) at hslice
  rw [hrim] at hslice
  have hplane : f '' cylinderSlice e d t ⊆ {y | A y = c + t} := by
    rintro _ ⟨_, ⟨p, _, hpt, rfl⟩, rfl⟩
    change A (f (e p : E × ℝ)) = c + t
    rw [hcoord, heheight, hpt]
  exact hslice.eq_of_same_rim_in_affine_plane hactual A hA hdim hplane hactualplane

/-- The actual normalized joint cylinder supplies an ordinary step
for the original affine height and fixed disk family. The slice
matching is proved internally from whole-rim data and planar disk
uniqueness. Both cap certificates retain the original C throughout.
See Alexander pp. 6--8 and M76 derivations 321 and 323. -/
theorem exists_affine_paired_height_cap_step
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    {r c : ℝ} (hr : 0 < r)
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.IsFinitePL)
    (heheight : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (hstart : ∀ p : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)),
      (p : E × ℝ).2 = 0 → e p = p)
    (f : (E × ℝ) ≃ᴬ[ℝ] F) (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ F = 3) (hcoord : ∀ p, A (f p) = c + p.2)
    {S C : Set F} {d q : Set E} (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hdK : d ⊆ interior K.space) (hdC : ∀ x ∈ d, f (x, (0 : ℝ)) ∈ interior C)
    (hsection : ∀ p, f (e p : E × ℝ) ∈ S ↔ (p : E × ℝ).1 ∈ q)
    (hband : S ∩ {y | A y - c ∈ Icc (-r) r} ⊆ f '' (K.space ×ˢ Icc (-r) r))
    (disks : ℝ → Set F)
    (hdisks : ∀ t ∈ Icc (-r) r,
      IsFinitePLBallPair (ℝ × ℝ) (disks (c + t)) (S ∩ {y | A y = c + t}) ∧
        disks (c + t) ⊆ {y | A y = c + t}) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      ∀ a b : ℝ, |a - c| ≤ ε → |b - c| ≤ ε → a ≤ b →
        HasPairedHeightCap S C (disks a) A a →
          HasPairedHeightCap S C (disks b) A b := by
  have hdC' : ∀ x ∈ d, (x, (0 : ℝ)) ∈ interior (f ⁻¹' C) := by
    intro x hx
    exact (f.toHomeomorph.preimage_interior C).subset (hdC x hx)
  have hband' : (f ⁻¹' S) ∩ {p | p.2 ∈ Icc (-r) r} ⊆ K.space ×ˢ Icc (-r) r := by
    intro p hp
    have hh : A (f p) - c = p.2 := by rw [hcoord]; ring
    have hfp : f p ∈ S ∩ {y | A y - c ∈ Icc (-r) r} := by
      refine ⟨hp.1, ?_⟩
      change A (f p) - c ∈ Icc (-r) r
      rw [hh]
      exact hp.2
    obtain ⟨z, hz, hzp⟩ := hband hfp
    exact f.injective hzp ▸ hz
  obtain ⟨ε, hε, hεr, hstep⟩ := exists_paired_height_cap_step K hK hcv hr e he
    heheight hstart hd.isCompact hdK hdC' hd.1 hsection hband'
  have hslice (t : ℝ) (ht : t ∈ Icc (-r) r) :
      f '' cylinderSlice e d t = disks (c + t) :=
    affine_cylinderSlice_eq_disk K e he heheight f A hA hdim hcoord hd
      (hdK.trans interior_subset) ht hsection hband (hdisks t ht).1 (hdisks t ht).2
  refine ⟨ε, hε, hεr, ?_⟩
  intro a b ha hb hab hcap
  have haI : a - c ∈ Icc (-r) r := by
    obtain ⟨hal, hau⟩ := abs_le.mp ha
    constructor <;> linarith
  have hbI : b - c ∈ Icc (-r) r := by
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    constructor <;> linarith
  have hca : c + (a - c) = a := by ring
  have hcb : c + (b - c) = b := by ring
  have hstart' : HasPairedHeightCap (f ⁻¹' S) (f ⁻¹' C)
      (cylinderSlice e d (a - c)) Prod.snd (a - c) := by
    apply (hasPairedHeightCap_affine_height_iff f A c (a - c) hcoord).mp
    simpa only [hslice (a - c) haI, hca] using hcap
  have hend := hstep (a - c) (b - c) ha hb (sub_le_sub_right hab c) hstart'
  have hback := (hasPairedHeightCap_affine_height_iff f A c (b - c) hcoord).mpr hend
  simpa only [hslice (b - c) hbI, hcb] using hback

end PoincareMT.M76.ZeroChargeJoint
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonBrownBoundaryChart
section
/-!
# Brown's named input on an actual PL-domain frontier

The whole sphere is placed in one actual topological chart. The PL
domain's halfspace charts supply local flatness in those coordinates,
so the named Brown input gives a topological ball with exactly that
image sphere as frontier. No PL filling is asserted. See Hamilton
1976, p.66 and M76 derivation331.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

theorem exists_affine_first_coordinate (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    ∃ a : V3 ≃ᴬ[ℝ] V3, ∀ x, a x 0 = ell x := by
  obtain ⟨f, _, hfinv⟩ := ZeroChargeJoint.exists_affine_height_coordinates
    (E := Fin 2 → ℝ) ell.toAffineMap hell (by simp) 0
  let q : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] V3 :=
    (ContinuousLinearEquiv.prodComm ℝ (Fin 2 → ℝ) ℝ).trans
      (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ))
  refine ⟨f.symm.trans q.toContinuousAffineEquiv, ?_⟩
  intro x
  change (f.symm x).2 = ell x
  have hx := hfinv x
  change (f.symm x).2 = ell x - 0 at hx
  simpa only [sub_zero] using hx

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The complete frontier sphere of an actual PL domain is locally
flat after placing it in one topological chart. The halfspace charts
provide the flattening; no local-flatness hypothesis on the sphere
map is added. See Hamilton p.66 and derivation331. -/
theorem PLDomain.locallyFlat_frontier_image
    {e : ι → OpenPartialHomeomorph X V3} {K : Set X}
    (hK : PLDomain e K) (s : ChartwisePLSphere e (frontier K))
    (c : OpenPartialHomeomorph X V3) (hsource : frontier K ⊆ c.source) :
    Nonempty (LocallyFlatTopologicalSphere (c '' frontier K)) := by
  let sc : frontier K ≃ₜ c '' frontier K :=
    c.homeomorphOfImageSubsetSource hsource rfl
  refine ⟨⟨s.parametrization.trans sc, ?_⟩⟩
  rintro x ⟨z, hz, rfl⟩
  obtain ⟨ell, v, B, hv, hzB, _, _, hhalf⟩ := hK.halfspace z hz
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hzero
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [hzero] at hv'
    norm_num at hv'
  obtain ⟨a, ha⟩ := exists_affine_first_coordinate ell hell
  let D := (c.symm.trans B).trans a.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨D, ?_, ?_⟩
  · change (c z ∈ c.target ∧ c.symm (c z) ∈ B.source) ∧ _
    refine ⟨⟨c.map_source (hsource hz), ?_⟩, mem_univ _⟩
    rwa [c.left_inv (hsource hz)]
  · intro y hy
    have hyc : y ∈ c.target := hy.1.1
    have hyB : c.symm y ∈ B.source := hy.1.2
    have hmem : y ∈ c '' frontier K ↔ c.symm y ∈ frontier K := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [c.left_inv (hsource hw)]
      · intro hw
        exact ⟨c.symm y, hw, c.right_inv hyc⟩
    change y ∈ c '' frontier K ↔ a (B (c.symm y)) 0 = 0
    rw [ha]
    have hfront := B.isImage_frontier_of_affine_nonneg ell hell hhalf
    exact hmem.trans (hfront.apply_mem_iff hyB).symm

/-- Apply the named Brown theorem to the literal coordinate image of
the whole PL-domain frontier. The conclusion is only a compact
topological ball pair; compatibility of a new filling atlas is a
subsequent construction. See Hamilton p.66 and derivation331. -/
theorem PLDomain.exists_brown_ball_in_frontier_chart
    (brown : HasBrownLocallyFlatSphereBalls)
    {e : ι → OpenPartialHomeomorph X V3} {K : Set X}
    (hK : PLDomain e K) (s : ChartwisePLSphere e (frontier K))
    (c : OpenPartialHomeomorph X V3) (hsource : frontier K ⊆ c.source) :
    ∃ D : Set V3, IsCompact D ∧ frontier D = c '' frontier K ∧
      IsUnitBallPair V3 D (c '' frontier K) :=
  brown _ (hK.locallyFlat_frontier_image s c hsource)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonBrownBallRecognition
section
/-!
# Brown's ball is the actual compact halfspace domain

The connected dense interior of Brown's ball chooses one of the
original domain's local sides. The local halfspace charts identify
the complete side near every frontier point. Compactness excludes
the opposite-side alternative. See Hamilton 1976, p.66 and M76
derivation331. No complement-connectivity theorem is assumed.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

private theorem ball_pair_regular_interior {D S : Set V3}
    (hD : IsCompact D) (hfront : frontier D = S) (hp : IsUnitBallPair V3 D S) :
    IsConnected (interior D) ∧ closure (interior D) = D := by
  obtain ⟨_, e, heb⟩ := hp
  have hiff (x : D) : (x : V3) ∈ interior D ↔ (e x : V3) ∈ ball (0 : V3) 1 := by
    rw [← self_sdiff_frontier D, hfront, mem_ball_zero_iff]
    change ((x : V3) ∈ D ∧ (x : V3) ∉ S) ↔ ‖(e x : V3)‖ < 1
    have hle := mem_closedBall_zero_iff.mp (e x).property
    simp only [x.property, true_and]
    rw [heb x, mem_sphere_zero_iff_norm]
    exact ⟨fun h => lt_of_le_of_ne hle h, fun h => ne_of_lt h⟩
  let q : interior D ≃ₜ ball (0 : V3) 1 :=
    e.restrictSubsets interior_subset ball_subset_closedBall hiff
  have hconn : IsConnected (interior D) := by
    let : ConnectedSpace (ball (0 : V3) 1) := isConnected_iff_connectedSpace.mp
      ((convex_ball (0 : V3) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
    let : ConnectedSpace (interior D) := q.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  let I : Set (closedBall (0 : V3) 1) := Subtype.val ⁻¹' ball (0 : V3) 1
  have hIimage : (Subtype.val : closedBall (0 : V3) 1 → V3) '' I = ball (0 : V3) 1 :=
    image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩)
  have hIclosure : closure I = univ := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hIimage,
      closure_ball (0 : V3) one_ne_zero]
    ext x
    simp only [mem_preimage, x.property, mem_univ]
  let g : closedBall (0 : V3) 1 → V3 := fun y => e.symm y
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = interior D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : V3) ∈ ball (0 : V3) 1 := hy
      exact (hiff (e.symm y)).mpr (by simpa only [e.apply_symm_apply] using hy')
    · intro hx
      refine ⟨e ⟨x, interior_subset hx⟩, (hiff _).mp hx, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨hconn, Subset.antisymm (closure_minimal interior_subset hD.isClosed) ?_⟩
  intro x hx
  have him : x ∈ g '' closure I := by
    rw [hIclosure]
    exact ⟨e ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.symm_apply_apply _)⟩
  rw [← hgI]
  exact image_closure_subset_closure_image hg him

private theorem fill_local_halfspace {D : Set V3} (hD : IsClosed D)
    (hreg : closure (interior D) = D) {x : V3} (hx : x ∈ frontier D)
    (B : OpenPartialHomeomorph V3 V3) (hxB : x ∈ B.source)
    (ell : V3 →ᴬ[ℝ] ℝ)
    (hfront : ∀ y ∈ B.source, y ∈ frontier D ↔ ell (B y) = 0)
    (hside : ∀ y ∈ interior D, y ∈ B.source → 0 < ell (B y)) :
    ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧ U ⊆ B.source ∧
      ∀ y ∈ U, 0 ≤ ell (B y) → y ∈ D := by
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp B.open_target (B x) (B.map_source hxB)
  let U := B.source ∩ B ⁻¹' ball (B x) r
  have hU : IsOpen U :=
    B.continuousOn_toFun.isOpen_inter_preimage B.open_source isOpen_ball
  have hxU : x ∈ U := ⟨hxB, mem_ball_self hr⟩
  have hxcl : x ∈ closure (interior D) := hreg.symm ▸ hD.frontier_subset hx
  obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.mp hxcl U hU hxU
  let P := ball (B x) r ∩ {w | 0 < ell w}
  have hPcv : Convex ℝ P := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).affine_preimage ell.toAffineMap)
  have hPtarget : P ⊆ B.target := inter_subset_left.trans hrB
  have himage : IsPreconnected (B.symm '' P) := hPcv.isPreconnected.image B.symm
    (B.continuousOn_invFun.mono hPtarget)
  have havoid : Disjoint (frontier (interior D)) (B.symm '' P) := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨w, hw, rfl⟩
    have hzero := (hfront _ (B.map_target (hPtarget hw))).mp
      (frontier_interior_subset hy)
    rw [B.right_inv (hPtarget hw)] at hzero
    exact (ne_of_gt hw.2) hzero
  have hmeet : ((B.symm '' P) ∩ interior D).Nonempty := by
    refine ⟨z, ⟨B z, ⟨hzU.2, hside z hzD hzU.1⟩, B.left_inv hzU.1⟩, hzD⟩
  have hsub := himage.m76_subset_of_disjoint_frontier isOpen_interior havoid hmeet
  refine ⟨U, hU, hxU, inter_subset_left, ?_⟩
  intro y hy hle
  rcases lt_or_eq_of_le hle with hpos | hzero
  · exact interior_subset (hsub ⟨B y, ⟨hy.2, hpos⟩, B.left_inv hy.1⟩)
  · exact hD.frontier_subset ((hfront y hy.1).mpr hzero.symm)

private theorem compact_domain_eq_brown_ball {K D : Set V3}
    (hK : IsCompact K) (hD : IsCompact D) (hfront : frontier D = frontier K)
    (hconn : IsConnected (interior D)) (hreg : closure (interior D) = D)
    (hhalf : ∀ x ∈ frontier K,
      ∃ B : OpenPartialHomeomorph V3 V3, x ∈ B.source ∧
        B x 0 = 0 ∧ ∀ y ∈ B.source, y ∈ K ↔ 0 ≤ B y 0) : D = K := by
  let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 3)).toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have h : ell.toAffineMap.linear (fun _ => 1) = 1 := rfl
    rw [hz] at h
    norm_num at h
  have havoid : Disjoint (frontier (interior K)) (interior D) := by
    apply Set.disjoint_left.mpr
    intro x hxK hxD
    have hx : x ∈ frontier D := hfront.symm ▸ frontier_interior_subset hxK
    exact hx.2 hxD
  rcases hconn.isPreconnected.subset_or_subset_compl_closure isOpen_interior havoid
      with hin | hout
  · have hDK : D ⊆ K := by
      rw [← hreg]
      exact closure_minimal (hin.trans interior_subset) hK.isClosed
    have hf : frontier (K \ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxK : x ∈ frontier K := by
        rcases frontier_inter_subset K Dᶜ hx with hx | hx
        · exact hx.1
        · exact hfront ▸ (show x ∈ frontier D from by
            simpa only [frontier_compl] using hx.2)
      obtain ⟨B, hxB, _, hhalfB⟩ := hhalf x hxK
      have himage := B.isImage_frontier_of_affine_nonneg ell hell hhalfB
      obtain ⟨U, hU, hxU, hUB, hfill⟩ := fill_local_halfspace hD.isClosed hreg
        (hfront.symm ▸ hxK) B hxB ell
        (fun y hy => by rw [hfront]; exact (himage.apply_mem_iff hy).symm) (by
          intro y hy hyB
          have hle : 0 ≤ ell (B y) := (hhalfB y hyB).mp (interior_subset (hin hy))
          have hne : ell (B y) ≠ 0 := by
            intro hz
            have hyf := (himage.apply_mem_iff hyB).mp hz
            exact hyf.2 (hin hy)
          exact lt_of_le_of_ne hle (Ne.symm hne))
      obtain ⟨y, hyU, hyKD⟩ := mem_closure_iff.mp hx.1 U hU hxU
      exact hyKD.2 (hfill y hyU ((hhalfB y (hUB hyU)).mp hyKD.1))
    have hempty : K \ D = ∅ := by
      by_contra hne
      have hall := (isClopen_iff_frontier_eq_empty.mpr hf).eq_univ
        (Set.nonempty_iff_ne_empty.mpr hne)
      exact NormedSpace.unbounded_univ ℝ V3
        (hall ▸ hK.isBounded.subset sdiff_subset)
    exact Subset.antisymm hDK (sdiff_eq_empty.mp hempty)
  · have houtK : interior D ⊆ Kᶜ := by
      intro x hx hxK
      by_cases hxint : x ∈ interior K
      · exact hout hx (subset_closure hxint)
      · have hxf : x ∈ frontier K := ⟨hK.isClosed.closure_eq.symm ▸ hxK, hxint⟩
        exact (hfront.symm ▸ hxf).2 hx
    have hf : frontier (K ∪ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxK : x ∈ frontier K := by
        rcases frontier_union_subset K D hx with hx | hx
        · exact hx.1
        · exact hfront ▸ hx.2
      obtain ⟨B, hxB, _, hhalfB⟩ := hhalf x hxK
      have himage := B.isImage_frontier_of_affine_nonneg ell hell hhalfB
      obtain ⟨U, hU, hxU, hUB, hfill⟩ := fill_local_halfspace hD.isClosed hreg
        (hfront.symm ▸ hxK) B hxB (-ell)
        (fun y hy => by
          rw [hfront]
          change y ∈ frontier K ↔ -(ell (B y)) = 0
          rw [neg_eq_zero]
          exact (himage.apply_mem_iff hy).symm) (by
          intro y hy hyB
          have hnot : ¬ 0 ≤ ell (B y) := fun h => houtK hy ((hhalfB y hyB).mpr h)
          change 0 < -ell (B y)
          exact neg_pos.mpr (not_le.mp hnot))
      have hsub : U ⊆ K ∪ D := by
        intro y hy
        by_cases hle : 0 ≤ ell (B y)
        · exact Or.inl ((hhalfB y (hUB hy)).mpr hle)
        · exact Or.inr (hfill y hy (by
            change 0 ≤ -ell (B y)
            exact neg_nonneg.mpr (not_le.mp hle).le))
      exact hx.2 ((hU.subset_interior_iff.mpr hsub) hxU)
    have hall := (isClopen_iff_frontier_eq_empty.mpr hf).eq_univ
      ((hconn.nonempty.mono interior_subset).mono subset_union_right)
    exact (NormedSpace.unbounded_univ ℝ V3 (hall ▸ (hK.union hD).isBounded)).elim

/-- Brown's named input identifies the literal compact domain as a
ball when its entire frontier is a sphere and its actual local charts
are halfspace charts. The complementary-side choice is proved, not
included as a new premise. See Hamilton p.66 and derivation331. -/
theorem exists_brown_ball_pair_of_compact_halfspace_domain
    (brown : HasBrownLocallyFlatSphereBalls) {K : Set V3} (hK : IsCompact K)
    (s : sphere (0 : V3) 1 ≃ₜ frontier K)
    (hhalf : ∀ x ∈ frontier K,
      ∃ B : OpenPartialHomeomorph V3 V3, x ∈ B.source ∧
        B x 0 = 0 ∧ ∀ y ∈ B.source, y ∈ K ↔ 0 ≤ B y 0) :
    IsUnitBallPair V3 K (frontier K) := by
  let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 3)).toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have h : ell.toAffineMap.linear (fun _ => 1) = 1 := rfl
    rw [hz] at h
    norm_num at h
  have hflat : Nonempty (LocallyFlatTopologicalSphere (frontier K)) := by
    refine ⟨⟨s, ?_⟩⟩
    intro x hx
    obtain ⟨B, hxB, _, hB⟩ := hhalf x hx
    refine ⟨B, hxB, fun y hy => ?_⟩
    exact ((B.isImage_frontier_of_affine_nonneg ell hell hB).apply_mem_iff hy).symm
  obtain ⟨D, hD, hfront, hp⟩ := brown _ hflat
  obtain ⟨hconn, hreg⟩ := ball_pair_regular_interior hD hfront hp
  have heq := compact_domain_eq_brown_ball hK hD hfront hconn hreg hhalf
  exact heq ▸ hp

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonWallComplementBall
section
/-!
# The literal complementary ball of the marked Wall core

The open puncture inclusion carries Wall's compact halfspace domain
to its actual compact image. The complement of its interior has the
same sphere boundary and the opposite halfspace charts. Brown's named
input identifies this literal side inside the chosen puncture chart.
See Hamilton 1976, p.66 and M76 derivation331.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

private theorem affine_halfspace_topology (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    interior {x | 0 ≤ ell x} = {x | 0 < ell x} ∧
      closure (interior {x | 0 ≤ ell x}) = {x | 0 ≤ ell x} := by
  have hopen : IsOpenMap (ell : V3 → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hint : interior {x | 0 ≤ ell x} = {x | 0 < ell x} := by
    change interior ((ell : V3 → ℝ) ⁻¹' Ici 0) = (ell : V3 → ℝ) ⁻¹' Ioi 0
    rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
  refine ⟨hint, ?_⟩
  rw [hint]
  change closure ((ell : V3 → ℝ) ⁻¹' Ioi 0) = (ell : V3 → ℝ) ⁻¹' Ici 0
  rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]

private theorem affine_first_coordinate (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    ∃ a : V3 ≃ᴬ[ℝ] V3, ∀ x, a x 0 = ell x := by
  exact exists_affine_first_coordinate ell hell

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Actual halfspace charts imply density of the domain's interior.
This is used to retain the complete sphere when passing to the
complementary side of Wall's core. See Hamilton p.66 and derivation331. -/
theorem PLDomain.closure_interior {e : ι → OpenPartialHomeomorph X V3}
    {K : Set X} (hK : PLDomain e K) : closure (interior K) = K := by
  apply Subset.antisymm (closure_minimal interior_subset hK.closed)
  intro x hx
  by_cases hi : x ∈ interior K
  · exact subset_closure hi
  have hf : x ∈ frontier K := ⟨hK.closed.closure_eq.symm ▸ hx, hi⟩
  obtain ⟨ell, v, B, hv, hxB, _, _, hhalf⟩ := hK.halfspace x hf
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [hz] at hv'
    norm_num at hv'
  have himage : B.IsImage K {z | 0 ≤ ell z} := fun {y} hy => (hhalf y hy).symm
  apply (himage.interior.closure.apply_mem_iff hxB).mp
  rw [(affine_halfspace_topology ell hell).2]
  exact (hhalf x hxB).mp hx

variable [T2Space X] [CompactSpace X]

/-- If the actual complementary side of Wall's compact core lies in
one puncture chart, Brown produces its ball-pair structure with the
literal old frontier as boundary. The reversed halfspace charts and
the side identification are derived. See Hamilton p.66 and derivation331. -/
theorem PLDomain.brown_complement_ball_of_chart
    (brown : HasBrownLocallyFlatSphereBalls) {Y : Set X} (hY : IsOpen Y)
    {e : ι → OpenPartialHomeomorph Y V3} {K : Set Y}
    (hK : IsCompact K) (hKD : PLDomain e K)
    (s : ChartwisePLSphere e (frontier K))
    (c : OpenPartialHomeomorph X V3)
    (hc : (interior ((Subtype.val : Y → X) '' K))ᶜ ⊆ c.source) :
    IsUnitBallPair V3 (interior ((Subtype.val : Y → X) '' K))ᶜ
      ((Subtype.val : Y → X) '' frontier K) := by
  classical
  let x0 : sphere (0 : V3) 1 := ⟨fun _ => 1, by simp⟩
  let : Nonempty Y := ⟨(s.parametrization x0 : Y)⟩
  let j : OpenPartialHomeomorph Y X :=
    hY.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Y → X)
  have hjs : j.source = univ := rfl
  have hjt : j.target = Y := by simp [j]
  let KX : Set X := (Subtype.val : Y → X) '' K
  let D : Set X := (interior KX)ᶜ
  let S : Set X := (Subtype.val : Y → X) '' frontier K
  have hKX : IsCompact KX := hK.image continuous_subtype_val
  have hD : IsClosed D := isOpen_interior.isClosed_compl
  have hjK : j.IsImage K KX := by
    intro y _
    change (y : X) ∈ (Subtype.val : Y → X) '' K ↔ y ∈ K
    exact Subtype.val_injective.mem_set_image
  have hKXreg : closure (interior KX) = KX := by
    apply Subset.antisymm (closure_minimal interior_subset hKX.isClosed)
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ closure (interior K) := hKD.closure_interior.symm ▸ hy
    exact closure_mono (hY.isOpenMap_subtype_val.image_interior_subset K)
      (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy', rfl⟩)
  have hfrontK : frontier KX = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hKX.isClosed.frontier_subset hx
      exact ⟨y, (hjK.frontier.apply_mem_iff (hjs.symm ▸ mem_univ y)).mp hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hjK.frontier.apply_mem_iff (hjs.symm ▸ mem_univ y)).mpr hy
  have hfrontD : frontier D = S := by
    calc
      frontier D = frontier KX := by
        change frontier ((interior KX)ᶜ) = frontier KX
        rw [frontier_compl]
        simp only [frontier, hKXreg, interior_interior, hKX.isClosed.closure_eq]
      _ = S := hfrontK
  let T : Set V3 := c '' D
  have hT : IsCompact T := hD.isCompact.image_of_continuousOn (c.continuousOn.mono hc)
  have hcD : c.IsImage D T := by
    intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (c.injOn (hc hy) hx heq) ▸ hy
    · intro hxD
      exact mem_image_of_mem c hxD
  have hfrontT : frontier T = c '' frontier D := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := hT.isClosed.frontier_subset hz
      exact ⟨x, (hcD.frontier.apply_mem_iff (hc hx)).mp hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hcD.frontier.apply_mem_iff (hc (hD.frontier_subset hx))).mpr hx
  let jS : frontier K ≃ₜ S := j.homeomorphOfImageSubsetSource
    (by rw [hjs]; exact subset_univ _) rfl
  let cS : frontier D ≃ₜ frontier T := c.homeomorphOfImageSubsetSource
    (hD.frontier_subset.trans hc) hfrontT.symm
  let sT : sphere (0 : V3) 1 ≃ₜ frontier T :=
    ((s.parametrization.trans jS).trans (Homeomorph.setCongr hfrontD.symm)).trans cS
  have hhalfT : ∀ z ∈ frontier T,
      ∃ B : OpenPartialHomeomorph V3 V3, z ∈ B.source ∧
        B z 0 = 0 ∧ ∀ w ∈ B.source, w ∈ T ↔ 0 ≤ B w 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hfrontT.subset hz
    obtain ⟨y, hy, rfl⟩ := hfrontD.subset hx
    obtain ⟨ell, v, B, hv, hyB, hzero, _, hhalf⟩ := hKD.halfspace y hy
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro hz
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [hz] at hv'
      norm_num at hv'
    have hneg : (-ell).toAffineMap.linear ≠ 0 := by
      intro hz
      apply hell
      apply LinearMap.ext
      intro u
      have hu := congrArg (fun f : V3 →ₗ[ℝ] ℝ => f u) hz
      change -(ell.toAffineMap.linear u) = 0 at hu
      exact neg_eq_zero.mp hu
    obtain ⟨a, ha⟩ := affine_first_coordinate (-ell) hneg
    let F := j.trans c
    let B' := (F.symm.trans B).transHomeomorph a.toHomeomorph
    have hyD : (y : X) ∈ D := hD.frontier_subset hx
    have hyF : y ∈ F.source := by
      refine ⟨?_, hc hyD⟩
      change y ∈ j.source
      rw [hjs]
      exact mem_univ y
    have hyB' : c (y : X) ∈ B'.source := by
      change F y ∈ F.target ∧ F.symm (F y) ∈ B.source
      exact ⟨F.map_source hyF, by rw [F.left_inv hyF]; exact hyB⟩
    refine ⟨B', hyB', ?_, ?_⟩
    · change a (B (F.symm (F y))) 0 = 0
      rw [F.left_inv hyF, ha]
      change -ell (B y) = 0
      rw [hzero, neg_zero]
    · intro w hw
      have hwF : w ∈ F.target := hw.1
      have hwB : F.symm w ∈ B.source := hw.2
      have hwc : w ∈ c.target := hwF.1
      have hwj : c.symm w ∈ j.target := hwF.2
      have hjval : (F.symm w : X) = c.symm w := j.right_inv hwj
      have hBF : B.IsImage K {u | 0 ≤ ell u} := fun {u} hu => (hhalf u hu).symm
      have hBi : B.IsImage (interior K) {u | 0 < ell u} := by
        simpa only [(affine_halfspace_topology ell hell).1] using hBF.interior
      have hwi : c.symm w ∈ interior KX ↔ F.symm w ∈ interior K := by
        rw [← hjval]
        exact hjK.interior.apply_mem_iff (hjs.symm ▸ mem_univ _)
      change w ∈ T ↔ 0 ≤ a (B (F.symm w)) 0
      rw [ha]
      change w ∈ T ↔ 0 ≤ -ell (B (F.symm w))
      rw [neg_nonneg]
      calc
        w ∈ T ↔ c.symm w ∈ D := (hcD.symm_apply_mem_iff hwc).symm
        _ ↔ ¬ F.symm w ∈ interior K := not_congr hwi
        _ ↔ ¬ 0 < ell (B (F.symm w)) := not_congr (hBi.apply_mem_iff hwB).symm
        _ ↔ ell (B (F.symm w)) ≤ 0 := not_lt
  have hpair := exists_brown_ball_pair_of_compact_halfspace_domain brown hT sT hhalfT
  apply hpair.of_homeomorph (show S ⊆ D from by
    rw [← hfrontD]
    exact hD.frontier_subset)
    (c.homeomorphOfImageSubsetSource hc rfl)
  intro x
  change (x : X) ∈ S ↔ c (x : X) ∈ frontier T
  rw [← hfrontD]
  exact (hcD.frontier.apply_mem_iff (hc x.property)).symm

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalBoundaryDiskPush
section
/-!
# Construct the inward disk push from the actual original PL domain

The boundary disk supplies a real point of the domain. Its actual
halfspace charts give interior density, hence an interior chart
ball. That ball and the compact domain construct the whole original
collar internally, before the exact variable-height disk push.
See Dehn derivation 026, sections 1--5.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- A compact original PL domain and its actual embedded boundary
disk construct a proper embedded PL disk with every original rim
value fixed. The chart ball and whole collar are produced inside
the proof. See Dehn026, sections 1--5. -/
theorem exists_original_boundary_disk_push
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {N : Set X} {j : V2 → X}
    (hN : IsCompact N) (he : PLDomain e N)
    (hj : PolyhedralPLInCharts e j D)
    (hjemb : Topology.IsEmbedding (fun x : D => j x))
    (hjB : MapsTo j D (frontier N)) :
    ∃ k : V2 → X, PolyhedralPLInCharts e k D ∧
      Topology.IsEmbedding (fun x : D => k x) ∧ MapsTo k D N ∧
      EqOn k j Q ∧ ∀ x : D, k x ∈ frontier N ↔ (x : V2) ∈ Q := by
  have hNne : N.Nonempty :=
    ⟨j 0, he.closed.frontier_subset (hjB (mem_closedBall_self zero_le_one))⟩
  have hne : (interior N).Nonempty := closure_nonempty_iff.mp
    (he.closure_interior.symm ▸ hNne)
  obtain ⟨B, _, hBN, ⟨b⟩⟩ := he.exists_ball_in_interior hne
  obtain ⟨s, L, HB, c, hL, hc, hi, hinside, hbase, hproper, _⟩ :=
    exists_protected_small_boundary_collar hN he (hBN.trans interior_subset) b
      isOpen_univ (fun _ _ => mem_univ _)
  exact exists_collar_pushed_boundary_disk he.compatible hj hjemb hjB
    L hL HB c hc hi hinside hbase hproper

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalStageProperDisk
section
/-!
# The actual terminal disk is proper against the whole original domain

The constructed collar push fixes the entire marked rim. Every
other disk point lies in the interior of the same compact region,
hence in the interior of the original pulled-back domain. The
original projection, basepoint path and excluded class are retained.
See Dehn026, section5, and complete022, section8.
-/

set_option autoImplicit false

universe v w z

open Set Metric Geometry
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {G : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [DecidableEq G] in
/-- Push the actual stage boundary disk, fixing its complete mark.
Interior monotonicity proves properness against the whole original
pulled-back region, beyond the auxiliary compact region N. The
actual original subgroup and retained path are unchanged. See026. -/
theorem Stage.exists_pushed_marked_disk (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsCompact N)
    (heN : PoincareMT.M76.PLDomain st.charts N) (hNR : N ⊆ st.projection ⁻¹' R)
    {Fmark : Set M} (hFmark : Fmark ⊆ frontier R) {j : V2 → st.Carrier}
    (hj : PolyhedralPLInCharts st.charts j D)
    (hjemb : Topology.IsEmbedding (fun x : D => j x))
    (hjB : MapsTo j D (frontier N)) (rim : C(Q, Fmark))
    (hrim : ∀ x : Q, st.projection (j x) = (rim x : M)) :
    ∃ k : V2 → st.Carrier, PolyhedralPLInCharts st.charts k D ∧
      Topology.IsEmbedding (fun x : D => k x) ∧
      MapsTo k D (st.projection ⁻¹' R) ∧ EqOn k j Q ∧
      (∀ x : Q, st.projection (k x) = (rim x : M)) ∧
      ∀ x : D, k x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q := by
  obtain ⟨k, hk, hki, hkN, hfix, hproper⟩ :=
    exists_original_boundary_disk_push hN heN hj hjemb hjB
  have hkrim (x : Q) : st.projection (k x) = (rim x : M) := by
    rw [hfix x.property]
    exact hrim x
  refine ⟨k, hk, hki, fun x hx => hNR (hkN hx), hfix, hkrim, ?_⟩
  intro x
  constructor
  · intro hfront
    by_contra hxQ
    have hxN : k x ∈ interior N :=
      (mem_interior_iff_notMem_frontier (hkN x.property)).mpr
        (fun h => hxQ ((hproper x).mp h))
    exact hfront.2 (interior_mono hNR hxN)
  · intro hxQ
    rw [st.frontier_region R]
    change st.projection (k x) ∈ frontier R
    rw [hkrim ⟨x, hxQ⟩]
    exact hFmark (rim ⟨x, hxQ⟩).property

/-- The same terminal geometry constructs its actual embedded
proper disk with the whole original mark and subgroup exclusion.
The boundary cycle, disk, normalization and inward collar are all
produced internally. Finite tower descent is still separate.
See Dehn025--026 and complete022, sections6--8. -/
theorem Stage.exists_marked_terminal_proper_disk (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsCompact N)
    (heN : PoincareMT.M76.PLDomain st.charts N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (Fmark : Set M) (hFmark : Fmark ⊆ frontier R) (gamma : C(Q, Fmark))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space))
    (F : st.Carrier → G)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (Jmodel : N ≃ₜ K.space) (g : G → N)
    (hJF : ∀ x : N, (Jmodel x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (Jmodel.symm z : st.Carrier))
    (hgPL : PolyhedralPLInCharts st.charts (fun z => (g z : st.Carrier)) K.space)
    (hAs : A.space = F '' frontier N)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (hterminal : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    {base : Fmark} (p : Path base (gamma squareRimBase))
    (J : Subgroup (FundamentalGroup Fmark base))
    (houtside : p.whiskeredLoopClass (squareRimLoop.map gamma.continuous) ∉ J) :
    ∃ (j : V2 → st.Carrier) (rim : C(Q, Fmark)) (q : Path base (rim squareRimBase)),
      PolyhedralPLInCharts st.charts j D ∧
      Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D (st.projection ⁻¹' R) ∧
      (∀ x : Q, st.projection (j x) = (rim x : M)) ∧
      (∀ x : D, j x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q) ∧
      q.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J := by
  obtain ⟨j, rim, q, hj, hji, hjB, hrim, _, hout⟩ :=
    st.exists_marked_terminal_boundary_disk hSD hN.isClosed hDN hNR
      Fmark hFmark gamma hpair a H ha F hFPL K A hK hAK hfull Jmodel g hJF hg hgPL
      hAs hstars hterminal p J houtside
  obtain ⟨k, hk, hki, hkR, _, hkrim, hkproper⟩ :=
    st.exists_pushed_marked_disk hN heN hNR hFmark hj hji hjB rim hrim
  exact ⟨k, rim, q, hk, hki, hkR, hkrim, hkproper, hout⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coverings.Mathlib.TwoSheetCoverModel
section
/-!
# Actual double covers in the universe of their base

Fiberwise equivalences identify an actual double cover with the type
`X × Fin 2`. Its topology is transported from the original covering
space, and is not asserted to be the product topology. This controls
the universe of stages without changing a covering map or its base.
See Hatcher, Algebraic Topology, Section 1.3, pp. 67--70, Hatcher's
3-manifold notes, pp. 45--46, and M76 Dehn derivation 004.
-/

set_option autoImplicit false

universe u v

open Set

namespace CoveringTwoSheet

/-- Choose labels for the literal two-point fibers of the supplied map.
This is only a set equivalence; no product-topology claim is made.
See Dehn derivation 004 and Hatcher, Algebraic Topology, pp. 67--70. -/
noncomputable def equivProduct {E : Type v} {X : Type u} (p : E → X)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) : E ≃ X × Fin 2 := by
  classical
  let e : ∀ x, (p ⁻¹' {x}) ≃ Fin 2 := fun x => by
    letI := (finite_of_ncard_ne_zero (by rw [htwo x]; decide)).fintype
    exact Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard _).trans (htwo x))
  exact (Equiv.sigmaPreimageEquiv p).symm.trans (Equiv.sigmaEquivProdOfEquiv e)

/-- The labels leave the complete covering projection unchanged.
See Dehn derivation 004. -/
theorem fst_equivProduct {E : Type v} {X : Type u} (p : E → X)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) (y : E) :
    (equivProduct p htwo y).1 = p y := rfl

/-- Every literal fiber of the first projection on the underlying
two-sheet type has cardinal two, independently of its topology.
See Dehn derivation 004. -/
theorem ncard_fiber_fst {X : Type u} (x : X) :
    ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}).ncard = 2 := by
  let e : ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}) ≃ Fin 2 :=
    { toFun := fun y => y.val.2
      invFun := fun b => ⟨(x, b), rfl⟩
      left_inv := fun y => Subtype.ext (Prod.ext y.property.symm rfl)
      right_inv := fun _ => rfl }
  change Nat.card ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}) = 2
  rw [Nat.card_congr e, Nat.card_fin]

end CoveringTwoSheet

namespace IsCoveringMap

/-- An actual connected Hausdorff double cover has an isomorphic model
whose underlying type is in the universe of its original base. The
displayed topology is the transported covering topology and the whole
projection is retained pointwise. See Hatcher pp. 67--70 and Dehn
derivation 004. -/
theorem exists_two_sheet_model
    {E : Type v} {X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [ConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) :
    ∃ t : TopologicalSpace (X × Fin 2),
      letI := t
      ∃ H : (X × Fin 2) ≃ₜ E,
        (∀ z, p (H z) = z.1) ∧ T2Space (X × Fin 2) ∧
        ConnectedSpace (X × Fin 2) ∧
        IsCoveringMap (Prod.fst : X × Fin 2 → X) ∧
        ∀ x, ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}).ncard = 2 := by
  let b := CoveringTwoSheet.equivProduct p htwo
  let : TopologicalSpace (X × Fin 2) := b.symm.topologicalSpace
  let H : (X × Fin 2) ≃ₜ E := b.symm.homeomorph
  have hH (z : X × Fin 2) : p (H z) = z.1 := by
    exact congrArg Prod.fst (b.apply_symm_apply z)
  have hT2 : T2Space (X × Fin 2) := H.symm.t2Space
  have hconn : ConnectedSpace (X × Fin 2) :=
    H.symm.surjective.connectedSpace H.symm.continuous
  have hproj : (p ∘ H) = (Prod.fst : X × Fin 2 → X) := funext hH
  have hcover : IsCoveringMap (Prod.fst : X × Fin 2 → X) := by
    rw [← hproj]
    exact hp.comp_homeomorph H
  exact ⟨inferInstance, H, hH, hT2, hconn, hcover, CoveringTwoSheet.ncard_fiber_fst⟩

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.CoveringPLSuccessor
section
/-!
# Actual based covering successors of finite polyhedral maps

The original simply connected polyhedral source lifts through a supplied
cover. Its actual image has connected open deformation neighborhoods in
the lifted PL coordinates. See Hatcher Theorem 3.1, pp. 45--46,
Hamilton 1976, p. 66 and M76 derivation 315.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace IsCoveringMap

/-- Lift the complete original source carrier with its prescribed
basepoint. The arbitrary extension off that carrier is used only to fit
the existing finite PL interface. See Hatcher Theorem 3.1, pp. 45--46
and M76 derivation 315. -/
theorem exists_polyhedralPL_lift
    {D E M X ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace X]
    {p : X → M} (hp : IsCoveringMap p)
    {c : ι → OpenPartialHomeomorph M E}
    (d : ι × X → OpenPartialHomeomorph X E)
    (hcenter : ∀ i x, p x ∈ (c i).source → x ∈ (d (i, x)).source)
    (hval : ∀ k, EqOn (d k) ((c k.1) ∘ p) (d k).source)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    {f : D → M} (hf : PolyhedralPLInCharts c f S.space)
    (v0 : S.space) (x0 : X) (hx0 : p x0 = f v0) :
    ∃ g : D → X, g v0 = x0 ∧ EqOn (p ∘ g) f S.space ∧
      PolyhedralPLInCharts d g S.space := by
  classical
  let F : C(S.space, M) := ⟨fun x => f x, hf.continuousOn.domRestrict⟩
  obtain ⟨G, ⟨hG0, hpG⟩, _⟩ := hp.existsUnique_continuousMap_lifts F v0 x0 hx0
  let g : D → X := fun x => if hx : x ∈ S.space then G ⟨x, hx⟩ else x0
  have hg (x : S.space) : g x = G x := by simp only [g, dif_pos x.property]
  have hgc : ContinuousOn g S.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact G.continuous.congr (fun x => (hg x).symm)
  have hpg : EqOn (p ∘ g) f S.space := by
    intro x hx
    change p (g x) = f x
    rw [hg ⟨x, hx⟩]
    exact congrFun hpG ⟨x, hx⟩
  exact ⟨g, (hg v0).trans hG0, hpg, hf.lift d hcenter hval S hS hgc hpg⟩

/-- A supplied covering map produces the next connected open ambient
stage around the actual lifted image. The support is chosen before any
superlevel, and the same deformation preserves the original cut pulled
back from the previous stage. See Hatcher Theorem 3.1, pp. 45--46,
Hamilton p. 66 and M76 derivation 315. -/
theorem exists_polyhedralPL_open_successor
    {D E M X ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X]
    {p : X → M} (hp : IsCoveringMap p)
    (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    {f : D → M} (hf : PolyhedralPLInCharts e f S.space)
    (v0 : S.space) (x0 : X) (hx0 : p x0 = f v0)
    {W : Set M} (hW : IsOpen W) (hfW : MapsTo f S.space W)
    {r : M → ℝ} (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) :
    ∃ (d : ι × X → OpenPartialHomeomorph X E) (g : D → X),
      (∀ x, ∃ k, x ∈ (d k).source) ∧
      (∀ k l, (d k).symm.trans (d l) ∈ piecewiseAffineGroupoid E) ∧
      (∀ k, (d k : X → E) = (e k.1) ∘ p) ∧
      (∀ k, LocallyPiecewiseAffineOn ((r ∘ p) ∘ (d k).symm) (d k).target) ∧
      g v0 = x0 ∧ EqOn (p ∘ g) f S.space ∧ PolyhedralPLInCharts d g S.space ∧
      ∃ (z : X → ℝ) (Q : Set X), IsCompact Q ∧ Q ⊆ p ⁻¹' W ∧
        Continuous z ∧ (∀ x, x ∉ Q → z x = 0) ∧
        (∀ k, LocallyPiecewiseAffineOn (z ∘ (d k).symm) (d k).target) ∧
        (∀ x ∈ g '' S.space, z x = 1) ∧
        ∀ c : ℝ, 0 < c → c < 1 →
          let P : Set X := {x | c ≤ z x}
          let O : Set X := {x | c < z x}
          IsCompact P ∧ IsOpen O ∧ PathConnectedSpace O ∧
            g '' S.space ⊆ O ∧ O ⊆ P ∧ P ⊆ p ⁻¹' W ∧
            ∃ (a : C(O, O))
              (H : (ContinuousMap.id O).HomotopyRel a {x : O | (x : X) ∈ g '' S.space}),
              range a = {x : O | (x : X) ∈ g '' S.space} ∧
              (∀ (t : I) (x : O), 0 ≤ r (p x) → 0 ≤ r (p (H (t, x)))) ∧
              (∀ (t : I) (x : O), r (p x) = 0 → r (p (H (t, x))) = 0) ∧
              ∀ (t : I) (x : O), z (H (t, x)) =
                (1 - (t : ℝ)) * z x + (t : ℝ) := by
  obtain ⟨d, hdcover, hdcenter, _, hdtarget, hdval, hdinv, hdcompat⟩ :=
    hp.isLocalHomeomorph.exists_piecewiseAffine_coordinate_cover_over e hcover hcompat
  obtain ⟨g, hg0, hpg, hg⟩ := hp.exists_polyhedralPL_lift d
    (fun i x => (hdcenter i x).mpr)
    (fun k x _ => congrFun (hdval k) x) S hS hf v0 x0 hx0
  have hrUp : ∀ k, LocallyPiecewiseAffineOn ((r ∘ p) ∘ (d k).symm) (d k).target := by
    intro k
    apply ((hrPL k.1).mono (d k).open_target (hdtarget k)).congr
    intro y hy
    exact congrArg r (hdinv k hy).symm
  have hgW : MapsTo g S.space (p ⁻¹' W) := by
    intro x hx
    change (p ∘ g) x ∈ W
    rw [hpg hx]
    exact hfW hx
  obtain ⟨z, Q, hQ, hQW, hz, hzoff, hzPL, hzA, hlevel⟩ :=
    OpenPartialHomeomorph.exists_polyhedral_image_open_cut_deformation d hdcompat hdcover
      S hS hg (hW.preimage hp.continuous) hgW (hr.comp hp.continuous) hrUp
  have hA : IsPathConnected (g '' S.space) := by
    have h := isPathConnected_range hg.continuousOn.domRestrict
    simpa only [range_domRestrict] using h
  refine ⟨d, g, hdcover, hdcompat, hdval, hrUp, hg0, hpg, hg,
    z, Q, hQ, hQW, hz, hzoff, hzPL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hP, hO, hAO, hOP, hPW, a, H, ha, hpos, hzero, hmass⟩ := hlevel c hc hc1
  have hconn : PathConnectedSpace {x : X | c < z x} := by
    apply H.toHomotopy.pathConnectedSpace_of_range
    rw [ha]
    exact hA.preimage_coe hAO
  exact ⟨hP, hO, hconn, hAO, hOP, hPW, a, H, ha, hpos, hzero, hmass⟩

end IsCoveringMap
end
