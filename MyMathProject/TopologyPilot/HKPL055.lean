-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL041
import MyMathProject.TopologyPilot.HKPL048
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL054

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.MarkedFrontierNeighborhood
section
set_option maxHeartbeats 1200000
/-!
# Open neighborhoods preserving an entire frontier mark

A relatively open frontier mark has an ambient open neighborhood that
also contains the whole region interior and meets the frontier in exactly
the original mark. Proper marked disks lie in this neighborhood, so tubes
can be narrowed there without changing the mark.
-/

set_option autoImplicit false
open Set

namespace PoincareMT.M76.Dehn

/-- Thicken the frontier mark while retaining its exact whole-frontier trace. -/
theorem exists_open_frontier_mark_neighborhood
    {X : Type*} [TopologicalSpace X] {R F : Set X}
    (hF : F ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F)) :
    ∃ O : Set X, IsOpen O ∧ interior R ∪ F ⊆ O ∧ O ∩ frontier R = F := by
  obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.mp hopen
  have htrace (x : X) (hx : x ∈ frontier R) : x ∈ U ↔ x ∈ F := by
    exact Set.ext_iff.mp hUF ⟨x, hx⟩
  refine ⟨interior R ∪ U, isOpen_interior.union hU, ?_, ?_⟩
  · intro x hx
    exact hx.elim Or.inl (fun h ↦ Or.inr ((htrace x (hF h)).mpr h))
  · ext x
    constructor
    · rintro ⟨hx | hx, hfront⟩
      · exact (hfront.2 hx).elim
      · exact (htrace x hfront).mp hx
    · intro hx
      exact ⟨Or.inr ((htrace x (hF hx)).mpr hx), hF hx⟩

/-- A proper marked map lies in an ambient open set whose entire frontier
trace is precisely its original mark. No tube-locality input is required. -/
theorem exists_open_neighborhood_of_proper_marked_map
    {X A : Type*} [TopologicalSpace X] {R F : Set X} {S B : Set A} {f : A → X}
    (hF : F ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (hin : MapsTo f S R) (hproper : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ B)
    (hmark : MapsTo f B F) :
    ∃ O : Set X, IsOpen O ∧ MapsTo f S O ∧ O ∩ frontier R = F := by
  obtain ⟨O, hO, hsub, htrace⟩ := exists_open_frontier_mark_neighborhood hF hopen
  refine ⟨O, hO, ?_, htrace⟩
  intro x hx
  apply hsub
  by_cases hfront : f x ∈ frontier R
  · exact Or.inr (hmark ((hproper x hx).mp hfront))
  · apply Or.inl
    by_contra hni
    exact hfront ⟨subset_closure (hin hx), hni⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalTubeSourceStrips
section
set_option maxHeartbeats 1200000
/-!
# Source strips constructed from the same whole model clips

Compose each normalized diagonal with the actual whole branch inverse.
Global model separation and complete source confinement identify every
point of the original disk above the entire tube, including its boundary.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

open PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "C3" => (P2 × ℝ)

theorem originalStripSheet_finitePL (i : Bool) :
    FinitePiecewiseAffineOn (originalStripSheet i) source := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let a := (y.prod (if i then -y else y)).prod x
  have ha : (a : P2 → C3) = originalStripSheet i := by
    funext p
    cases i <;> rfl
  rw [← ha]
  exact ⟨J, hJ, hJs, J.affineOnFaces_affine a⟩

theorem exists_original_tube_source_strips
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V2)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V2 → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (hclip : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, FinitePiecewiseAffineOn (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    {D : Set V2} (hPD : ∀ i, (P i).space ⊆ D)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (hconfine : D ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (htauPL : FinitePiecewiseAffineOn tau tube)
    (htaui : InjOn tau tube) (htauK : MapsTo tau tube K.space)
    (hsheet : ∀ i z, z ∈ tube →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1)) :
    ∃ c : Bool → P2 → V2,
      (∀ i, FinitePiecewiseAffineOn (c i) source ∧ InjOn (c i) source ∧
        MapsTo (c i) source (P (if i then 1 else 0)).space) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      (∀ i p, p ∈ source → f (c i p) = (g (tau (originalStripSheet i p)) : X)) ∧
      InjOn (fun z => (g (tau z) : X)) tube ∧
      D ∩ f ⁻¹' ((fun z => (g (tau z) : X)) '' tube) =
        (c false '' source) ∪ (c true '' source) := by
  classical
  obtain ⟨u, hu, hvalue, hFvalue, hforward, hunique⟩ :=
    exists_original_signed_tube_branch_inverses C K F H g hH hg hsep P T M
      (fun _ => f) hinj hclip hPL himage hMK
  choose v hv hvvalue using fun i => (hu i).1
  let index : Bool → Fin 2 := fun i => if i then 1 else 0
  have hdiag (i : Bool) (p : P2) (hp : p ∈ source) :
      tau (originalStripSheet i p) ∈ (M (index i)).space := by
    apply (hsheet (index i) _ (originalStripSheet_mem_tube i hp)).mpr
    cases i <;> simp [index, originalStripSheet]
  let c : Bool → P2 → V2 := fun i => v (index i) ∘ tau ∘ originalStripSheet i
  have hcv (i : Bool) (p : P2) (hp : p ∈ source) :
      c i p = (u (index i) ⟨tau (originalStripSheet i p), hdiag i p hp⟩ : V2) :=
    (hvvalue (index i) ⟨tau (originalStripSheet i p), hdiag i p hp⟩).symm
  have hcP (i : Bool) : MapsTo (c i) source (P (index i)).space := by
    intro p hp
    rw [hcv i p hp]
    exact ((hclip _).subset (u _ _).property).1
  have hcvalue (i : Bool) (p : P2) (hp : p ∈ source) :
      f (c i p) = (g (tau (originalStripSheet i p)) : X) := by
    rw [hcv i p hp]
    exact hvalue _ _
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hgi : InjOn (fun z => (g (tau z) : X)) tube := by
    intro z hz w hw he
    apply htaui hz hw
    have hh := congrArg F he
    simpa only [hFg _ (htauK hz), hFg _ (htauK hw)] using hh
  have hci (i : Bool) : InjOn (c i) source := by
    intro p hp q hq he
    have hh := congrArg f he
    rw [hcvalue i p hp, hcvalue i q hq] at hh
    have hd := hgi (originalStripSheet_mem_tube i hp)
      (originalStripSheet_mem_tube i hq) hh
    exact congrArg (fun z : C3 => (z.2, z.1.1)) hd
  refine ⟨c, fun i => ⟨(hv (index i)).comp
    (htauPL.comp (originalStripSheet_finitePL i) (fun p hp => originalStripSheet_mem_tube i hp))
      (hdiag i), hci i, hcP i⟩, ?_, hcvalue, hgi, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact disjoint_left.mp hdisj (hcP false hp) (he ▸ hcP true hq)
  · ext x
    constructor
    · rintro ⟨hxD, z, hz, he⟩
      have hxC : f x ∈ C := he ▸ (g (tau z)).property
      have hxbranches := hconfine ⟨hxD, hxC⟩
      have hrecover (i : Bool) (hxP : x ∈ (P (index i)).space) : x ∈ c i '' source := by
        have hxT : x ∈ (T (index i)).space := (hclip _).symm.subset ⟨hxP, hxC⟩
        have hFx : F (f x) = tau z := (congrArg F he).symm.trans (hFg _ (htauK hz))
        have hzM : tau z ∈ (M (index i)).space := by
          rw [← hFx, ← himage]
          exact ⟨x, hxT, rfl⟩
        let p : P2 := (z.2, z.1.1)
        have hp : p ∈ source := ⟨hz.2, hz.1.1⟩
        have hd : originalStripSheet i p = z := by
          have hs := (hsheet (index i) z hz).mp hzM
          cases i <;> norm_num [index] at hs <;>
            exact Prod.ext (Prod.ext rfl hs.symm) rfl
        refine ⟨p, hp, ?_⟩
        apply hinj (index i) (hcP i hp) hxP
        rw [hcvalue i p hp, hd]
        exact he
      rcases hxbranches with hx0 | hx1
      · exact Or.inl (hrecover false hx0)
      · exact Or.inr (hrecover true hx1)
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨hPD 0 (hcP false hp), originalStripSheet false p,
          originalStripSheet_mem_tube false hp, (hcvalue false p hp).symm⟩
      · exact ⟨hPD 1 (hcP true hp), originalStripSheet true p,
          originalStripSheet_mem_tube true hp, (hcvalue true p hp).symm⟩

theorem exists_original_parameterized_tube_source_strips
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ))
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V2)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V2 → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (hclip : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, FinitePiecewiseAffineOn (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    {D : Set V2} (hPD : ∀ i, (P i).space ⊆ D)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (hconfine : D ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (htauPL : FinitePiecewiseAffineOn tau tube)
    (htaui : InjOn tau tube) (htauK : MapsTo tau tube K.space)
    (hsheet : ∀ i z, z ∈ tube →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1))
    (A : Fin 2 → Set V2) (alpha : ∀ i, Icc (0 : ℝ) 1 ≃ₜ A i)
    (hAP : ∀ i, A i ⊆ (P i).space)
    (haxis : ∀ i (t : Icc (0 : ℝ) 1), tau ((0, 0), t) = F (f (alpha i t))) :
    ∃ c : Bool → P2 → V2,
      (∀ i, FinitePiecewiseAffineOn (c i) source ∧
        Topology.IsEmbedding (fun p : source => c i p) ∧ MapsTo (c i) source D) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      PolyhedralPLInCharts e (fun z => (g (tau z) : X)) tube ∧
      Topology.IsEmbedding (fun z : tube => (g (tau z) : X)) ∧
      (∀ i p, p ∈ source → f (c i p) = (g (tau (originalStripSheet i p)) : X)) ∧
      D ∩ f ⁻¹' ((fun z => (g (tau z) : X)) '' tube) =
        (c false '' source) ∪ (c true '' source) ∧
      (∀ i (t : Icc (0 : ℝ) 1), c i (t, 0) = alpha (if i then 1 else 0) t) ∧
      (∀ i, c i '' arm 0 = A (if i then 1 else 0)) ∧
      ∀ (Z : Set X) (Q : Set V2),
        (∀ x ∈ D, f x ∈ Z ↔ x ∈ Q) →
        (∀ z ∈ tube, (g (tau z) : X) ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) →
        ∀ i p, p ∈ source → (c i p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) := by
  obtain ⟨c, hc, hcd, hcv, hti, hfull⟩ := exists_original_tube_source_strips
    C K F H g hH hg hsep P T M f hinj hclip hPL himage hMK hPD hdisj
      hconfine tau htauPL htaui htauK hsheet
  have hphysical : PolyhedralPLInCharts e (fun z => (g (tau z) : X)) tube := by
    obtain ⟨J, hJ, hJs, hJa⟩ := htauPL
    have hm : MapsTo tau J.space K.space := by simpa only [hJs] using htauK
    have hh := hgPL.comp_finitePiecewiseAffineOn J hJ
      (show FinitePiecewiseAffineOn tau J.space from ⟨J, hJ, rfl, hJa⟩) hm
    simpa only [hJs, Function.comp_def] using hh
  have hcompact : IsCompact source := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace source := isCompact_iff_compactSpace.mp hcompact
  let : CompactSpace tube := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hce (i : Bool) : Topology.IsEmbedding (fun p : source => c i p) :=
    ((hc i).1.continuousOn.restrict.isClosedEmbedding (fun p q he =>
      Subtype.ext ((hc i).2.1 p.property q.property he))).isEmbedding
  have hte : Topology.IsEmbedding (fun z : tube => (g (tau z) : X)) :=
    (hphysical.continuousOn.restrict.isClosedEmbedding (fun z w he =>
      Subtype.ext (hti z.property w.property he))).isEmbedding
  have hcD (i : Bool) : MapsTo (c i) source D := fun p hp => hPD _ ((hc i).2.2 hp)
  have hcenter (i : Bool) (t : Icc (0 : ℝ) 1) :
      c i (t, 0) = alpha (if i then 1 else 0) t := by
    have hp : ((t : ℝ), (0 : ℝ)) ∈ source := ⟨t.property, by norm_num⟩
    apply hinj (if i then 1 else 0) ((hc i).2.2 hp) (hAP _ (alpha _ t).property)
    rw [hcv i _ hp]
    have hd : originalStripSheet i ((t : ℝ), 0) = (((0, 0), (t : ℝ)) : C3) := by
      cases i <;> simp [originalStripSheet]
    rw [hd]
    apply hsep _ (g _).property
    have hz : ((0, 0), (t : ℝ)) ∈ tube := ⟨⟨by norm_num, by norm_num⟩, t.property⟩
    have hgF : F (g (tau ((0, 0), t))) = tau ((0, 0), t) := by
      rw [← hH (g _)]
      have he : g (tau ((0, 0), t)) = H.symm ⟨tau ((0, 0), t), htauK hz⟩ :=
        Subtype.ext (hg ⟨tau ((0, 0), t), htauK hz⟩)
      rw [he, H.apply_symm_apply]
    exact hgF.trans (haxis _ t)
  refine ⟨c, fun i => ⟨(hc i).1, hce i, hcD i⟩, hcd, hphysical, hte, hcv,
    hfull, hcenter, ?_, ?_⟩
  · intro i
    ext x
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      change u = 0 at hu
      subst u
      rw [hcenter i ⟨t, ht⟩]
      exact (alpha _ _).property
    · intro hx
      let t := (alpha (if i then 1 else 0)).symm ⟨x, hx⟩
      refine ⟨(t, 0), ⟨t.property, rfl⟩, ?_⟩
      exact (hcenter i t).trans (congrArg Subtype.val ((alpha _).apply_symm_apply ⟨x, hx⟩))
  · intro Z Q hfQ htQ i p hp
    rw [← hfQ _ (hcD i hp), hcv i p hp, htQ _ (originalStripSheet_mem_tube i hp)]
    rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedCounts
section
set_option maxHeartbeats 1200000
/-!
# Intrinsic decrease under retention of paired double components

The new component count is computed from its actual double locus. Only
whole old components with a retained partner survive. Removing an old
boundary component strictly lowers the boundary-component count; the
number of components avoiding the boundary cannot increase.
-/

set_option autoImplicit false

open Set Topology

namespace PoincareMT.M76.Dehn

/-- Exact intrinsic counts on the transported double locus. -/
theorem retained_double_component_counts
    {E Y X I : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] [Finite I]
    {S G K Q : Set E} {G' Q' : Set Y} {f : E → X}
    (U : I → Set E) (mate : I → I) (partner : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (hpartner : ∀ x : G, f x = f (partner x))
    (hne : ∀ x : G, (x : E) ≠ partner x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (partner x : E))
    (hmate : ∀ (i : I) (x : G), (x : E) ∈ U i → (partner x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K)
    (j : K → Y) (hj : Function.Injective j) (hc : Continuous j)
    (hnew : G' = j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q) :
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q')).ncard =
      {i | U i ⊆ K ∧ U (mate i) ⊆ K ∧ (U i ∩ Q).Nonempty}.ncard ∧
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q'))ᶜ.ncard =
      {i | U i ⊆ K ∧ U (mate i) ⊆ K ∧ Disjoint (U i) Q}.ncard := by
  let P (i : I) : Prop := U i ⊆ K ∧ U (mate i) ⊆ K
  let V (i : {i // P i}) : Set Y := j '' ((Subtype.val : K → E) ⁻¹' U i.val)
  have hnew' : ⋃ i, V i = G' := by
    rw [hnew, retained_double_locus_eq_paired_components U mate partner hG hcover
      hpartner hne hunique hmate hKS hwhole]
    simp only [preimage_iUnion, image_iUnion, V, P]
  obtain ⟨hv, hvdisj, hvmeet, hvavoid⟩ := retained_component_image_properties
    U P j hj hc hcompact hconn hdisj (fun _ h ↦ h.1) hmark
  have hcounts := connected_components_mark_counts_of_ambient_partition V
    (fun i ↦ (hv i).1.isClosed) hvdisj hnew' (fun i ↦ (hv i).2) Q'
  have hcount (p : I → Prop) :
      {i : {i // P i} | p i.val}.ncard = {i : I | P i ∧ p i}.ncard := by
    rw [← Set.ncard_image_of_injective _ (@Subtype.val_injective I P)]
    congr 1
    ext i
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right]
    constructor
    · rintro ⟨l, ⟨hl, hp⟩, rfl⟩
      exact ⟨hl, hp⟩
    · rintro ⟨hi, hp⟩
      exact ⟨i, ⟨hi, hp⟩, rfl⟩
  constructor
  · rw [hcounts.1]
    simp only [V, hvmeet]
    simpa only [P, and_assoc] using hcount (fun i ↦ (U i ∩ Q).Nonempty)
  · rw [hcounts.2]
    simp only [V, hvavoid]
    simpa only [P, and_assoc] using hcount (fun i ↦ Disjoint (U i) Q)

/-- Removing any actual old boundary component gives strict decrease,
while the count of components avoiding the boundary cannot increase. -/
theorem retained_double_component_counts_decrease
    {E Y X I : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] [Finite I]
    {S G K Q : Set E} {G' Q' : Set Y} {f : E → X}
    (U : I → Set E) (mate : I → I) (partner : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (hpartner : ∀ x : G, f x = f (partner x))
    (hne : ∀ x : G, (x : E) ≠ partner x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (partner x : E))
    (hmate : ∀ (i : I) (x : G), (x : E) ∈ U i → (partner x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K)
    (j : K → Y) (hj : Function.Injective j) (hc : Continuous j)
    (hnew : G' = j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q)
    (i : I) (hiQ : (U i ∩ Q).Nonempty) (hiK : ¬ U i ⊆ K) :
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q')).ncard <
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q)).ncard ∧
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q'))ᶜ.ncard ≤
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q))ᶜ.ncard := by
  obtain ⟨hnewmark, hnewaway⟩ := retained_double_component_counts U mate partner
    hG hcover hcompact hconn hdisj hpartner hne hunique hmate hKS hwhole j hj hc hnew hmark
  obtain ⟨holdmark, holdaway⟩ := connected_components_mark_counts_of_ambient_partition
    U (fun i ↦ (hcompact i).isClosed) hdisj hcover hconn Q
  rw [hnewmark, hnewaway, holdmark, holdaway]
  constructor
  · apply Set.ncard_lt_ncard (ht := Set.toFinite _)
    refine ⟨fun _ h ↦ h.2.2, ?_⟩
    intro h
    exact hiK (h hiQ).1
  · exact Set.ncard_le_ncard (fun _ h ↦ h.2.2)

/-- Removing an actual interior component strictly decreases the interior
count, while the boundary count cannot increase. This is the circle-surgery
counterpart of the boundary-arc decrease. -/
theorem retained_double_component_interior_counts_decrease
    {E Y X I : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] [Finite I]
    {S G K Q : Set E} {G' Q' : Set Y} {f : E → X}
    (U : I → Set E) (mate : I → I) (partner : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (hpartner : ∀ x : G, f x = f (partner x))
    (hne : ∀ x : G, (x : E) ≠ partner x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (partner x : E))
    (hmate : ∀ (i : I) (x : G), (x : E) ∈ U i → (partner x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K)
    (j : K → Y) (hj : Function.Injective j) (hc : Continuous j)
    (hnew : G' = j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q)
    (i : I) (hiQ : Disjoint (U i) Q) (hiK : ¬ U i ⊆ K) :
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q')).ncard ≤
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q)).ncard ∧
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q'))ᶜ.ncard <
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q))ᶜ.ncard := by
  obtain ⟨hnewmark, hnewaway⟩ := retained_double_component_counts U mate partner
    hG hcover hcompact hconn hdisj hpartner hne hunique hmate hKS hwhole j hj hc hnew hmark
  obtain ⟨holdmark, holdaway⟩ := connected_components_mark_counts_of_ambient_partition
    U (fun i ↦ (hcompact i).isClosed) hdisj hcover hconn Q
  rw [hnewmark, hnewaway, holdmark, holdaway]
  constructor
  · exact Set.ncard_le_ncard (fun _ h ↦ h.2.2)
  · apply Set.ncard_lt_ncard (ht := Set.toFinite _)
    refine ⟨fun _ h ↦ h.2.2, ?_⟩
    intro h
    exact hiK (h hiQ).1

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalResolutionComponentDecrease
section
set_option maxHeartbeats 1200000
/-!
# Actual component decrease in both original strip resolutions

Both constructed candidates strictly reduce the intrinsic count of source
double components meeting the rim. Neither increases the count avoiding
the rim. Retention, full double-locus transport and removal of the selected
pair are derived from the same original tube and source components.
See Dehn022, section 11, and Dehn039, section 8.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Both actual normalized candidates have strictly fewer boundary double
components, with no increase in interior double components. -/
theorem OriginalNormalizedResolutionPairData.component_counts_decrease
    {F X ι I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [Finite I] {e : ι → OpenPartialHomeomorph X F}
    {f : V2 → X} {Z : Set X} {base : Z} {H : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : OriginalResolutionWordExclusionData f Z base H c τ (1 / 4)}
    (P : OriginalNormalizedResolutionPairData e D)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (U : I → Set V2) (mate : I → I)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hpartner : ∀ x : doubleLocusOn f D2, f x = f (partner x))
    (hne : ∀ x : doubleLocusOn f D2, (x : V2) ≠ partner x)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (partner x : V2) ∈ U (mate i))
    (a b : I) (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    (doubleBoundaryComponentCount P.gU D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount P.gU D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2) ∧
    (doubleBoundaryComponentCount P.gV D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount P.gV D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2) := by
  obtain ⟨hwholeU, hwholeV, hiQ, hnotU, hnotV⟩ := D.whole_double_components
    hci hcS hcQ hdisj hτ hfull h0 h1 U a b hcover hconn hpairwise ha hb
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  have hcount (g : V2 → X) (K : Set V2) (j : K → V2)
      (facts : RetainedSquareMapFacts f g K j)
      (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) (hnot : ¬ U a ⊆ K) :
      doubleBoundaryComponentCount g D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
        doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 := by
    exact retained_double_component_counts_decrease U mate partner rfl hcover
      hcompact hconn hpairwise hpartner hne hunique hmate facts.old_subset hwhole j
      facts.injective facts.continuous facts.double_locus facts.boundary a hiQ hnot
  exact ⟨hcount P.gU _ P.retainedUpperCopy factsU hwholeU hnotU,
    hcount P.gV _ P.retainedAlternateCopy factsV hwholeV hnotV⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalResolutionProperness
section
set_option maxHeartbeats 1200000
/-!
# Whole-frontier properness and two-point fibers of the actual candidates

The complete candidate images lie in the original disk image and tube.
Their marked-rim equations therefore imply properness against the entire
region frontier. Exact retained double relations prevent new triple fibers.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}

/-- The actual candidates introduce no target points outside the union
of the original disk image and the whole original tube image. -/
theorem OriginalNormalizedResolutionPairData.images_subset_original
    (P : OriginalNormalizedResolutionPairData e D) :
    P.gU '' D2 ⊆ f '' D2 ∪ τ '' tube ∧ P.gV '' D2 ⊆ f '' D2 ∪ τ '' tube := by
  have hAS : D.A ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : D.M ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : D.C ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inr hx))
  have hreplace (alternatePair positive : Bool) :
      (τ ∘ tubeArmOrientation D.s0 D.s1) ''
        (resolutionMap (1 / 4) alternatePair positive '' source) ⊆ f '' D2 ∪ τ '' tube := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    apply Or.inr
    exact ⟨tubeArmOrientation D.s0 D.s1 (resolutionMap (1 / 4) alternatePair positive x),
      (tubeArmOrientation_mem_tube D.s0 D.s1 _).mpr
        (resolutionMap_mapsTo_tube (by norm_num) alternatePair positive hx), rfl⟩
  constructor
  · rw [P.imageU]
    exact union_subset (union_subset ((image_mono hAS).trans subset_union_left)
      (hreplace false true)) ((image_mono hCS).trans subset_union_left)
  · rw [P.imageV]
    exact union_subset (union_subset (union_subset (union_subset
      ((image_mono hAS).trans subset_union_left) (hreplace true false))
      ((image_mono hMS).trans subset_union_left)) (hreplace true true))
      ((image_mono hCS).trans subset_union_left)

/-- Region containment and properness against the entire original
frontier hold for both constructed maps, beyond the designated mark alone. -/
theorem OriginalNormalizedResolutionPairData.region_properness
    (P : OriginalNormalizedResolutionPairData e D) {R : Set X}
    (hfR : MapsTo f D2 R) (hτR : MapsTo τ tube R)
    (hffrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hτfrontier : ∀ z ∈ tube, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) :
    MapsTo P.gU D2 R ∧ MapsTo P.gV D2 R ∧
      (∀ x ∈ D2, P.gU x ∈ frontier R ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, P.gV x ∈ frontier R ↔ x ∈ Q2) := by
  have hcommon (y : X) (hy : y ∈ f '' D2 ∪ τ '' tube) :
      y ∈ R ∧ (y ∈ frontier R ↔ y ∈ Z) := by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨hfR hx, (hffrontier x hx).trans (hfZ x hx).symm⟩
    · exact ⟨hτR hz, (hτfrontier z hz).trans (hτZ z hz).symm⟩
  have hU (x : V2) (hx : x ∈ D2) :=
    hcommon (P.gU x) (P.images_subset_original.1 ⟨x, hx, rfl⟩)
  have hV (x : V2) (hx : x ∈ D2) :=
    hcommon (P.gV x) (P.images_subset_original.2 ⟨x, hx, rfl⟩)
  exact ⟨fun x hx ↦ (hU x hx).1, fun x hx ↦ (hV x hx).1,
    fun x hx ↦ (hU x hx).2.trans (P.properU x hx),
    fun x hx ↦ (hV x hx).2.trans (P.properV x hx)⟩

/-- An injective exact transport of the complete distinct-point relation
preserves the old bound of at most one distinct partner. -/
theorem RetainedSquareMapFacts.unique_other_point
    {Y : Type*} {f g : V2 → Y} {S : Set V2} {j : S → V2}
    (facts : RetainedSquareMapFacts f g S j)
    (hold : ∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      f x = f y → f x = f z → x ≠ y → x ≠ z → y = z) :
    ∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      g x = g y → g x = g z → x ≠ y → x ≠ z → y = z := by
  intro x hx y hy z hz hxy hxz hnxy hnxz
  have hxy' : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hnxy⟩
  have hxz' : (x, z) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hz, hxz, hnxz⟩
  rw [facts.double_relation] at hxy' hxz'
  obtain ⟨⟨a, b⟩, ⟨hab, hnab⟩, hpairAB⟩ := hxy'
  obtain ⟨⟨a', d⟩, ⟨had, hnad⟩, hpairAD⟩ := hxz'
  have hja : j a = x := congrArg Prod.fst hpairAB
  have hjb : j b = y := congrArg Prod.snd hpairAB
  have hja' : j a' = x := congrArg Prod.fst hpairAD
  have hjd : j d = z := congrArg Prod.snd hpairAD
  have haa : a' = a := facts.injective (hja'.trans hja.symm)
  subst a'
  have hbd : (b : V2) = d := hold a (facts.old_subset a.property)
    b (facts.old_subset b.property) d (facts.old_subset d.property) hab had hnab hnad
  exact hjb.symm.trans ((congrArg j (Subtype.ext hbd)).trans hjd)

/-- The actual two candidates inherit the old partner uniqueness, hence
have no triple fibers on their full normalized source disks. -/
theorem OriginalNormalizedResolutionPairData.unique_other_points
    (P : OriginalNormalizedResolutionPairData e D)
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2)) :
    (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      P.gU x = P.gU y → P.gU x = P.gU z → x ≠ y → x ≠ z → y = z) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      P.gV x = P.gV y → P.gV x = P.gV z → x ≠ y → x ≠ z → y = z) := by
  have hold : ∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      f x = f y → f x = f z → x ≠ y → x ≠ z → y = z := by
    intro x hx y hy z hz hxy hxz hnxy hnxz
    let x' : doubleLocusOn f D2 := ⟨x, hx, y, hy, hxy, hnxy⟩
    exact (hunique x' y hy hxy hnxy).trans (hunique x' z hz hxz hnxz).symm
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  exact ⟨factsU.unique_other_point hold, factsV.unique_other_point hold⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalSelectedResolutionStep
section
set_option maxHeartbeats 1200000
/-!
# A selected normalized disk with actual double-component decrease

The raw marked disk, original two-strip tube and its actual finite paired
component family construct a selected replacement. Its literal rim stays
outside the same normal subgroup, its image stays in the original region,
and the whole original frontier has precisely the source rim as preimage.
Its intrinsic double-component counts decrease and no triple fiber appears.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct the actual selected finite-decrease step from the raw old
disk and original selected component pair. No candidate, boundary-word
comparison, component-retention or decrease supplier is assumed. -/
theorem exists_original_selected_resolution_with_decrease
    {F X ι I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [Finite I] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {f : V2 → X} {Z : Set X} {base : Z} {H : Subgroup (FundamentalGroup Z base)} [H.Normal]
    (hf : PolyhedralPLInCharts e f D2)
    (rim : C(Q2, Z)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ H)
    (c : Bool → P2 → V2)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube) (hτi : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    {R : Set X} (hfR : MapsTo f D2 R) (hτR : MapsTo τ tube R)
    (hffrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hτfrontier : ∀ z ∈ tube, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (U : I → Set V2) (mate : I → I)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hpartner : ∀ x : doubleLocusOn f D2, f x = f (partner x))
    (hne : ∀ x : doubleLocusOn f D2, (x : V2) ≠ partner x)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (partner x : V2) ∈ U (mate i))
    (a b : I) (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    ∃ (D : OriginalResolutionWordExclusionData f Z base H c τ (1 / 4))
      (P : OriginalNormalizedResolutionPairData e D) (g : V2 → X)
      (rho : Path D.E0.c D.E0.c),
      PolyhedralPLInCharts e g D2 ∧ (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ t : I01, (rho t : X) = g (squareRimLoop t)) ∧
      P.whisker.whiskeredLoopClass rho ∉ H ∧
      doubleBoundaryComponentCount g D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 ∧
      MapsTo g D2 R ∧ (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
        g x = g y → g x = g z → x ≠ y → x ≠ z → y = z) ∧
      ((g = P.gU ∧ rho = P.RU) ∨ (g = P.gV ∧ rho = P.RV)) := by
  obtain ⟨D, P, g, rho, hg, hproper, hrim, hout, hchoice⟩ :=
    exists_original_selected_normalized_resolution e hcompat hf rim hboundary basepath houtside
      c hcPL hci hcS hcQ hdisj hτ h0 h1 hfZ hτZ
  have hcounts := P.component_counts_decrease hci hcS hcQ hdisj hτi hfull h0 h1 hfZ
    U mate partner hcover hcompact hconn hpairwise hpartner hne hunique hmate a b ha hb
  have hcount : doubleBoundaryComponentCount g D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 := by
    rcases hchoice with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hcounts.1
    · exact hcounts.2
  obtain ⟨hRU, hRV, hFU, hFV⟩ := P.region_properness hfR hτR hffrontier hτfrontier hfZ hτZ
  have hunique' := P.unique_other_points hτi hfull h0 h1 hfZ partner hunique
  have hgeometry : MapsTo g D2 R ∧ (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
        g x = g y → g x = g z → x ≠ y → x ≠ z → y = z) := by
    rcases hchoice with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hRU, hFU, hunique'.1⟩
    · exact ⟨hRV, hFV, hunique'.2⟩
  exact ⟨D, P, g, rho, hg, hproper, hrim, hout, hcount.1, hcount.2,
    hgeometry.1, hgeometry.2.1, hgeometry.2.2, hchoice⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedPartner
section
set_option maxHeartbeats 1200000
/-!
# The actual partner map after source retention

The original partner restricts to the double locus on the retained set.
Conjugating by the literal source copy constructs the new involution.
Its value equations and unique-mate property concern the complete new disk.
-/

set_option autoImplicit false

open Set Metric Topology

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- The literal retained copy identifies the restricted old double locus
homeomorphically with the entire new double locus. -/
theorem RetainedSquareMapFacts.exists_double_locus_copy
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j) (hK : IsCompact K) :
    ∃ H : doubleLocusOn f K ≃ₜ doubleLocusOn g D2,
      ∀ x, (H x : V2) = j ⟨x, x.property.1⟩ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hLK : doubleLocusOn f K ⊆ K := fun _ hx ↦ hx.1
  let J : doubleLocusOn f K → V2 := j ∘ Set.inclusion hLK
  have hJ : IsEmbedding J :=
    (facts.continuous.isClosedEmbedding facts.injective).isEmbedding.comp
      (IsEmbedding.inclusion hLK)
  have hrange : range J = doubleLocusOn g D2 := by
    rw [show doubleLocusOn g D2 = _ from facts.double_locus]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, heq, hne⟩ := x.property.2
      exact ⟨⟨x, x.property.1⟩, ⟨⟨y, hy⟩, heq, hne⟩, rfl⟩
    · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
      exact ⟨⟨x, x.property, y, y.property, heq, hne⟩, rfl⟩
  exact ⟨hJ.toHomeomorph.trans (Homeomorph.setCongr hrange), fun _ ↦ rfl⟩

/-- The original partner restricts to a homeomorphism on the actual
double locus of any retained subset. Both preimages are automatically
retained by membership in this double locus. -/
theorem exists_restricted_double_partner
    {X : Type*} {f : V2 → X} {K : Set V2} (hKS : K ⊆ D2)
    (p : doubleLocusOn f D2 ≃ₜ doubleLocusOn f D2)
    (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x)
    (hfree : ∀ x, (p x : V2) ≠ x)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2)) :
    ∃ q : doubleLocusOn f K ≃ₜ doubleLocusOn f K,
      Function.Involutive q ∧
      ∀ x : doubleLocusOn f K,
        ∃ hx : (x : V2) ∈ doubleLocusOn f D2, (q x : V2) = p ⟨x, hx⟩ := by
  have hsub : doubleLocusOn f K ⊆ doubleLocusOn f D2 := by
    rintro x ⟨hx, y, hy, hxy, hne⟩
    exact ⟨hKS hx, y, hKS hy, hxy, hne⟩
  let inc := Set.inclusion hsub
  have hmem (x : doubleLocusOn f K) : (p (inc x) : V2) ∈ doubleLocusOn f K := by
    obtain ⟨y, hy, hxy, hne⟩ := x.property.2
    have hyval := hunique (inc x) y (hKS hy) hxy hne
    exact ⟨hyval ▸ hy, x, x.property.1, hvalue (inc x), hfree (inc x)⟩
  let q (x : doubleLocusOn f K) : doubleLocusOn f K := ⟨p (inc x), hmem x⟩
  have hinc (x : doubleLocusOn f K) : inc (q x) = p (inc x) := rfl
  have hq : Function.Involutive q := by
    intro x
    apply Subtype.ext
    change (p (inc (q x)) : V2) = x
    rw [hinc, hp]
  have hqc : Continuous q :=
    ((p.continuous.comp (continuous_inclusion hsub)).subtype_val).subtype_mk hmem
  let Q : doubleLocusOn f K ≃ₜ doubleLocusOn f K :=
    ⟨⟨q, q, hq, hq⟩, hqc, hqc⟩
  exact ⟨Q, hq, fun x ↦ ⟨hsub x.property, rfl⟩⟩

/-- The complete new double locus carries the transported partner
homeomorphism, with its unique-mate and whole-rim properties. -/
theorem RetainedSquareMapFacts.exists_partner
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j) (hK : IsCompact K)
    (p : doubleLocusOn f D2 ≃ₜ doubleLocusOn f D2)
    (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x)
    (hfree : ∀ x, (p x : V2) ≠ x)
    (hrim : ∀ x, (p x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2)) :
    ∃ q : doubleLocusOn g D2 ≃ₜ doubleLocusOn g D2,
      Function.Involutive q ∧
      (∀ x, g (q x) = g x) ∧ (∀ x, (q x : V2) ≠ x) ∧
      (∀ x, (q x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2) ∧
      (∀ (x : doubleLocusOn g D2) (y : V2), y ∈ D2 →
        g x = g y → (x : V2) ≠ y → y = (q x : V2)) := by
  obtain ⟨H, hH⟩ := facts.exists_double_locus_copy hK
  obtain ⟨r, hr, hrval⟩ := exists_restricted_double_partner facts.old_subset p hp hvalue hfree hunique
  let q := H.symm.trans (r.trans H)
  have hqval (x : doubleLocusOn f K) : q (H x) = H (r x) := by simp [q]
  have hq2 : Function.Involutive q := by
    intro x
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [hqval, hqval, hr]
  have hkeep (x : doubleLocusOn f K) : g (H x) = f x := by
    rw [hH]
    exact facts.keep _
  have hqvalue : ∀ x, g (q x) = g x := by
    intro x
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [hqval, hkeep, hkeep]
    obtain ⟨ha, hval⟩ := hrval a
    rw [hval]
    exact hvalue ⟨a, ha⟩
  have hqfree : ∀ x, (q x : V2) ≠ x := by
    intro x h
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [hqval] at h
    have hra : r a = a := H.injective (Subtype.ext h)
    obtain ⟨ha, hval⟩ := hrval a
    exact hfree ⟨a, ha⟩ (hval.symm.trans (congrArg Subtype.val hra))
  refine ⟨q, hq2, hqvalue, hqfree, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [hqval, hH, hH, facts.boundary, facts.boundary]
    obtain ⟨ha, hval⟩ := hrval a
    rw [hval]
    exact hrim ⟨a, ha⟩
  · intro x y hy hxy hne
    have hold : ∀ a ∈ D2, ∀ b ∈ D2, ∀ d ∈ D2,
        f a = f b → f a = f d → a ≠ b → a ≠ d → b = d := by
      intro a ha b hb d hd hab had hnab hnad
      let aG : doubleLocusOn f D2 := ⟨a, ha, b, hb, hab, hnab⟩
      exact (hunique aG b hb hab hnab).trans (hunique aG d hd had hnad).symm
    exact facts.unique_other_point hold x x.property.1 y hy (q x) (q x).property.1
      hxy (hqvalue x).symm hne (Ne.symm (hqfree x))

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedPartnerPL
section
set_option maxHeartbeats 1200000
/-!
# Finite PL regularity of the transported partner

The retained double locus is a finite union of the actual interval or
polygon components. Restriction to its constructed finite triangulation
and inversion of the literal copy preserve finite PL regularity.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Each constructed component model has an actual finite triangulation. -/
theorem HasRetainedComponentModel.finitePL_id {U : Set V2}
    (h : HasRetainedComponentModel U) : FinitePiecewiseAffineOn (id : V2 → V2) U := by
  rcases h with h | ⟨n, P, _, hP, hPU, _⟩
  · obtain ⟨_, C, _, _, _, e, ⟨f, ⟨K, hK, hKU, _⟩, _⟩, _⟩ := h
    exact ⟨K, hK, hKU, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ V2)⟩
  · exact ⟨P.simplicialComplex hP, P.finite_simplicialComplex_faces hP,
      (P.simplicialComplex_space hP).trans hPU,
      (P.simplicialComplex hP).affineOnFaces_affine (ContinuousAffineMap.id ℝ V2)⟩

namespace PolygonalCrossingResolution

/-- The same homeomorphism supplied by exact double-locus transport is
finite PL once the restricted old locus is finitely triangulated. -/
theorem double_locus_copy_isFinitePL
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J K ∧ ∀ x : K, J x = j x)
    (hL : FinitePiecewiseAffineOn (id : V2 → V2) (doubleLocusOn f K))
    (H : doubleLocusOn f K ≃ₜ doubleLocusOn g D2)
    (hH : ∀ x, (H x : V2) = j ⟨x, x.property.1⟩) : H.IsFinitePL := by
  obtain ⟨J, hJ, hJval⟩ := hPL
  obtain ⟨L, hLf, hLs, _⟩ := hL
  refine ⟨J, ?_, fun x ↦ (hH x).trans (hJval _).symm⟩
  rw [← hLs]
  exact hJ.restrict L hLf (fun _ hx ↦ (hLs ▸ hx).1)

/-- Restriction of the old partner to the actual retained locus is
finite PL on its constructed finite component triangulation. -/
theorem restricted_double_partner_isFinitePL
    {X : Type*} {f : V2 → X} {K : Set V2} (hKS : K ⊆ D2)
    (p : doubleLocusOn f D2 ≃ₜ doubleLocusOn f D2) (hp : p.IsFinitePL)
    (hL : FinitePiecewiseAffineOn (id : V2 → V2) (doubleLocusOn f K))
    (q : doubleLocusOn f K ≃ₜ doubleLocusOn f K)
    (hq : ∀ x : doubleLocusOn f K,
      ∃ hx : (x : V2) ∈ doubleLocusOn f D2, (q x : V2) = p ⟨x, hx⟩) :
    q.IsFinitePL := by
  obtain ⟨P, hP, hPval⟩ := hp
  obtain ⟨L, hLf, hLs, _⟩ := hL
  have hsub : L.space ⊆ doubleLocusOn f D2 := by
    intro x hx
    obtain ⟨hxK, y, hyK, hxy, hne⟩ := hLs ▸ hx
    exact ⟨hKS hxK, y, hKS hyK, hxy, hne⟩
  refine ⟨P, hLs ▸ hP.restrict L hLf hsub, ?_⟩
  intro x
  obtain ⟨hx, hval⟩ := hq x
  exact hval.trans (hPval _)

/-- Whole paired component retention constructs the finite triangulation
needed for the partner restriction, including an empty survivor family. -/
theorem retained_double_locus_finitePL_id
    {X I : Type*} [Finite I] {f : V2 → X} {K : Set V2} (hKS : K ⊆ D2)
    (U : I → Set V2) (mate : I → I)
    (p : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (hmodel : ∀ i, HasRetainedComponentModel (U i))
    (hpartner : ∀ x : doubleLocusOn f D2, f x = f (p x))
    (hne : ∀ x : doubleLocusOn f D2, (x : V2) ≠ p x)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2))
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (p x : V2) ∈ U (mate i))
    (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    FinitePiecewiseAffineOn (id : V2 → V2) (doubleLocusOn f K) := by
  have heq := image_retained_double_locus_eq_paired_components U mate p rfl
    hcover hpartner hne hunique hmate hKS hwhole
  have himage : (Subtype.val : K → V2) ''
      {x : K | ∃ y : K, f x = f y ∧ (x : V2) ≠ y} = doubleLocusOn f K := by
    ext x
    constructor
    · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
      exact ⟨x.property, y, y.property, heq, hne⟩
    · rintro ⟨hx, y, hy, heq, hne⟩
      exact ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, heq, hne⟩, rfl⟩
  rw [himage] at heq
  rw [heq]
  exact FinitePiecewiseAffineOn.iUnion
    (fun i : {i // U i ⊆ K ∧ U (mate i) ⊆ K} ↦ (hmodel i.val).finitePL_id)

/-- The transported partner on the complete new double locus is finite
PL in both directions, with exact unique mates and whole-rim membership. -/
theorem RetainedSquareMapFacts.exists_finitePL_partner
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j) (hK : IsCompact K)
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J K ∧ ∀ x : K, J x = j x)
    (hL : FinitePiecewiseAffineOn (id : V2 → V2) (doubleLocusOn f K))
    (p : doubleLocusOn f D2 ≃ₜ doubleLocusOn f D2)
    (hpPL : p.IsFinitePL) (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x)
    (hfree : ∀ x, (p x : V2) ≠ x)
    (hrim : ∀ x, (p x : V2) ∈ sphere (0 : V2) 1 ↔ (x : V2) ∈ sphere (0 : V2) 1)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2)) :
    ∃ q : doubleLocusOn g D2 ≃ₜ doubleLocusOn g D2,
      q.IsFinitePL ∧ q.symm.IsFinitePL ∧ Function.Involutive q ∧
      (∀ x, g (q x) = g x) ∧ (∀ x, (q x : V2) ≠ x) ∧
      (∀ x, (q x : V2) ∈ sphere (0 : V2) 1 ↔ (x : V2) ∈ sphere (0 : V2) 1) ∧
      (∀ (x : doubleLocusOn g D2) (y : V2), y ∈ D2 →
        g x = g y → (x : V2) ≠ y → y = (q x : V2)) := by
  obtain ⟨q, hq2, hqvalue, hqfree, hqrim, hqunique⟩ :=
    facts.exists_partner hK p hp hvalue hfree hrim hunique
  obtain ⟨H, hH⟩ := facts.exists_double_locus_copy hK
  have hHPL := double_locus_copy_isFinitePL hPL hL H hH
  obtain ⟨r, _, hrval⟩ := exists_restricted_double_partner facts.old_subset p hp hvalue hfree hunique
  have hrPL := restricted_double_partner_isFinitePL facts.old_subset p hpPL hL r hrval
  have heq : q = H.symm.trans (r.trans H) := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    obtain ⟨a, rfl⟩ := H.surjective x
    have hkeep (z : doubleLocusOn f K) : g (H z) = f z := by
      rw [hH]
      exact facts.keep _
    have hvalue' : g (H a) = g (H (r a)) := by
      rw [hkeep, hkeep]
      obtain ⟨ha, hval⟩ := hrval a
      rw [hval]
      exact (hvalue ⟨a, ha⟩).symm
    have hne' : (H a : V2) ≠ H (r a) := by
      intro h
      have haeq : a = r a := H.injective (Subtype.ext h)
      obtain ⟨ha, hval⟩ := hrval a
      exact hfree ⟨a, ha⟩ (hval.symm.trans (congrArg Subtype.val haeq).symm)
    have hmate := hqunique (H a) (H (r a)) (H (r a)).property.1 hvalue' hne'
    simpa using hmate.symm
  have hqPL : q.IsFinitePL := heq ▸ hHPL.symm.trans (hrPL.trans hHPL)
  exact ⟨q, hqPL, hqPL.symm, hq2, hqvalue, hqfree, hqrim, hqunique⟩

end PolygonalCrossingResolution
end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.OriginalRetainedPartner
section
set_option maxHeartbeats 1200000
/-!
# Finite PL partners on the two actual normalized disks

Both retained component families and their finite triangulations are
derived from the original strip geometry. The resulting partner acts
on the entire literal double locus of each constructed candidate.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Each actual candidate has a constructed finite PL, fixed-point-free
partner involution; every distinct equal-target source pair is its pair. -/
theorem OriginalNormalizedResolutionPairData.exists_finitePL_partners
    {F X ι I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    [Finite I] {e : ι → OpenPartialHomeomorph X F}
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}
    (P : OriginalNormalizedResolutionPairData e D)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (U : I → Set V2) (mate : I → I)
    (p : doubleLocusOn f D2 ≃ₜ doubleLocusOn f D2)
    (hpPL : p.IsFinitePL) (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x) (hfree : ∀ x, (p x : V2) ≠ x)
    (hrim : ∀ x, (p x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2))
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hmodel : ∀ i, HasRetainedComponentModel (U i))
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (p x : V2) ∈ U (mate i))
    (a b : I) (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    ∀ g : V2 → X, g = P.gU ∨ g = P.gV →
      ∃ q : doubleLocusOn g D2 ≃ₜ doubleLocusOn g D2,
        q.IsFinitePL ∧ q.symm.IsFinitePL ∧ Function.Involutive q ∧
        (∀ x, g (q x) = g x) ∧ (∀ x, (q x : V2) ≠ x) ∧
        (∀ x, (q x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2) ∧
        (∀ (x : doubleLocusOn g D2) (y : V2), y ∈ D2 →
          g x = g y → (x : V2) ≠ y → y = (q x : V2)) := by
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  obtain ⟨hPLU, hPLV⟩ := P.retained_finitePL_extensions
  obtain ⟨hwholeU, hwholeV, _⟩ := D.whole_double_components hci hcS hcQ hdisj
    hτ hfull h0 h1 U a b hcover hconn hpairwise ha hb
  have hLU := retained_double_locus_finitePL_id factsU.old_subset U mate p hcover hmodel
    (fun x ↦ (hvalue x).symm) (fun x ↦ Ne.symm (hfree x)) hunique hmate hwholeU
  have hLV := retained_double_locus_finitePL_id factsV.old_subset U mate p hcover hmodel
    (fun x ↦ (hvalue x).symm) (fun x ↦ Ne.symm (hfree x)) hunique hmate hwholeV
  intro g hg
  rcases hg with rfl | rfl
  · exact factsU.exists_finitePL_partner (D.diskA.isCompact.union D.diskC.isCompact)
      hPLU hLU p hpPL hp hvalue hfree hrim hunique
  · exact factsV.exists_finitePL_partner
      ((D.diskA.isCompact.union D.diskM.isCompact).union D.diskC.isCompact)
      hPLV hLV p hpPL hp hvalue hfree hrim hunique

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedPairing
section
set_option maxHeartbeats 1200000
/-!
# Pairing the actual surviving components

Restrict the original component involution to pairs with both components
retained. The new point partner carries each literal copied component to
the corresponding restricted mate, including circle components.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- The old component involution restricts to the actual survivor index
type; its value is the original mate index, with no new choices. -/
def retainedComponentMate {I : Type*} (U : I → Set V2) (K : Set V2)
    (mate : I → I) (hmate : Function.Involutive mate) :
    Equiv.Perm {i // U i ⊆ K ∧ U (mate i) ⊆ K} where
  toFun i := ⟨mate i.val, i.property.2, by simpa only [hmate i.val] using i.property.1⟩
  invFun i := ⟨mate i.val, i.property.2, by simpa only [hmate i.val] using i.property.1⟩
  left_inv i := Subtype.ext (hmate i.val)
  right_inv i := Subtype.ext (hmate i.val)

theorem retainedComponentMate_involutive {I : Type*} (U : I → Set V2) (K : Set V2)
    (mate : I → I) (hmate : Function.Involutive mate) :
    Function.Involutive (retainedComponentMate U K mate hmate) :=
  fun i ↦ Subtype.ext (hmate i.val)

/-- On every retained old pair the new unique partner is the literal
copy of the old partner. -/
theorem RetainedSquareMapFacts.partner_copy_eq
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (p : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hvalue : ∀ x : doubleLocusOn f D2, f (p x) = f x)
    (hfree : ∀ x : doubleLocusOn f D2, (p x : V2) ≠ x)
    (q : doubleLocusOn g D2 → doubleLocusOn g D2)
    (hunique : ∀ (x : doubleLocusOn g D2) (y : V2), y ∈ D2 →
      g x = g y → (x : V2) ≠ y → y = (q x : V2))
    (x : doubleLocusOn f D2) (hxK : (x : V2) ∈ K) (hpK : (p x : V2) ∈ K) :
    ∃ hx : j ⟨x, hxK⟩ ∈ doubleLocusOn g D2,
      (q ⟨j ⟨x, hxK⟩, hx⟩ : V2) = j ⟨p x, hpK⟩ := by
  have hval : g (j ⟨x, hxK⟩) = g (j ⟨p x, hpK⟩) := by
    rw [facts.keep, facts.keep]
    exact (hvalue x).symm
  have hne : j ⟨x, hxK⟩ ≠ j ⟨p x, hpK⟩ := by
    intro h
    exact hfree x (congrArg Subtype.val (facts.injective h)).symm
  have hx : j ⟨x, hxK⟩ ∈ doubleLocusOn g D2 :=
    ⟨facts.mapsTo _, _, facts.mapsTo _, hval, hne⟩
  exact ⟨hx, (hunique ⟨_, hx⟩ _ (facts.mapsTo _) hval hne).symm⟩

/-- The complete copied component is paired with its original retained
mate. This statement uses the new partner on its actual double locus. -/
theorem RetainedSquareMapFacts.partner_mem_component
    {X I : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (U : I → Set V2) (mate : I → I)
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (p : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hvalue : ∀ x : doubleLocusOn f D2, f (p x) = f x)
    (hfree : ∀ x : doubleLocusOn f D2, (p x : V2) ≠ x)
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (p x : V2) ∈ U (mate i))
    (q : doubleLocusOn g D2 → doubleLocusOn g D2)
    (hunique : ∀ (x : doubleLocusOn g D2) (y : V2), y ∈ D2 →
      g x = g y → (x : V2) ≠ y → y = (q x : V2))
    (i : I) (hpi : U (mate i) ⊆ K)
    (x : doubleLocusOn g D2) (hx : (x : V2) ∈ j '' (Subtype.val ⁻¹' U i)) :
    (q x : V2) ∈ j '' (Subtype.val ⁻¹' U (mate i)) := by
  obtain ⟨a, hai, ha⟩ := hx
  have haG : (a : V2) ∈ doubleLocusOn f D2 := hcover ▸ mem_iUnion.mpr ⟨i, hai⟩
  let aG : doubleLocusOn f D2 := ⟨a, haG⟩
  have hpa : (p aG : V2) ∈ U (mate i) := hmate i aG hai
  obtain ⟨hja, hq⟩ := facts.partner_copy_eq p hvalue hfree q hunique aG a.property (hpi hpa)
  have hax : (⟨j a, hja⟩ : doubleLocusOn g D2) = x := Subtype.ext ha
  rw [hax] at hq
  exact ⟨⟨p aG, hpi hpa⟩, hpa, hq.symm⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.RawCrossingRegularity
section
set_option maxHeartbeats 1200000
/-!
# Finite PL coordinates on actual crossing branch neighborhoods

A raw crossing branch and the original chartwise PL map construct a
finite polyhedral source neighborhood at every branch point. Its actual
ambient coordinates give a finite PL homeomorphism with finite PL inverse.
All neighborhoods use the relative topology of the complete source disk.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Every point on either embedded crossing branch has an actual finite
polyhedral neighborhood with mutually inverse finite PL coordinates.
The inverse coordinates land in the same complete source branch. -/
theorem RawCrossingChart.exists_finite_branch_coordinates
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {a b : V2}
    (C : RawCrossingChart e f R a b) (hf : PolyhedralPLInCharts e f D2)
    (side : Bool) (x : D2) (hx : (x : V2) ∈ if side then C.right else C.left) :
    ∃ (N : SimplicialComplex ℝ V2) (V : Set D2),
      N.faces.Finite ∧ N.space ⊆ (if side then C.right else C.left) ∧
      IsOpen V ∧ x ∈ V ∧ Subtype.val '' V ⊆ N.space ∧
      FinitePiecewiseAffineOn (C.chart ∘ f) N.space ∧
      ∃ H : N.space ≃ₜ (C.chart ∘ f) '' N.space,
        H.IsFinitePL ∧ H.symm.IsFinitePL ∧
        (∀ z : N.space, (H z : V3) = C.chart (f z)) ∧
        (∀ w : (C.chart ∘ f) '' N.space, C.chart (f (H.symm w)) = (w : V3)) := by
  let B := if side then C.right else C.left
  have hBo : IsOpen ((Subtype.val : D2 → V2) ⁻¹' B) := by
    cases side <;> first | exact C.left_open | exact C.right_open
  have hBe : IsEmbedding (fun z : B ↦ f z) := by
    cases side <;> first | exact C.left_embedding | exact C.right_embedding
  have hBT (z : V2) (hz : z ∈ B) : f z ∈ C.chart.source := by
    apply (C.whole_preimage.symm.subset ?_).2
    cases side
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨_, J, V0, hJ, hJD, hV0, hxV0, hV0J, _, _⟩ := hf.coordinates x
  have hxJ : (x : V2) ∈ J.space := hV0J ⟨x, hxV0, rfl⟩
  have hBJ : IsOpen ((Subtype.val : J.space → V2) ⁻¹' B) :=
    hBo.preimage (continuous_subtype_val.subtype_mk (fun z ↦ hJD z.property))
  obtain ⟨N, W, hN, hNJ, hW, hxW, hWN, hNB'⟩ :=
    J.exists_relative_polyhedral_neighborhood hJ ⟨x, hxJ⟩ hBJ hx
  have hNB : N.space ⊆ B := fun z hz ↦
    hNB' (show (⟨z, hNJ hz⟩ : J.space) ∈ (Subtype.val : J.space → V2) ⁻¹' N.space from hz)
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  let V : Set D2 := V0 ∩ (Subtype.val : D2 → V2) ⁻¹' O
  have hVo : IsOpen V := hV0.inter (hO.preimage continuous_subtype_val)
  have hxV : x ∈ V := ⟨hxV0, hOW.symm.subset hxW⟩
  have hVN : Subtype.val '' V ⊆ N.space := by
    rintro z ⟨y, ⟨hyV0, hyO⟩, rfl⟩
    have hyJ : (y : V2) ∈ J.space := hV0J ⟨y, hyV0, rfl⟩
    exact hWN ⟨⟨y, hyJ⟩, hOW.subset hyO, rfl⟩
  have hfN := hf.restrict_finite N hN (hNJ.trans hJD)
  have hcoords : FinitePiecewiseAffineOn (C.chart ∘ f) N.space :=
    hfN.finitePiecewiseAffineOn_compatible_chart_finite_source N hN C.chart C.compatible
      (fun z hz ↦ hBT z (hNB hz))
  have hinj : InjOn (C.chart ∘ f) N.space := by
    intro u hu v hv huv
    have hfu : f u = f v := C.chart.injOn (hBT u (hNB hu)) (hBT v (hNB hv)) huv
    exact congrArg Subtype.val (hBe.injective
      (show (fun z : B ↦ f z) ⟨u, hNB hu⟩ = (fun z : B ↦ f z) ⟨v, hNB hv⟩ from hfu))
  obtain ⟨H, hH, hHval⟩ := hcoords.exists_homeomorph_image hinj
  refine ⟨N, V, hN, hNB, hVo, hxV, hVN, hcoords, H, hH, hH.symm, hHval, ?_⟩
  intro w
  have h := hHval (H.symm w)
  rw [H.apply_symm_apply] at h
  exact h.symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedSourceGerms
section
set_option maxHeartbeats 1200000
/-!
# Open source restrictions of the actual retained copies

Removing the old surgery strips and their copied seams gives an actual
homeomorphism between relatively open subsets of the original and
normalized square disks. Every surviving double point lies in this
restriction, including points on the full square rim.
-/

set_option autoImplicit false

open Set Metric Topology Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- A literal retained copy on open neighborhoods in the two complete
source disks, with the old map and full boundary preserved. -/
structure RetainedSourceOpenHomeomorph {X : Type*} (f g : V2 → X)
    (K : Set V2) (j : K → V2) where
  source : Set V2
  target : Set V2
  source_subset : source ⊆ K
  target_subset : target ⊆ D2
  source_open : IsOpen ((Subtype.val : D2 → V2) ⁻¹' source)
  target_open : IsOpen ((Subtype.val : D2 → V2) ⁻¹' target)
  homeomorph : source ≃ₜ target
  value : ∀ x : source, (homeomorph x : V2) = j ⟨x, source_subset x.property⟩
  keep : ∀ x : source, g (homeomorph x) = f x
  boundary : ∀ x : source, (homeomorph x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2
  contains : ∀ x : K, (x : V2) ∈ doubleLocusOn f D2 → (x : V2) ∈ source

/-- Closed source covers construct the required open restriction. The
only removed new points are replacement pieces and copied old seams. -/
theorem RetainedSquareMapFacts.nonempty_open_source_restriction
    {X : Type*} {f g : V2 → X} {K B C : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (hK : IsCompact K) (hB : IsClosed B) (hC : IsClosed C)
    (holdcover : D2 ⊆ K ∪ B) (hnewcover : D2 ⊆ range j ∪ C)
    (hcontact : ∀ x : K, j x ∈ C → (x : V2) ∈ B)
    (havoid : ∀ x : K, (x : V2) ∈ doubleLocusOn f D2 → (x : V2) ∉ B) :
    Nonempty (RetainedSourceOpenHomeomorph f g K j) := by
  let U : Set V2 := D2 \ B
  have hUK : U ⊆ K := fun x hx ↦ (holdcover hx.1).resolve_right hx.2
  let J : U → V2 := fun x ↦ j ⟨x, hUK x.property⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hj : IsClosedEmbedding j := facts.continuous.isClosedEmbedding facts.injective
  have hJ : IsEmbedding J := hj.isEmbedding.comp (IsEmbedding.inclusion hUK)
  have hseam : IsClosed (j '' ((Subtype.val : K → V2) ⁻¹' B)) :=
    hj.isClosedMap _ (hB.preimage continuous_subtype_val)
  have hrange : range J = D2 \ (C ∪ j '' ((Subtype.val : K → V2) ⁻¹' B)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨facts.mapsTo _, ?_⟩
      rintro (hc | ⟨z, hz, heq⟩)
      · exact x.property.2 (hcontact _ hc)
      · have heq' : z = ⟨x, hUK x.property⟩ := facts.injective heq
        exact x.property.2 ((congrArg (fun t : K ↦ (t : V2) ∈ B) heq').mp hz)
    · rintro ⟨hy, hoff⟩
      rcases hnewcover hy with ⟨x, rfl⟩ | hc
      · have hxB : (x : V2) ∉ B := fun hx ↦ hoff (Or.inr ⟨x, hx, rfl⟩)
        exact ⟨⟨x, facts.old_subset x.property, hxB⟩, rfl⟩
      · exact False.elim (hoff (Or.inl hc))
  refine ⟨⟨U, range J, hUK, ?_, ?_, ?_, hJ.toHomeomorph, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact facts.mapsTo _
  · have heq : (Subtype.val : D2 → V2) ⁻¹' U =
        ((Subtype.val : D2 → V2) ⁻¹' B)ᶜ := by
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact (hB.preimage continuous_subtype_val).isOpen_compl
  · have heq : (Subtype.val : D2 → V2) ⁻¹' range J =
        ((Subtype.val : D2 → V2) ⁻¹' (C ∪ j '' ((Subtype.val : K → V2) ⁻¹' B)))ᶜ := by
      rw [hrange]
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact ((hC.union hseam).preimage continuous_subtype_val).isOpen_compl
  · intro x
    rfl
  · intro x
    exact facts.keep _
  · intro x
    exact facts.boundary _
  · intro x hx
    exact ⟨facts.old_subset x.property, havoid x hx⟩

/-- The open target contains the entire new double locus, so each of its
two actual branches is covered by the constructed source homeomorphism. -/
theorem RetainedSourceOpenHomeomorph.contains_new_double
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (H : RetainedSourceOpenHomeomorph f g K j)
    (facts : RetainedSquareMapFacts f g K j) :
    doubleLocusOn g D2 ⊆ H.target := by
  intro y hy
  obtain ⟨x, ⟨z, hxz, hne⟩, rfl⟩ := facts.double_locus.subset hy
  have hx : (x : V2) ∈ H.source := H.contains x
    ⟨facts.old_subset x.property, z, facts.old_subset z.property, hxz, hne⟩
  rw [← H.value ⟨x, hx⟩]
  exact (H.homeomorph ⟨x, hx⟩).property

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}

/-- The original strips and actual normalized source copies construct
open source homeomorphisms containing every surviving double point.
No relative-open neighborhood or source chart is supplied as input. -/
theorem OriginalNormalizedResolutionPairData.nonempty_retained_source_germs
    (P : OriginalNormalizedResolutionPairData e D)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    Nonempty (RetainedSourceOpenHomeomorph f P.gU (D.A ∪ D.C) P.retainedUpperCopy) ∧
    Nonempty (RetainedSourceOpenHomeomorph f P.gV ((D.A ∪ D.M) ∪ D.C)
      P.retainedAlternateCopy) := by
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  have hsource : IsCompact source := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace source := isCompact_iff_compactSpace.mp hsource
  let B : Set V2 := (c false '' source) ∪ (c true '' source)
  have hB : IsClosed B := ((hsource.image_of_continuousOn (hcPL false).continuousOn).union
    (hsource.image_of_continuousOn (hcPL true).continuousOn)).isClosed
  have hcenters := original_strip_centers_disjoint_exteriors c hci D.s0 D.s1
    (by simpa only [inter_comm] using D.strip0A) D.oppositeA.inter_eq
    (by simpa only [inter_comm] using D.strip0M)
    (by simpa only [inter_comm] using D.strip1M) D.oppositeC.inter_eq
    (by simpa only [inter_comm] using D.strip1C)
  have havoid (x : ((D.A ∪ D.M) ∪ D.C : Set V2))
      (hx : (x : V2) ∈ doubleLocusOn f D2) : (x : V2) ∉ B := by
    intro hxB
    rcases (original_double_locus_inter_strips c hcS hdisj hτ hfull h0 h1).subset
        ⟨hx, hxB⟩ with hfalse | htrue
    · exact disjoint_left.mp hcenters.1 hfalse x.property
    · exact disjoint_left.mp hcenters.2 htrue x.property
  have hsmall : D.A ∪ D.C ⊆ (D.A ∪ D.M) ∪ D.C :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have hreplace (alternatePair positive : Bool) (x : source) :
      (τ ∘ tubeArmOrientation D.s0 D.s1) (resolutionMap (1 / 4) alternatePair positive x)
        ∈ τ '' tube := by
    exact ⟨_, (tubeArmOrientation_mem_tube D.s0 D.s1 _).mpr
      (resolutionMap_mapsTo_tube (by norm_num) alternatePair positive x.property), rfl⟩
  have hrU : range P.retainedUpperCopy = range P.sourceU.jA ∪ range P.sourceU.jC :=
    joinSourceCopies_range D.disjointAC _ _
  have hrV : range P.retainedAlternateCopy =
      (range P.sourceV.jA ∪ range P.sourceV.jM) ∪ range P.sourceV.jC := by
    change range (joinSourceCopies _ _ _) = _
    rw [joinSourceCopies_range, joinSourceCopies_range]
  constructor
  · apply factsU.nonempty_open_source_restriction
      (hK := D.diskA.isCompact.union D.diskC.isCompact)
      (B := B ∪ D.M) (C := range P.sourceU.jS)
      (hB := hB.union D.diskM.isCompact.isClosed)
      (hC := (isCompact_range P.sourceU.embeddings.2.1.continuous).isClosed)
    · intro x hx
      rcases D.cover.symm.subset hx with ((ha | hm) | hc) | hs
      · exact Or.inl (Or.inl ha)
      · exact Or.inr (Or.inr hm)
      · exact Or.inl (Or.inr hc)
      · exact Or.inr (Or.inl hs)
    · rw [hrU]
      intro x hx
      rcases P.sourceU.cover.symm.subset hx with (ha | hs) | hc
      · exact Or.inl (Or.inl ha)
      · exact Or.inr hs
      · exact Or.inl (Or.inr hc)
    · rintro x ⟨y, hy⟩
      apply Or.inl
      apply hfull.subset
      refine ⟨factsU.old_subset x.property, ?_⟩
      change f x ∈ τ '' tube
      rw [← factsU.keep x, ← hy]
      have hk := P.sourceU.keepS y
      change P.gU (P.sourceU.jS y) = _ at hk
      rw [hk]
      exact hreplace false true y
    · intro x hx
      rintro (hxB | hxM)
      · exact havoid ⟨x, hsmall x.property⟩ hx hxB
      · exact disjoint_left.mp
          (disjoint_union_left.mpr ⟨D.disjointAM, D.disjointMC.symm⟩) x.property hxM
  · apply factsV.nonempty_open_source_restriction
      (hK := (D.diskA.isCompact.union D.diskM.isCompact).union D.diskC.isCompact)
      (B := B) (C := range P.sourceV.jL ∪ range P.sourceV.jR) (hB := hB)
      (hC := ((isCompact_range P.sourceV.embeddings.2.1.continuous).union
        (isCompact_range P.sourceV.embeddings.2.2.2.1.continuous)).isClosed)
    · exact D.cover.symm.subset
    · rw [hrV]
      intro x hx
      rcases P.sourceV.cover.symm.subset hx with (((ha | hl) | hm) | hr) | hc
      · exact Or.inl (Or.inl (Or.inl ha))
      · exact Or.inr (Or.inl hl)
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inr (Or.inr hr)
      · exact Or.inl (Or.inr hc)
    · rintro x (⟨y, hy⟩ | ⟨y, hy⟩)
      · apply hfull.subset
        refine ⟨factsV.old_subset x.property, ?_⟩
        change f x ∈ τ '' tube
        rw [← factsV.keep x, ← hy]
        have hk := P.sourceV.keepL y
        change P.gV (P.sourceV.jL y) = _ at hk
        rw [hk]
        exact hreplace true false y
      · apply hfull.subset
        refine ⟨factsV.old_subset x.property, ?_⟩
        change f x ∈ τ '' tube
        rw [← factsV.keep x, ← hy]
        have hk := P.sourceV.keepR y
        change P.gV (P.sourceV.jR y) = _ at hk
        rw [hk]
        exact hreplace true true y
    · exact havoid

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedTargetGerms
section
set_option maxHeartbeats 1200000
/-!
# Original target fibers at retained double points

At any surviving double point the original target fiber lies entirely
in the retained source. Compact discarded pieces can therefore be
excluded from its target neighborhood when transporting crossing charts.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- At a surviving double point every old preimage is retained. This
uses the actual relation equation and the old unique-partner property. -/
theorem RetainedSquareMapFacts.old_fiber_subset
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2) (hxy : g x = g y) (hne : x ≠ y) :
    D2 ∩ f ⁻¹' {g x} ⊆ K := by
  have hrel : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hne⟩
  rw [facts.double_relation] at hrel
  obtain ⟨⟨a, b⟩, ⟨hab, hneab⟩, hjab⟩ := hrel
  have hja : j a = x := congrArg Prod.fst hjab
  have hfa : f a = g x := (facts.keep a).symm.trans (congrArg g hja)
  let aG : doubleLocusOn f D2 := ⟨a, facts.old_subset a.property, b,
    facts.old_subset b.property, hab, hneab⟩
  intro z hz
  have hfz : f z = g x := hz.2
  by_cases hza : z = (a : V2)
  · exact hza ▸ a.property
  · have hzb : z = (b : V2) :=
      (hunique aG z hz.1 (hfa.trans hfz.symm) (Ne.symm hza)).trans
        (hunique aG b (facts.old_subset b.property) hab hneab).symm
    exact hzb ▸ b.property

/-- A target set whose old double preimages lie in a discarded source
set cannot meet any actual new double point. -/
theorem RetainedSquareMapFacts.double_target_avoids
    {X : Type*} {f g : V2 → X} {K B : Set V2} {T : Set X} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (hbad : doubleLocusOn f D2 ∩ f ⁻¹' T ⊆ B) (hKB : Disjoint K B)
    {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2) (hxy : g x = g y) (hne : x ≠ y) :
    g x ∉ T := by
  intro hxT
  have hrel : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hne⟩
  rw [facts.double_relation] at hrel
  obtain ⟨⟨a, b⟩, ⟨hab, hneab⟩, hjab⟩ := hrel
  have hja : j a = x := congrArg Prod.fst hjab
  have haG : (a : V2) ∈ doubleLocusOn f D2 :=
    ⟨facts.old_subset a.property, b, facts.old_subset b.property, hab, hneab⟩
  have haT : f a ∈ T := by
    rw [← facts.keep a, hja]
    exact hxT
  exact disjoint_left.mp hKB a.property (hbad ⟨haG, haT⟩)

/-- Away from the discarded image and replacement target, the complete
old and new images agree, using the literal retained copy map. -/
theorem RetainedSquareMapFacts.image_inter_eq
    {X : Type*} {f g : V2 → X} {K B : Set V2} {T W : Set X} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (hcover : D2 ⊆ K ∪ B) (himage : g '' D2 ⊆ f '' D2 ∪ T)
    (hW : Disjoint W (f '' B ∪ T)) :
    g '' D2 ∩ W = f '' D2 ∩ W := by
  ext z
  constructor
  · rintro ⟨hz, hzW⟩
    rcases himage hz with hz | hz
    · exact ⟨hz, hzW⟩
    · exact False.elim (disjoint_left.mp hW hzW (Or.inr hz))
  · rintro ⟨⟨x, hx, rfl⟩, hxW⟩
    rcases hcover hx with hxK | hxB
    · exact ⟨⟨j ⟨x, hxK⟩, facts.mapsTo _, facts.keep _⟩, hxW⟩
    · exact False.elim (disjoint_left.mp hW hxW (Or.inl ⟨x, hxB, rfl⟩))

/-- At a retained double point compact discarded and replacement images
give an open target neighborhood with exact equality of disk images. -/
theorem RetainedSquareMapFacts.exists_image_germ
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : V2 → X} {K B : Set V2} {T : Set X} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hBS : B ⊆ D2) (hKB : Disjoint K B)
    (hcover : D2 ⊆ K ∪ B) (himage : g '' D2 ⊆ f '' D2 ∪ T)
    (hB : IsCompact (f '' B)) (hT : IsCompact T)
    {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2) (hxy : g x = g y) (hne : x ≠ y)
    (hxT : g x ∉ T) :
    ∃ W : Set X, IsOpen W ∧ g x ∈ W ∧ g '' D2 ∩ W = f '' D2 ∩ W := by
  have hxB : g x ∉ f '' B := by
    rintro ⟨z, hz, hzval⟩
    exact disjoint_left.mp hKB
      (facts.old_fiber_subset partner hunique hx hy hxy hne ⟨hBS hz, hzval⟩) hz
  refine ⟨(f '' B ∪ T)ᶜ, (hB.union hT).isClosed.isOpen_compl, ?_, ?_⟩
  · exact fun h ↦ h.elim hxB hxT
  · exact facts.image_inter_eq hcover himage disjoint_compl_left

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.OriginalTargetGerms
section
set_option maxHeartbeats 1200000
/-!
# Unchanged target germs at surviving crossings

Every surviving crossing avoids the whole original tube. For the upper
resolution it also avoids the discarded middle disk image. These compact
sets give actual open neighborhoods where the entire disk images agree.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}

/-- Neither actual candidate has any double value in the entire original
tube, including its end faces and outer collar. -/
theorem OriginalNormalizedResolutionPairData.double_targets_avoid_tube
    (P : OriginalNormalizedResolutionPairData e D)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    (∀ x ∈ D2, ∀ y ∈ D2, P.gU x = P.gU y → x ≠ y → P.gU x ∉ τ '' tube) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, P.gV x = P.gV y → x ≠ y → P.gV x ∉ τ '' tube) := by
  have hcenters := original_strip_centers_disjoint_exteriors c hci D.s0 D.s1
    (by simpa only [inter_comm] using D.strip0A) D.oppositeA.inter_eq
    (by simpa only [inter_comm] using D.strip0M)
    (by simpa only [inter_comm] using D.strip1M) D.oppositeC.inter_eq
    (by simpa only [inter_comm] using D.strip1C)
  have hbad : doubleLocusOn f D2 ∩ f ⁻¹' (τ '' tube) ⊆
      (c false '' arm 0) ∪ (c true '' arm 0) := by
    intro x hx
    exact (original_double_locus_inter_strips c hcS hdisj hτ hfull h0 h1).subset
      ⟨hx.1, hfull.subset ⟨hx.1.1, hx.2⟩⟩
  have hKV : Disjoint ((D.A ∪ D.M) ∪ D.C)
      ((c false '' arm 0) ∪ (c true '' arm 0)) :=
    (disjoint_union_left.mpr hcenters).symm
  have hKU : Disjoint (D.A ∪ D.C) ((c false '' arm 0) ∪ (c true '' arm 0)) :=
    hKV.mono_left (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  exact ⟨fun _ hx _ hy hxy hne ↦ factsU.double_target_avoids hbad hKU hx hy hxy hne,
    fun _ hx _ hy hxy hne ↦ factsV.double_target_avoids hbad hKV hx hy hxy hne⟩

/-- The actual candidate images have exactly the original target germ
at every surviving double point. The neighborhoods are complements of
the whole compact tube and, when discarded, the middle disk image. -/
theorem OriginalNormalizedResolutionPairData.exists_double_target_germs
    [T2Space X] (P : OriginalNormalizedResolutionPairData e D)
    (hf : ContinuousOn f D2) (hτc : ContinuousOn τ tube)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2)) :
    (∀ x ∈ D2, ∀ y ∈ D2, P.gU x = P.gU y → x ≠ y →
      ∃ W : Set X, IsOpen W ∧ P.gU x ∈ W ∧ P.gU '' D2 ∩ W = f '' D2 ∩ W) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, P.gV x = P.gV y → x ≠ y →
      ∃ W : Set X, IsOpen W ∧ P.gV x ∈ W ∧ P.gV '' D2 ∩ W = f '' D2 ∩ W) := by
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  obtain ⟨havoidU, havoidV⟩ := P.double_targets_avoid_tube hci hcS hdisj hτ hfull h0 h1 hfZ
  have hMS : D.M ⊆ D2 := fun _ hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hKM : Disjoint (D.A ∪ D.C) D.M :=
    disjoint_union_left.mpr ⟨D.disjointAM, D.disjointMC.symm⟩
  have htube : IsCompact (τ '' tube) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn hτc
  have hM : IsCompact (f '' D.M) := D.diskM.isCompact.image_of_continuousOn (hf.mono hMS)
  have hstrips : f '' ((c false '' source) ∪ (c true '' source)) ⊆ τ '' tube := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hfull.symm.subset hz).2
  have hcoverU : D2 ⊆ (D.A ∪ D.C) ∪ (D.M ∪ ((c false '' source) ∪ (c true '' source))) := by
    intro z hz
    rcases D.cover.symm.subset hz with ((ha | hm) | hc) | hs
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hm)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (Or.inr hs)
  constructor
  · intro x hx y hy hxy hne
    have hxM : P.gU x ∉ f '' D.M := by
      rintro ⟨z, hz, hzval⟩
      exact disjoint_left.mp hKM
        (factsU.old_fiber_subset partner hunique hx hy hxy hne ⟨hMS hz, hzval⟩) hz
    refine ⟨(f '' D.M ∪ τ '' tube)ᶜ, (hM.union htube).isClosed.isOpen_compl,
      fun h ↦ h.elim hxM (havoidU x hx y hy hxy hne), ?_⟩
    apply factsU.image_inter_eq hcoverU P.images_subset_original.1
    apply disjoint_left.mpr
    intro z hz hn
    apply hz
    rcases hn with ⟨a, ha | ha, rfl⟩ | ht
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (hstrips ⟨a, ha, rfl⟩)
    · exact Or.inr ht
  · intro x hx y hy hxy hne
    refine ⟨(τ '' tube)ᶜ, htube.isClosed.isOpen_compl, havoidV x hx y hy hxy hne, ?_⟩
    apply factsV.image_inter_eq D.cover.symm.subset P.images_subset_original.2
    apply disjoint_left.mpr
    intro z hz hn
    exact hz (hn.elim (fun h ↦ hstrips h) id)

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.RetainedCrossings
section
set_option maxHeartbeats 1200000
/-!
# Actual crossing charts after strip resolution

The constructed source homeomorphisms carry embedded branches to the
actual normalized candidates. Compact source complements allow a common
restriction of the original ambient chart, preserving both full branch
image equations and the whole region frontier model.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- An actual source homeomorphism transports relatively open embedded
branches, preserving their full target images. -/
theorem RetainedSourceOpenHomeomorph.transport_branch
    {X : Type*} [TopologicalSpace X] {f g : V2 → X} {K : Set V2} {j : K → V2}
    (H : RetainedSourceOpenHomeomorph f g K j)
    (facts : RetainedSquareMapFacts f g K j)
    (A : Set V2) (hA : IsOpen ((Subtype.val : D2 → V2) ⁻¹' A))
    (he : IsEmbedding (fun x : A ↦ f x)) :
    let B := (fun x : H.source ↦ (H.homeomorph x : V2)) '' (Subtype.val ⁻¹' A)
    B ⊆ D2 ∧ IsOpen ((Subtype.val : D2 → V2) ⁻¹' B) ∧
      IsEmbedding (fun x : B ↦ g x) ∧ g '' B = f '' (H.source ∩ A) := by
  let h : H.source → V2 := fun x ↦ H.homeomorph x
  let U : Set H.source := Subtype.val ⁻¹' A
  have hHD : H.source ⊆ D2 := H.source_subset.trans facts.old_subset
  have hU : IsOpen U := hA.preimage
    (continuous_subtype_val.subtype_mk (fun x ↦ hHD x.property))
  have hh : IsEmbedding h := IsEmbedding.subtypeVal.comp H.homeomorph.isEmbedding
  let E := hh.homeomorphImage U
  have hE (x : U) : (E x : V2) = h x.val := rfl
  have hinc : IsEmbedding (fun x : U ↦ (⟨x.val, x.property⟩ : A)) :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
  have he' : IsEmbedding (fun x : U ↦ f x.val) := he.comp hinc
  have hnew : IsEmbedding (fun x : h '' U ↦ g x) := by
    have hem := he'.comp E.symm.isEmbedding
    have heq : (fun x : h '' U ↦ f (E.symm x).val) = (fun x : h '' U ↦ g x) := by
      funext x
      have hk := H.keep (E.symm x).val
      change g (h (E.symm x).val) = _ at hk
      rw [← hE, E.apply_symm_apply] at hk
      exact hk.symm
    exact heq ▸ hem
  refine ⟨?_, ?_, hnew, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact H.target_subset (H.homeomorph x).property
  · let q : H.source → D2 := fun x ↦
      ⟨H.homeomorph x, H.target_subset (H.homeomorph x).property⟩
    have hq : IsOpenMap q :=
      (IsOpenEmbedding.inclusion H.target_subset H.target_open).isOpenMap.comp
        H.homeomorph.isOpenMap
    have heq : (Subtype.val : D2 → V2) ⁻¹' (h '' U) = q '' U := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    change IsOpen ((Subtype.val : D2 → V2) ⁻¹' (h '' U))
    rw [heq]
    exact hq _ hU
  · ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨x.property, hx⟩, (H.keep x).symm⟩
    · rintro ⟨x, ⟨hxS, hxA⟩, rfl⟩
      exact ⟨H.homeomorph ⟨x, hxS⟩, ⟨⟨x, hxS⟩, hxA, rfl⟩, H.keep ⟨x, hxS⟩⟩

/-- A relatively open source neighborhood has a compact complement in
the complete square disk, including along its rim. -/
theorem isCompact_square_sdiff_of_relative_open {U : Set V2}
    (hU : IsOpen ((Subtype.val : D2 → V2) ⁻¹' U)) : IsCompact (D2 \ U) := by
  have : CompactSpace D2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have heq : (Subtype.val : D2 → V2) '' ((Subtype.val : D2 → V2) ⁻¹' U)ᶜ = D2 \ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  rw [← heq]
  exact hU.isClosed_compl.isCompact.image continuous_subtype_val

/-- Transport both branches through the actual source homeomorphism.
The old ambient coordinates are retained and their domain is shrunk
inside the prescribed target germ, excluding compact source complements. -/
theorem RetainedSourceOpenHomeomorph.transport_crossing
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f g : V2 → X} {K : Set V2}
    {region : Set X} {j : K → V2}
    (H : RetainedSourceOpenHomeomorph f g K j)
    (facts : RetainedSquareMapFacts f g K j)
    (hf : ContinuousOn f D2) (hg : ContinuousOn g D2)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (a b : K) (hab : f a = f b) (hne : (a : V2) ≠ b)
    (C : RawCrossingChart e f region a b)
    (W0 : Set X) (hW0 : IsOpen W0) (haW0 : f a ∈ W0) :
    ∃ C' : RawCrossingChart e g region (j a) (j b),
      (C'.chart : X → V3) = C.chart ∧ C'.chart.source ⊆ C.chart.source ∧
        C'.chart.source ⊆ W0 := by
  have hja : j a ∈ D2 := facts.mapsTo a
  have hjb : j b ∈ D2 := facts.mapsTo b
  have hjab : g (j a) = g (j b) := (facts.keep a).trans (hab.trans (facts.keep b).symm)
  have hjne : j a ≠ j b := fun h ↦ hne (congrArg Subtype.val (facts.injective h))
  have haD : (a : V2) ∈ doubleLocusOn f D2 :=
    ⟨facts.old_subset a.property, b, facts.old_subset b.property, hab, hne⟩
  have hbD : (b : V2) ∈ doubleLocusOn f D2 :=
    ⟨facts.old_subset b.property, a, facts.old_subset a.property, hab.symm, hne.symm⟩
  have haS := H.contains a haD
  have hbS := H.contains b hbD
  have hfa : f a ∉ f '' (D2 \ H.source) := by
    rintro ⟨z, ⟨hz, hn⟩, hzval⟩
    have hzK := facts.old_fiber_subset partner hunique hja hjb hjab hjne
      (show z ∈ D2 ∩ f ⁻¹' {g (j a)} from ⟨hz, hzval.trans (facts.keep a).symm⟩)
    have hzD : z ∈ doubleLocusOn f D2 := by
      by_cases hza : z = (a : V2)
      · exact hza ▸ haD
      · exact ⟨hz, a, facts.old_subset a.property, hzval, hza⟩
    exact hn (H.contains ⟨z, hzK⟩ hzD)
  have hga : f a ∉ g '' (D2 \ H.target) := by
    rintro ⟨z, ⟨hz, hn⟩, hzval⟩
    have hzD : z ∈ doubleLocusOn g D2 := by
      by_cases hza : z = j a
      · exact hza ▸ ⟨hja, j b, hjb, hjab, hjne⟩
      · exact ⟨hz, j a, hja, hzval.trans (facts.keep a).symm, hza⟩
    exact hn (H.contains_new_double facts hzD)
  have hclosedF : IsClosed (f '' (D2 \ H.source)) :=
    ((isCompact_square_sdiff_of_relative_open H.source_open).image_of_continuousOn
      (hf.mono sdiff_subset)).isClosed
  have hclosedG : IsClosed (g '' (D2 \ H.target)) :=
    ((isCompact_square_sdiff_of_relative_open H.target_open).image_of_continuousOn
      (hg.mono sdiff_subset)).isClosed
  let W := W0 ∩ (f '' (D2 \ H.source) ∪ g '' (D2 \ H.target))ᶜ
  have hW : IsOpen W := hW0.inter (hclosedF.union hclosedG).isOpen_compl
  have haW : f a ∈ W := ⟨haW0, fun h ↦ h.elim hfa hga⟩
  have hcutF (z : V2) (hz : z ∈ D2) (hzW : f z ∈ W) : z ∈ H.source := by
    by_contra hn
    exact hzW.2 (Or.inl ⟨z, ⟨hz, hn⟩, rfl⟩)
  have hcutG (z : V2) (hz : z ∈ D2) (hzW : g z ∈ W) : z ∈ H.target := by
    by_contra hn
    exact hzW.2 (Or.inr ⟨z, ⟨hz, hn⟩, rfl⟩)
  let A := C.left ∩ f ⁻¹' W
  let B := C.right ∩ f ⁻¹' W
  let L := (fun z : H.source ↦ (H.homeomorph z : V2)) '' (Subtype.val ⁻¹' A)
  let U := (fun z : H.source ↦ (H.homeomorph z : V2)) '' (Subtype.val ⁻¹' B)
  have hfD : Continuous (fun z : D2 ↦ f z) := continuousOn_iff_continuous_domRestrict.mp hf
  have hA : IsOpen ((Subtype.val : D2 → V2) ⁻¹' A) :=
    C.left_open.inter (hW.preimage hfD)
  have hB : IsOpen ((Subtype.val : D2 → V2) ⁻¹' B) :=
    C.right_open.inter (hW.preimage hfD)
  obtain ⟨hLD, hLo, hLe, hLim⟩ := H.transport_branch facts A hA
    (C.left_embedding.comp (IsEmbedding.inclusion inter_subset_left))
  obtain ⟨hUD, hUo, hUe, hUim⟩ := H.transport_branch facts B hB
    (C.right_embedding.comp (IsEmbedding.inclusion inter_subset_left))
  have hmem (z : K) (hzS : (z : V2) ∈ H.source) (hzW : f z ∈ W)
      {B0 : Set V2} (hzB : (z : V2) ∈ B0) :
      j z ∈ (fun z : H.source ↦ (H.homeomorph z : V2)) ''
        (Subtype.val ⁻¹' (B0 ∩ f ⁻¹' W)) :=
    ⟨⟨z, hzS⟩, ⟨hzB, hzW⟩, H.value ⟨z, hzS⟩⟩
  have himage (B0 : Set V2) (hB0 : B0 ⊆ D2) (z : X) (hz : z ∈ W) :
      z ∈ f '' (H.source ∩ (B0 ∩ f ⁻¹' W)) ↔ z ∈ f '' B0 := by
    constructor
    · rintro ⟨u, ⟨_, hu, _⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨hcutF u (hB0 hu) hz, hu, hz⟩, rfl⟩
  let T := C.chart.restrOpen W hW
  refine ⟨⟨T, L, U, hLD, hUD, hLo, hUo, ?_, ?_, ?_, hLe, hUe,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ h ↦ h.1, fun _ h ↦ h.2.1⟩
  · apply disjoint_left.mpr
    rintro z ⟨u, hu, huval⟩ ⟨v, hv, hvval⟩
    have huv : u = v := H.homeomorph.injective (Subtype.ext (huval.trans hvval.symm))
    exact disjoint_left.mp C.disjoint hu.1 (huv.symm ▸ hv.1)
  · rcases C.labels with ⟨haL, hbU⟩ | ⟨haU, hbL⟩
    · exact Or.inl ⟨hmem a haS haW haL, hmem b hbS (hab ▸ haW) hbU⟩
    · exact Or.inr ⟨hmem a haS haW haU, hmem b hbS (hab ▸ haW) hbL⟩
  · exact (facts.keep a).symm ▸ ⟨C.point, haW⟩
  · ext z
    constructor
    · rintro ⟨hzD, hzT, hzW⟩
      let u : H.source := H.homeomorph.symm ⟨z, hcutG z hzD hzW⟩
      have huval : (H.homeomorph u : V2) = z := congrArg Subtype.val
        (H.homeomorph.apply_symm_apply ⟨z, hcutG z hzD hzW⟩)
      have huf : f u = g z := (H.keep u).symm.trans (congrArg g huval)
      have huT : f u ∈ C.chart.source := huf.symm ▸ hzT
      have huW : f u ∈ W := huf.symm ▸ hzW
      rcases C.whole_preimage.subset
          ⟨facts.old_subset (H.source_subset u.property), huT⟩ with huL | huU
      · exact Or.inl ⟨u, ⟨huL, huW⟩, huval⟩
      · exact Or.inr ⟨u, ⟨huU, huW⟩, huval⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · have huT := (C.whole_preimage.symm.subset (Or.inl hu.1)).2
        have hgt : g (H.homeomorph u) ∈ T.source :=
          (H.keep u).symm ▸ (show f u ∈ T.source from ⟨huT, hu.2⟩)
        exact ⟨H.target_subset (H.homeomorph u).property, hgt⟩
      · have huT := (C.whole_preimage.symm.subset (Or.inr hu.1)).2
        have hgt : g (H.homeomorph u) ∈ T.source :=
          (H.keep u).symm ▸ (show f u ∈ T.source from ⟨huT, hu.2⟩)
        exact ⟨H.target_subset (H.homeomorph u).property, hgt⟩
  · intro k
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (C.compatible k)).mono
      ((e k).symm.trans T).open_source (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  · intro z hz
    rw [hLim, himage C.left C.left_subset z hz.2]
    exact C.left_image z hz.1
  · intro z hz
    rw [hUim, himage C.right C.right_subset z hz.2]
    exact C.right_image z hz.1
  · rcases C.region with hi | ⟨hr, hf'⟩
    · exact Or.inl (fun _ hz ↦ hi hz.1)
    · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hf' z hz.1⟩

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The actual upper and alternate candidates inherit all raw crossing
charts. Both source and target neighborhoods are constructed from the
same original strips, tube, and retained-copy records. -/
theorem OriginalNormalizedResolutionPairData.exists_raw_crossing_charts
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3}
    {f : V2 → X} {Z region : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}
    (P : OriginalNormalizedResolutionPairData e D)
    (hf : ContinuousOn f D2) (hτc : ContinuousOn τ tube)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hold : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → f x = f y →
      Nonempty (RawCrossingChart e f region x y)) :
    (∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → P.gU x = P.gU y →
      ∃ C : RawCrossingChart e P.gU region x y,
        P.gU '' D2 ∩ C.chart.source = f '' D2 ∩ C.chart.source) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → P.gV x = P.gV y →
      ∃ C : RawCrossingChart e P.gV region x y,
        P.gV '' D2 ∩ C.chart.source = f '' D2 ∩ C.chart.source) := by
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  obtain ⟨⟨HU⟩, ⟨HV⟩⟩ := P.nonempty_retained_source_germs
    hcPL hci hcS hdisj hτ hfull h0 h1 hfZ
  obtain ⟨hWU, hWV⟩ := P.exists_double_target_germs hf hτc hci hcS hdisj hτ hfull
    h0 h1 hfZ partner hunique
  have transport (g : V2 → X) (K : Set V2) (j : K → V2)
      (facts : RetainedSquareMapFacts f g K j)
      (H : RetainedSourceOpenHomeomorph f g K j) (hg : ContinuousOn g D2)
      (hW : ∀ x ∈ D2, ∀ y ∈ D2, g x = g y → x ≠ y →
        ∃ W : Set X, IsOpen W ∧ g x ∈ W ∧ g '' D2 ∩ W = f '' D2 ∩ W) :
      ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → g x = g y →
        ∃ C : RawCrossingChart e g region x y,
          g '' D2 ∩ C.chart.source = f '' D2 ∩ C.chart.source := by
    intro x hx y hy hne hxy
    have hrel : (x, y) ∈
        {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
      ⟨hx, hy, hxy, hne⟩
    rw [facts.double_relation] at hrel
    obtain ⟨⟨a, b⟩, ⟨hab, hneab⟩, hjab⟩ := hrel
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjab
    obtain ⟨C⟩ := hold a (facts.old_subset a.property) b
      (facts.old_subset b.property) hneab hab
    obtain ⟨W, hWo, haW, hWimage⟩ := hW _ hx _ hy hxy hne
    obtain ⟨C', _, _, hCW⟩ := H.transport_crossing facts hf hg partner hunique
      a b hab hneab C W hWo ((facts.keep a) ▸ haW)
    refine ⟨C', ?_⟩
    calc
      g '' D2 ∩ C'.chart.source = (g '' D2 ∩ W) ∩ C'.chart.source := by
        rw [inter_assoc, inter_eq_right.mpr hCW]
      _ = (f '' D2 ∩ W) ∩ C'.chart.source := by rw [hWimage]
      _ = f '' D2 ∩ C'.chart.source := by rw [inter_assoc, inter_eq_right.mpr hCW]
  exact ⟨transport P.gU _ P.retainedUpperCopy factsU HU P.plU.continuousOn hWU,
    transport P.gV _ P.retainedAlternateCopy factsV HV P.plV.continuousOn hWV⟩

/-- Every double point of a retained map inherits its actual raw crossing
chart through the open source copy. This also applies to circle surgery. -/
theorem RetainedSourceOpenHomeomorph.exists_raw_crossings
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f g : V2 → X} {K : Set V2}
    {region : Set X} {j : K → V2}
    (H : RetainedSourceOpenHomeomorph f g K j)
    (facts : RetainedSquareMapFacts f g K j)
    (hf : ContinuousOn f D2) (hg : ContinuousOn g D2)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hold : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → f x = f y →
      Nonempty (RawCrossingChart e f region x y)) :
    ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → g x = g y →
      Nonempty (RawCrossingChart e g region x y) := by
  intro x hx y hy hne hxy
  have hrel : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hne⟩
  rw [facts.double_relation] at hrel
  obtain ⟨⟨a, b⟩, ⟨hab, hneab⟩, hjab⟩ := hrel
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjab
  obtain ⟨C⟩ := hold a (facts.old_subset a.property) b
    (facts.old_subset b.property) hneab hab
  obtain ⟨C', _⟩ := H.transport_crossing facts hf hg partner hunique
    a b hab hneab C univ isOpen_univ (mem_univ _)
  exact ⟨C'⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.OriginalOrdinaryResolution
section
set_option maxHeartbeats 1200000
/-!
# Ordinary double curves after each actual arc resolution

The two constructed maps inherit complete finite paired component models,
finite PL partner involutions and full raw crossing charts. No new ordinary
model is supplied: it is constructed on the exact surviving index family.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Assemble the actual surviving family, its restricted component
involution and the constructed finite PL point partner. -/
theorem RetainedSquareMapFacts.nonempty_ordinary_model
    {X ι : Type*} [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X V3}
    {f g : V2 → X} {R : Set X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j) (old : OrdinaryDoubleCurveModel e f R)
    (hK : IsCompact K)
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J K ∧ ∀ x : K, J x = j x)
    (hwhole : ∀ i, old.pieces i ⊆ K ∨ Disjoint (old.pieces i) K)
    (hcross : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → g x = g y →
      Nonempty (RawCrossingChart e g R x y)) :
    Nonempty (OrdinaryDoubleCurveModel e g R) := by
  let : Finite old.Index := old.finiteIndex
  let I := {i // old.pieces i ⊆ K ∧ old.pieces (old.mate i) ⊆ K}
  let V (i : I) := j '' ((Subtype.val : K → V2) ⁻¹' old.pieces i.val)
  let mate := retainedComponentMate old.pieces K old.mate old.mate_involutive
  obtain ⟨hcover, hmodel, hcompact, hdisj⟩ := facts.component_model_partition hPL
    old.pieces old.mate old.partner old.cover old.compact old.connected old.disjoint old.models
    (fun x ↦ (old.partner_value x).symm) (fun x ↦ Ne.symm (old.partner_free x))
    old.unique_partner old.partner_component hwhole
  have hL := retained_double_locus_finitePL_id facts.old_subset old.pieces old.mate
    old.partner old.cover old.models (fun x ↦ (old.partner_value x).symm)
    (fun x ↦ Ne.symm (old.partner_free x)) old.unique_partner old.partner_component hwhole
  obtain ⟨q, hqPL, _, hq2, hqval, hqfree, hqrim, hqunique⟩ := facts.exists_finitePL_partner
    hK hPL hL old.partner old.partnerPL old.partner_involutive old.partner_value
    old.partner_free old.partner_rim old.unique_partner
  refine ⟨{
    Index := I
    finiteIndex := inferInstance
    pieces := V
    mate := mate
    mate_involutive := retainedComponentMate_involutive _ _ _ _
    cover := hcover
    compact := fun i ↦ (hcompact i).1
    connected := fun i ↦ (hcompact i).2
    disjoint := hdisj
    models := hmodel
    partner := q
    partnerPL := hqPL
    partner_involutive := hq2
    partner_value := hqval
    partner_free := hqfree
    partner_rim := hqrim
    unique_partner := hqunique
    partner_component := ?_
    crossings := hcross }⟩
  intro i x hx
  exact facts.partner_mem_component old.pieces old.mate old.cover old.partner
    old.partner_value old.partner_free old.partner_component q hqunique i.val i.property.2 x hx

/-- Both actual normalized candidates preserve complete ordinary
double-curve geometry from the original selected strip and tube data. -/
theorem OriginalNormalizedResolutionPairData.nonempty_ordinary_models
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3}
    {f : V2 → X} {Z R : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}
    (P : OriginalNormalizedResolutionPairData e D)
    (old : OrdinaryDoubleCurveModel e f R)
    (hf : ContinuousOn f D2) (hτc : ContinuousOn τ tube)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (a b : old.Index) (ha : old.pieces a = c false '' arm 0)
    (hb : old.pieces b = c true '' arm 0) :
    Nonempty (OrdinaryDoubleCurveModel e P.gU R) ∧
      Nonempty (OrdinaryDoubleCurveModel e P.gV R) := by
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  obtain ⟨hPLU, hPLV⟩ := P.retained_finitePL_extensions
  obtain ⟨hwholeU, hwholeV, _⟩ := D.whole_double_components hci hcS hcQ hdisj hτ hfull h0 h1
    old.pieces a b old.cover old.connected old.disjoint ha hb
  obtain ⟨hcrossU, hcrossV⟩ := P.exists_raw_crossing_charts hf hτc hcPL hci hcS hdisj hτ hfull
    h0 h1 hfZ old.partner old.unique_partner old.crossings
  exact ⟨factsU.nonempty_ordinary_model old (D.diskA.isCompact.union D.diskC.isCompact)
      hPLU hwholeU (fun x hx y hy hne hxy ↦ ⟨(hcrossU x hx y hy hne hxy).choose⟩),
    factsV.nonempty_ordinary_model old
      ((D.diskA.isCompact.union D.diskM.isCompact).union D.diskC.isCompact)
      hPLV hwholeV (fun x hx y hy hne hxy ↦ ⟨(hcrossV x hx y hy hne hxy).choose⟩)⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.MarkedRimFromTrace
section
set_option maxHeartbeats 1200000
/-!
# A marked rim map from the actual resolved boundary trace

The literal new disk boundary defines its continuous marked rim map.
Casting the constructed whisker to its actual starting value preserves
the complete based loop class, so the next surgery uses the same format.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Reconstruct the entire marked rim and its actual basepath from a
resolved square trace, preserving the exact whiskered loop class. -/
theorem exists_marked_rim_of_trace
    {X : Type*} [TopologicalSpace X] {Z : Set X} {base v : Z}
    (g : V2 → X) (hg : ContinuousOn g D2) (hmark : ∀ x ∈ Q2, g x ∈ Z)
    (rho : Path v v) (p : Path base v)
    (htrace : ∀ t, (rho t : X) = g (squareRimLoop t)) :
    ∃ (rim : C(Q2, Z)) (basepath : Path base (rim squareRimBase)),
      (∀ x : Q2, g x = (rim x : X)) ∧
      basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) =
        p.whiskeredLoopClass rho := by
  let rim : C(Q2, Z) := ⟨fun x ↦ ⟨g x, hmark x x.property⟩,
    (hg.comp_continuous continuous_subtype_val
      (fun x ↦ sphere_subset_closedBall x.property)).subtype_mk _⟩
  have hv : rim squareRimBase = v := by
    apply Subtype.ext
    change g squareRimBase = (v : X)
    simpa using (htrace 0).symm
  have hrho : squareRimLoop.map rim.continuous = rho.cast hv hv := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (htrace t).symm
  refine ⟨rim, p.cast rfl hv, fun _ ↦ rfl, ?_⟩
  rw [hrho]
  rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Resolution.OrdinaryArcStep
section
set_option maxHeartbeats 1200000
/-!
# A selected arc surgery preserving the complete iteration geometry

The actual source and target resolution, marked boundary class, strict
intrinsic decrease, finite paired component geometry and full crossing
charts are constructed together from the original selected tube.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- The original tube constructs a selected proper marked disk map
with strictly fewer boundary double components and a complete ordinary
model for the next step. The old rim need not be embedded. -/
theorem exists_ordinary_arc_resolution
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3)
    {f : V2 → X} {Z R : Set X} {base : Z}
    {H : Subgroup (FundamentalGroup Z base)} [H.Normal]
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (rim : C(Q2, Z)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ H)
    (c : Bool → P2 → V2)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube) (hτi : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hfR : MapsTo f D2 R) (hτR : MapsTo τ tube R)
    (hffrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hτfrontier : ∀ z ∈ tube, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (a b : old.Index) (ha : old.pieces a = c false '' arm 0)
    (hb : old.pieces b = c true '' arm 0) :
    ∃ (g : V2 → X) (rim' : C(Q2, Z)) (basepath' : Path base (rim' squareRimBase)),
      PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧
      (∀ x : Q2, g x = (rim' x : X)) ∧
      (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      basepath'.whiskeredLoopClass (squareRimLoop.map rim'.continuous) ∉ H ∧
      doubleBoundaryComponentCount g D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  let : Finite old.Index := old.finiteIndex
  obtain ⟨D, P, g, rho, hg, hproper, hrho, hout, hcount, hinterior, hgR, hgfrontier,
    _, hchoice⟩ := exists_original_selected_resolution_with_decrease e hcompat hf rim
      hboundary basepath houtside c hcPL hci hcS hcQ hdisj hτ hτi hfull h0 h1 hfZ hτZ
      hfR hτR hffrontier hτfrontier old.pieces old.mate old.partner old.cover
      old.compact old.connected old.disjoint (fun x ↦ (old.partner_value x).symm)
      (fun x ↦ Ne.symm (old.partner_free x)) old.unique_partner old.partner_component a b ha hb
  obtain ⟨rim', basepath', hboundary', hclass⟩ := exists_marked_rim_of_trace g hg.continuousOn
    (fun x hx ↦ (hproper x (sphere_subset_closedBall hx)).mpr hx) rho P.whisker hrho
  obtain ⟨hU, hV⟩ := P.nonempty_ordinary_models old hf.continuousOn hτ.continuousOn
    hcPL hci hcS hcQ hdisj hτi hfull h0 h1 hfZ a b ha hb
  refine ⟨g, rim', basepath', hg, hgR, hboundary', hproper, hgfrontier,
    hclass ▸ hout, hcount, hinterior, ?_⟩
  rcases hchoice with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hU
  · exact hV

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalTubeResolutionStep
section
set_option maxHeartbeats 1200000
/-!
# Actual resolution from the original common model and normalized tube

Construct both original source strips from the whole branch clips, then
consume those same strips in the selected resolution. The original disk
and its new marked rim retain the complete ordinary double-curve model,
while the intrinsic boundary-component count strictly decreases.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

open PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem exists_original_model_arc_resolution
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3)
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V2)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V2 → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (hclip : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, FinitePiecewiseAffineOn (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    (hPD : ∀ i, (P i).space ⊆ D2)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (hconfine : D2 ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (htauPL : FinitePiecewiseAffineOn tau tube)
    (htaui : InjOn tau tube) (htauK : MapsTo tau tube K.space)
    (hsheet : ∀ i z, z ∈ tube →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1))
    {Z R : Set X} {base : Z} {J : Subgroup (FundamentalGroup Z base)} [J.Normal]
    (old : OrdinaryDoubleCurveModel e f R)
    (selected : Fin 2 → old.Index)
    (alpha : ∀ i, Icc (0 : ℝ) 1 ≃ₜ old.pieces (selected i))
    (hAP : ∀ i, old.pieces (selected i) ⊆ (P i).space)
    (haxis : ∀ i (t : Icc (0 : ℝ) 1), tau ((0, 0), t) = F (f (alpha i t)))
    (hf : PolyhedralPLInCharts e f D2)
    (rim : C(Q2, Z)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J)
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (htauZ : ∀ z ∈ tube, (g (tau z) : X) ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hfR : MapsTo f D2 R) (htauR : MapsTo (fun z => (g (tau z) : X)) tube R)
    (hffrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (htaufrontier : ∀ z ∈ tube,
      (g (tau z) : X) ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ (f' : V2 → X) (rim' : C(Q2, Z)) (basepath' : Path base (rim' squareRimBase)),
      PolyhedralPLInCharts e f' D2 ∧ MapsTo f' D2 R ∧
      (∀ x : Q2, f' x = (rim' x : X)) ∧
      (∀ x ∈ D2, f' x ∈ Z ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, f' x ∈ frontier R ↔ x ∈ Q2) ∧
      basepath'.whiskeredLoopClass (squareRimLoop.map rim'.continuous) ∉ J ∧
      doubleBoundaryComponentCount f' D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount f' D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e f' R) := by
  obtain ⟨c, hc, hcd, hphysical, hte, hcv, hfull, _, hcenters, hproper⟩ :=
    exists_original_parameterized_tube_source_strips e C K F H g hH hg hgPL hsep
      P T M f hinj hclip hPL himage hMK hPD hdisj hconfine tau htauPL htaui htauK
      hsheet (fun i => old.pieces (selected i)) alpha hAP haxis
  have hci (i : Bool) : InjOn (c i) source := by
    intro p hp q hq he
    exact congrArg Subtype.val ((hc i).2.1.injective
      (show (fun p : source => c i p) ⟨p, hp⟩ =
        (fun p : source => c i p) ⟨q, hq⟩ from he))
  have hti : InjOn (fun z => (g (tau z) : X)) tube := by
    intro z hz w hw he
    exact congrArg Subtype.val (hte.injective
      (show (fun z : tube => (g (tau z) : X)) ⟨z, hz⟩ =
        (fun z : tube => (g (tau z) : X)) ⟨w, hw⟩ from he))
  exact exists_ordinary_arc_resolution e hcompat old hf rim hboundary basepath houtside
    c (fun i => (hc i).1) hci (fun i => (hc i).2.2) (hproper Z Q2 hfZ htauZ) hcd
    hphysical hti hfull (hcv false) (hcv true) hfZ htauZ hfR htauR hffrontier
    htaufrontier (selected 0) (selected 1) (hcenters false).symm (hcenters true).symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Resolution.MarkedArcStep
section
set_option maxHeartbeats 1200000
/-!
# Constructed marked arc surgery on an ordinary raw disk

A positive boundary double-component count selects an actual interval.
Its constructed model and tube, uniformly narrowed into the original
open frontier mark, produce the source strips consumed by the actual
resolution. No tube, strip, chart model, or replacement map is supplied.
-/

set_option autoImplicit false
open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn
open PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct an actual marked proper disk with strictly fewer boundary
double components from the original ordinary geometry and frontier mark. -/
theorem OrdinaryDoubleCurveModel.exists_marked_arc_resolution
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R F : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (rim : C(Q2, F)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hcount : 0 < doubleBoundaryComponentCount f D2 Q2) :
    ∃ (g : V2 → X) (rim' : C(Q2, F)) (basepath' : Path base (rim' squareRimBase)),
      PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧
      (∀ x : Q2, g x = (rim' x : X)) ∧
      (∀ x ∈ D2, g x ∈ F ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      basepath'.whiskeredLoopClass (squareRimLoop.map rim'.continuous) ∉ J ∧
      doubleBoundaryComponentCount g D2 Q2 < doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  classical
  have hmark : MapsTo f Q2 F := by
    intro x hx
    rw [hboundary ⟨x, hx⟩]
    exact (rim ⟨x, hx⟩).property
  have hfF (x : V2) (hx : x ∈ D2) : f x ∈ F ↔ x ∈ Q2 :=
    ⟨fun h ↦ (hfront x hx).mp (hF h), fun h ↦ hmark h⟩
  obtain ⟨O, hO, hfO, hOF⟩ := exists_open_neighborhood_of_proper_marked_map
    hF hFopen hin hfront hmark
  obtain ⟨i, hball⟩ := old.exists_interval_of_boundary_count_pos hcount
  obtain ⟨D, hD⟩ := old.exists_normalized_interval_tube hf he i hball hin hfront
  let _ : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.marks_full j).2.1.fintype
  obtain ⟨a, b, sigma, τ, ha, hb, hbval, hτeq, hsigma, hsigmai, _, hsigmaK,
    hsigmaaxis, hsigmasheet, _, hτPL, _, hτR, _, hτaxis, _, _, hτfront, _, _, _⟩ := hD
  have haxisO (t : I01) : τ ((0, 0), t) ∈ O := by
    rw [hτaxis]
    exact hfO (old.piece_subset_double i (a t).property).1
  obtain ⟨ε, hε, hε1, hεO⟩ := exists_tube_transverse_contraction_into_open
    hτPL.continuousOn hO haxisO
  let sigma' := sigma ∘ tubeTransverseContraction ε
  have hc := tubeTransverseContraction_mapsTo hε.le hε1
  have hsigma' : FinitePiecewiseAffineOn sigma' tube :=
    contracted_tube_finitePL hsigma hε.le hε1
  have hsigma'i : InjOn sigma' tube := by
    intro x hx y hy hxy
    exact tubeTransverseContraction_injective hε.ne' (hsigmai (hc hx) (hc hy) hxy)
  have hsigma'K : MapsTo sigma' tube D.complex.space := fun z hz ↦ hsigmaK (hc hz)
  have hsheet (j : Fin 2) (z : (ℝ × ℝ) × ℝ) (hz : z ∈ tube) :
      sigma' z ∈ (D.marks (.inr j.castSucc)).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 :=
    (hsigmasheet j _ (hc hz)).trans (tubeTransverseContraction_diagonal_iff hε.ne' j z)
  have hphys (z : (ℝ × ℝ) × ℝ) :
      (D.inverse (sigma' z) : X) = (τ ∘ tubeTransverseContraction ε) z := by
    rw [hτeq]
    rfl
  have hphysR : MapsTo (fun z ↦ (D.inverse (sigma' z) : X)) tube R := by
    intro z hz
    change (D.inverse (sigma' z) : X) ∈ R
    rw [hphys]
    exact hτR (hc hz)
  have hphysfront (z : (ℝ × ℝ) × ℝ) (hz : z ∈ tube) :
      (D.inverse (sigma' z) : X) ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [hphys]
    exact hτfront _ (hc hz)
  have hphysF (z : (ℝ × ℝ) × ℝ) (hz : z ∈ tube) :
      (D.inverse (sigma' z) : X) ∈ F ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [← hphysfront z hz, ← hOF]
    exact and_iff_right (by rw [hphys]; exact hεO hz)
  let selected : Fin 2 → old.Index := fun j ↦ Fin.cases i (fun _ ↦ old.mate i) j
  let d := old.partner.restrictSubsets (old.piece_subset_double i)
    (old.piece_subset_double (old.mate i)) (old.partner_component_iff i)
  let alpha : ∀ j : Fin 2, I01 ≃ₜ old.pieces (selected j) :=
    fun j ↦ Fin.cases a (fun _ ↦ a.trans d) j
  have haxis (j : Fin 2) (t : I01) : sigma' ((0, 0), t) = D.graph (f (alpha j t)) := by
    change sigma (tubeTransverseContraction ε ((0, 0), t)) = _
    rw [tubeTransverseContraction_axis, hsigmaaxis, hbval]
    fin_cases j
    · rfl
    · exact congrArg D.graph (old.partner_value
        ⟨a t, old.piece_subset_double i (a t).property⟩).symm
  have hinj (j : Fin 2) : InjOn f (D.source j.castSucc).space := by
    have hem : IsEmbedding (fun x : (D.source j.castSucc).space ↦ f x) := by
      fin_cases j
      · exact D.left_embedding
      · exact D.right_embedding
    intro x hx y hy hxy
    exact congrArg Subtype.val (hem.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hAP (j : Fin 2) : old.pieces (selected j) ⊆ (D.source j.castSucc).space := by
    fin_cases j
    · exact D.left_contains
    · exact D.right_contains
  exact exists_original_model_arc_resolution e he.compatible D.core D.complex
    D.graph D.homeomorph D.inverse D.homeomorph_value D.inverse_value D.inverse_PL
    D.graph_separates (fun j : Fin 2 ↦ D.source j.castSucc)
    (fun j : Fin 2 ↦ D.clips j.castSucc) (fun j : Fin 2 ↦ D.marks (.inr j.castSucc)) f
    hinj (fun j ↦ (D.clips_data j.castSucc).2.1)
    (fun j ↦ (D.clips_data j.castSucc).2.2.1)
    (fun j ↦ (D.clips_data j.castSucc).2.2.2)
    (fun j ↦ (D.marks_full (.inr j.castSucc)).1)
    (fun j ↦ D.source_subset j.castSucc) D.disjoint
    (fun x hx ↦ D.full_preimage x hx.1 (D.core_subset hx.2))
    sigma' hsigma' hsigma'i hsigma'K hsheet old selected alpha hAP haxis hf
    rim hboundary basepath houtside hfF hphysF hin hphysR hfront hphysfront

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Resolution.BoundaryTermination
section
set_option maxHeartbeats 1200000
/-!
# Finite removal of all boundary double arcs

The actual marked arc surgery strictly decreases the intrinsic boundary
component count. Strong induction therefore constructs a proper marked
ordinary disk with an embedded rim and no boundary double components,
without increasing the interior double-circle count.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}

/-- Zero boundary count excludes the entire double locus from the rim. -/
theorem OrdinaryDoubleCurveModel.double_locus_disjoint_rim_of_boundary_count_zero
    (old : OrdinaryDoubleCurveModel e f R)
    (hzero : doubleBoundaryComponentCount f D2 Q2 = 0) :
    Disjoint (doubleLocusOn f D2) Q2 := by
  have : Finite old.Index := old.finiteIndex
  have hempty : {i | (old.pieces i ∩ Q2).Nonempty} = ∅ := by
    apply (Set.ncard_eq_zero (Set.toFinite _)).mp
    rwa [← old.component_counts.1]
  apply disjoint_left.mpr
  intro x hx hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp (old.cover.symm ▸ hx)
  exact Set.notMem_empty i (hempty ▸ (show (old.pieces i ∩ Q2).Nonempty from ⟨x, hi, hq⟩))

/-- The actual whole rim is embedded once the boundary count vanishes. -/
theorem OrdinaryDoubleCurveModel.isEmbedding_rim_of_boundary_count_zero [T2Space X]
    (old : OrdinaryDoubleCurveModel e f R) (hf : ContinuousOn f D2)
    (hzero : doubleBoundaryComponentCount f D2 Q2 = 0) :
    IsEmbedding (fun x : Q2 ↦ f x) := by
  have hd := old.double_locus_disjoint_rim_of_boundary_count_zero hzero
  apply ((hf.mono sphere_subset_closedBall).domRestrict.isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  by_contra hne
  exact disjoint_left.mp hd
    ⟨sphere_subset_closedBall x.property, y, sphere_subset_closedBall y.property,
      hxy, fun h ↦ hne (Subtype.ext h)⟩ x.property

/-- Iterate the constructed marked arc surgery to an ordinary disk with
embedded whole rim, preserving exclusion and full-frontier properness. -/
theorem OrdinaryDoubleCurveModel.exists_marked_disk_without_boundary_double_curves
    [T2Space X] {F : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (rim : C(Q2, F)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ (g : V2 → X) (rim' : C(Q2, F)) (basepath' : Path base (rim' squareRimBase)),
      PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧
      (∀ x : Q2, g x = (rim' x : X)) ∧
      (∀ x ∈ D2, g x ∈ F ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      basepath'.whiskeredLoopClass (squareRimLoop.map rim'.continuous) ∉ J ∧
      doubleBoundaryComponentCount g D2 Q2 = 0 ∧
      doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) ∧ IsEmbedding (fun x : Q2 ↦ g x) := by
  generalize hn : doubleBoundaryComponentCount f D2 Q2 = n
  induction n using Nat.strong_induction_on generalizing f rim with
  | h n ih =>
    by_cases hzero : doubleBoundaryComponentCount f D2 Q2 = 0
    · have hfF (x : V2) (hx : x ∈ D2) : f x ∈ F ↔ x ∈ Q2 := by
        constructor
        · exact fun h ↦ (hfront x hx).mp (hF h)
        · intro hq
          rw [hboundary ⟨x, hq⟩]
          exact (rim ⟨x, hq⟩).property
      exact ⟨f, rim, basepath, hf, hin, hboundary, hfF, hfront, houtside,
        hzero, le_rfl, ⟨old⟩, old.isEmbedding_rim_of_boundary_count_zero hf.continuousOn hzero⟩
    · obtain ⟨g, rim', path', hg, hgR, hgr, hgF, hgfront, hgout, hless, hcircle, ⟨model⟩⟩ :=
        old.exists_marked_arc_resolution hf he hF hFopen rim hboundary basepath houtside
          hin hfront (Nat.pos_of_ne_zero hzero)
      obtain ⟨g', rim'', path'', hg', hg'R, hg'r, hg'F, hg'front, hg'out, hzero',
        hcircle', model', hemb⟩ := ih (doubleBoundaryComponentCount g D2 Q2)
          (hn ▸ hless) model hg rim' hgr path' hgout hgR hgfront rfl
      exact ⟨g', rim'', path'', hg', hg'R, hg'r, hg'F, hg'front, hg'out, hzero',
        hcircle'.trans hcircle, model', hemb⟩

end PoincareMT.M76.Dehn
end
