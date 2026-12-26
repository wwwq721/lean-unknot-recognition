-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL066
import MyMathProject.TopologyPilot.HKPL067

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLDiskPrismPasting
section
/-!
# Pasting the two actually extended disk-prism halves

Reflect only the time coordinate on the negative half. The two maps
agree on the whole central disk and meet nowhere else, so finite PL
union gluing retains both complete half maps. See Hudson1969,
pp.15--19,58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
local notation "I-" => Icc (-1 : ℝ) 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Paste two finite PL disk-prism extensions along their unchanged
whole base. Both complete half maps, including every assigned side
value, remain literal restrictions of the result. See351. -/
theorem IsFinitePLBallPair.exists_two_sided_disk_prism
    {B q N Nm Np : Set E} (hB : IsFinitePLBallPair (ℝ × ℝ) B q)
    (M : (B ×ˢ I+ : Set (E × ℝ)) ≃ₜ Nm)
    (P : (B ×ˢ I+ : Set (E × ℝ)) ≃ₜ Np)
    (hM : M.IsFinitePL) (hP : P.IsFinitePL)
    (hM0 : ∀ (x : E) (hx : x ∈ B),
      (M ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (hP0 : ∀ (x : E) (hx : x ∈ B),
      (P ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (hmeet : Nm ∩ Np = B) (hcover : Nm ∪ Np = N) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.IsFinitePL ∧
      (∀ (x : E × ℝ) (hx : x ∈ B ×ˢ I+),
        (H ⟨x, ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩⟩ : E) = P ⟨x, hx⟩) ∧
      ∀ (x : E × ℝ) (hx : x ∈ B ×ˢ I-),
        (H ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans zero_le_one⟩⟩ : E) =
          M ⟨(x.1, -x.2), ⟨hx.1, neg_nonneg.mpr hx.2.2,
            by linarith [hx.2.1]⟩⟩ := by
  classical
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hball := hB.prod (isFinitePLBallPair_Icc (show (-1 : ℝ) < 0 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hj : FinitePiecewiseAffineOn j (B ×ˢ I-) :=
    ⟨K, hK, hKs, K.affineOnFaces_affine j⟩
  have hji : InjOn j (B ×ˢ I-) := by
    intro x _ y _ he
    change (x.1, -x.2) = (y.1, -y.2) at he
    have hfirst := congrArg (fun z : E × ℝ => z.1) he
    have hsecond := congrArg (fun z : E × ℝ => z.2) he
    exact Prod.ext hfirst (neg_injective hsecond)
  have hjimage : j '' (B ×ˢ I-) = B ×ˢ I+ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ I+
      constructor <;> linarith [hy.2.1, hy.2.2]
    · rintro ⟨hx, ht⟩
      refine ⟨(x.1, -x.2), ⟨hx, ?_⟩, ?_⟩
      · constructor <;> linarith [ht.1, ht.2]
      · change (x.1, - -x.2) = x
        simp only [neg_neg, Prod.mk.eta]
  have hjex := hj.exists_homeomorph_image hji
  rw [hjimage] at hjex
  obtain ⟨J, hJ, hJval⟩ := hjex
  let M' := J.trans M
  have hM' : M'.IsFinitePL := hJ.trans hM
  have hM'0 (x : E) (hx : x ∈ B) :
      (M' ⟨(x, 0), ⟨hx, by norm_num, le_rfl⟩⟩ : E) = x := by
    have he : J ⟨(x, 0), ⟨hx, by norm_num, le_rfl⟩⟩ =
        ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ := by
      apply Subtype.ext
      rw [hJval]
      change (x, -(0 : ℝ)) = (x, 0)
      rw [neg_zero]
    change (M (J _) : E) = x
    rw [he]
    exact hM0 x hx
  have hM'B (x : (B ×ˢ I- : Set (E × ℝ))) :
      (M' x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    constructor
    · intro hxB
      have he : M' ⟨((M' x : E), 0), ⟨hxB, by norm_num, le_rfl⟩⟩ = M' x :=
        Subtype.ext (hM'0 (M' x) hxB)
      exact (congrArg (fun z : (B ×ˢ I- : Set (E × ℝ)) => (z : E × ℝ).2)
        (M'.injective he)).symm
    · intro ht
      have he : x = ⟨((x : E × ℝ).1, 0), ⟨x.property.1, by norm_num, le_rfl⟩⟩ :=
        Subtype.ext (Prod.ext rfl ht)
      have hv : (M' x : E) = (x : E × ℝ).1 := by
        rw [he]
        exact hM'0 _ x.property.1
      exact hv.symm ▸ x.property.1
  have hoverlap (x : (B ×ˢ I- : Set (E × ℝ))) :
      (x : E × ℝ) ∈ B ×ˢ I+ ↔ (M' x : E) ∈ Np := by
    have hx0 : (x : E × ℝ) ∈ B ×ˢ I+ ↔ (x : E × ℝ).2 = 0 := by
      constructor
      · exact fun h => le_antisymm x.property.2.2 h.2.1
      · intro h
        exact ⟨x.property.1, by rw [h]; exact ⟨le_rfl, zero_le_one⟩⟩
    rw [hx0, ← hM'B]
    constructor
    · exact fun h => (hmeet.symm.subset h).2
    · exact fun h => hmeet.subset ⟨(M' x).property, h⟩
  have hagree (x : E × ℝ) (hxM : x ∈ B ×ˢ I-) (hxP : x ∈ B ×ˢ I+) :
      (M' ⟨x, hxM⟩ : E) = P ⟨x, hxP⟩ := by
    have ht : x.2 = 0 := le_antisymm hxM.2.2 hxP.2.1
    have hx : x = (x.1, 0) := Prod.ext rfl ht
    have heM : (⟨x, hxM⟩ : (B ×ˢ I- : Set (E × ℝ))) =
        ⟨(x.1, 0), ⟨hxM.1, by norm_num, le_rfl⟩⟩ := Subtype.ext hx
    have heP : (⟨x, hxP⟩ : (B ×ˢ I+ : Set (E × ℝ))) =
        ⟨(x.1, 0), ⟨hxP.1, le_rfl, zero_le_one⟩⟩ := Subtype.ext hx
    rw [heM, heP]
    exact (hM'0 x.1 hxM.1).trans (hP0 x.1 hxP.1).symm
  obtain ⟨G, hG, hGM, hGP⟩ := Homeomorph.exists_union_finitePL M' P hM' hP hoverlap hagree
  have hsource : (B ×ˢ I-) ∪ (B ×ˢ I+) = B ×ˢ I := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1, h.2.2.trans zero_le_one⟩
      · exact ⟨h.1, (by linarith [h.2.1]), h.2.2⟩
    · intro h
      exact (le_total x.2 0).elim
        (fun ht => Or.inl ⟨h.1, h.2.1, ht⟩) (fun ht => Or.inr ⟨h.1, ht, h.2.2⟩)
  let H := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr hcover))
  have hH : H.IsFinitePL := hG.setCongr hsource hcover
  refine ⟨H, hH, fun x hx => hGP ⟨x, hx⟩, ?_⟩
  intro x hx
  have he : J ⟨x, hx⟩ =
      ⟨(x.1, -x.2), ⟨hx.1, neg_nonneg.mpr hx.2.2,
        by linarith [hx.2.1]⟩⟩ := Subtype.ext (hJval _)
  have hkeep : (H ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans zero_le_one⟩⟩ : E) = M' ⟨x, hx⟩ :=
    hGM ⟨x, hx⟩
  rw [hkeep]
  change (M (J ⟨x, hx⟩) : E) = _
  rw [he]

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Maps.OriginalVertexExtension
section
/-!
# Extend the whole original side band across its vertex region

The two actual closed signed half-balls retain the whole original
band. Their extensions agree on the entire central base, and full
frontier coverage proves exact properness after pasting.
See Hudson1969, pp.15--19,58--63 and rigidity032.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}
  {P : OriginalLowerProducts T} {p : (T.marked 2).vertices}

open Classical in
/-- Extend the actual whole original band, preserving all its values
and the complete central disk. Full original-frontier preimage is
derived from whole-band coverage and injectivity. See rigidity032. -/
theorem OriginalVertexBand.exists_product (F : OriginalVertexBand P p) :
    ∃ H : (T.diskDualBase {(p : T.index → ℝ × V3)} ×ˢ I :
        Set ((T.index → ℝ × V3) × ℝ)) ≃ₜ T.dualRegion {(p : T.index → ℝ × V3)},
      H.IsFinitePL ∧
      (∀ (x : T.index → ℝ × V3) (hx : x ∈ T.diskDualBase {(p : T.index → ℝ × V3)}),
        (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : T.index → ℝ × V3) = x) ∧
      (∀ (x : (T.index → ℝ × V3) × ℝ)
        (hx : x ∈ (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I),
        (H ⟨x, ⟨(T.vertex_base_ballPair p).1 hx.1, hx.2⟩⟩ : T.index → ℝ × V3) = F.map x) ∧
      ∀ x : (T.diskDualBase {(p : T.index → ℝ × V3)} ×ˢ I :
          Set ((T.index → ℝ × V3) × ℝ)),
        (H x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔
          (x : (T.index → ℝ × V3) × ℝ).1 ∈ (T.marked 1).space := by
  classical
  let E := T.index → ℝ × V3
  let B := T.diskDualBase {(p : E)}
  let N := T.dualRegion {(p : E)}
  let Q := T.dualRegionRim {(p : E)}
  let q := Q ∩ (T.marked 2).space
  let h := T.height p
  let Np := N ∩ {x | 0 ≤ h x}
  let Nm := N ∩ {x | h x ≤ 0}
  let Sp := (Q ∩ {x | 0 ≤ h x}) ∪ B
  let Sm := (Q ∩ {x | h x ≤ 0}) ∪ B
  have hB : IsFinitePLBallPair (ℝ × ℝ) B q := T.vertex_base_ballPair p
  have hQN : Q ⊆ N := by
    have hq : Q = (((T.vertexBlock p).link p).space ∩ (T.marked 0).space) ∪
        ((T.vertexBlock p).space ∩ (T.marked 1).space) := by
      dsimp only [Q, OriginalProperDiskTriangulation.dualRegionRim]
      rw [Finset.centroid_singleton]
      rfl
    rw [hq]
    rintro x (hx | hx)
    · have hlink : (T.vertexBlock p).link p ≤ T.vertexBlock p := fun _ hs => hs.1
      exact ⟨SimplicialComplex.space_subset_of_le hlink hx.1, hx.2⟩
    · exact ⟨hx.1, T.boundary_space_subset_region hx.2⟩
  have hbase : B = N ∩ (T.marked 2).space := rfl
  have hbasezero (x : E) (hx : x ∈ N) : x ∈ B ↔ h x = 0 := by
    have he := T.height_eq_zero_iff_on_dualRegion p (Finset.mem_singleton_self _) hx
    rw [hbase]
    exact (and_iff_right hx).trans he.symm
  have hcontact (x : E × ℝ) (hx : x ∈ q ×ˢ I) : F.map x ∈ B ↔ x.2 = 0 := by
    rw [hbasezero _ (hQN (F.inside hx))]
    constructor
    · intro he
      exact le_antisymm ((F.negative x hx).mp he.le) ((F.positive x hx).mp he.ge)
    · intro ht
      exact le_antisymm ((F.negative x hx).mpr ht.le) ((F.positive x hx).mpr ht.ge)
  obtain ⟨hpball, hpout⟩ := T.vertex_half_ballPair_and_outside p
    (T.weight (T.chart_index p)) (T.weight_nonzero (T.chart_index p))
  change IsFinitePLBallPair C3 Np Sp at hpball
  change (Sp \ B).Nonempty at hpout
  have hmdata := T.vertex_half_ballPair_and_outside p
    (-T.weight (T.chart_index p)) (neg_ne_zero.mpr (T.weight_nonzero (T.chart_index p)))
  have hmdata' : IsFinitePLBallPair C3 Nm Sm ∧ (Sm \ B).Nonempty := by
    simpa only [Nm, Sm, h, B, N, Q, OriginalProperDiskTriangulation.height,
      neg_mul, neg_nonneg] using hmdata
  obtain ⟨hmball, hmout⟩ := hmdata'
  have hplus : q ×ˢ I+ ⊆ q ×ˢ I := fun _ hx =>
    ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩
  obtain ⟨K, hK, hKs, _⟩ := F.piecewiseAffine
  let a : (E × ℝ) →ᵃ[ℝ] ℝ :=
    -(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap.toAffineMap
  obtain ⟨L, hL, hLs⟩ := K.exists_finite_triangulation_inter_halfspaces hK {a}
  have hLspace : L.space = q ×ˢ I+ := by
    rw [hLs, hKs]
    ext x
    simp only [Finset.mem_singleton, forall_eq, mem_inter_iff, mem_prod, mem_Icc]
    change (((x.1 ∈ q ∧ -1 ≤ x.2 ∧ x.2 ≤ 1) ∧ -x.2 ≤ 0) ↔
      (x.1 ∈ q ∧ 0 ≤ x.2 ∧ x.2 ≤ 1))
    constructor
    · exact fun hx => ⟨hx.1.1, neg_nonpos.mp hx.2, hx.1.2.2⟩
    · exact fun hx => ⟨⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩,
        neg_nonpos.mpr hx.2.1⟩
  have hFp : FinitePiecewiseAffineOn F.map (q ×ˢ I+) := by
    rw [← hLspace]
    exact F.piecewiseAffine.restrict L hL (hLspace.subset.trans hplus)
  let r : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hr : FinitePiecewiseAffineOn r (q ×ˢ I+) :=
    ⟨L, hL, hLspace, L.affineOnFaces_affine r⟩
  have hrmap : MapsTo r (q ×ˢ I+) (q ×ˢ I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change -x.2 ∈ I
    constructor <;> linarith [hx.2.1, hx.2.2]
  let Fm := F.map ∘ r
  have hFm : FinitePiecewiseAffineOn Fm (q ×ˢ I+) := F.piecewiseAffine.comp hr hrmap
  have him : InjOn Fm (q ×ˢ I+) := by
    intro x hx y hy he
    have he' := F.injective (hrmap hx) (hrmap hy) he
    change (x.1, -x.2) = (y.1, -y.2) at he'
    have hfirst := congrArg (fun z : E × ℝ => z.1) he'
    have hsecond := congrArg (fun z : E × ℝ => z.2) he'
    exact Prod.ext hfirst (neg_injective hsecond)
  have hFSp : MapsTo F.map (q ×ˢ I+) Sp := by
    intro x hx
    exact Or.inl ⟨F.inside (hplus hx), (F.positive x (hplus hx)).mpr hx.2.1⟩
  have hFSm : MapsTo Fm (q ×ˢ I+) Sm := by
    intro x hx
    exact Or.inl ⟨F.inside (hrmap hx),
      (F.negative (r x) (hrmap hx)).mpr (neg_nonpos.mpr hx.2.1)⟩
  have hFm0 (x : E) (hx : x ∈ q) : Fm (x, 0) = x := by
    change F.map (x, -(0 : ℝ)) = x
    rw [neg_zero]
    exact F.central x hx
  have hFmB (x : E × ℝ) (hx : x ∈ q ×ˢ I+) : Fm x ∈ B ↔ x.2 = 0 := by
    change F.map (r x) ∈ B ↔ x.2 = 0
    rw [hcontact _ (hrmap hx)]
    change -x.2 = 0 ↔ x.2 = 0
    exact neg_eq_zero
  obtain ⟨HP, hHP, hHP0, hHPSide, _, _⟩ := hpball.exists_disk_prism_extension hB
    subset_union_right hpout F.map hFp (F.injective.mono hplus) hFSp F.central
    (fun x hx => hcontact x (hplus hx))
  obtain ⟨HM, hHM, hHM0, hHMSide, _, _⟩ := hmball.exists_disk_prism_extension hB
    subset_union_right hmout Fm hFm him hFSm hFm0 hFmB
  have hmeet : Nm ∩ Np = B := by
    ext x
    constructor
    · intro hx
      exact (hbasezero x hx.1.1).mpr (le_antisymm hx.1.2 hx.2.2)
    · intro hx
      have hxN := (hbase.subset hx).1
      have hz := (hbasezero x hxN).mp hx
      exact ⟨⟨hxN, hz.le⟩, hxN, hz.ge⟩
  have hcover : Nm ∪ Np = N := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      exact (le_total (h x) 0).elim (fun hz => Or.inl ⟨hx, hz⟩)
        (fun hz => Or.inr ⟨hx, hz⟩)
  obtain ⟨H, hH, hkeepP, hkeepM⟩ :=
    hB.exists_two_sided_disk_prism HM HP hHM hHP hHM0 hHP0 hmeet hcover
  have hcenter (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x :=
    (hkeepP (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans (hHP0 x hx)
  have hside (x : E × ℝ) (hx : x ∈ q ×ˢ I) :
      (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F.map x := by
    by_cases ht : 0 ≤ x.2
    · exact (hkeepP x ⟨hB.1 hx.1, ht, hx.2.2⟩).trans
        (hHPSide x ⟨hx.1, ht, hx.2.2⟩)
    · have ht' : x.2 ≤ 0 := (lt_of_not_ge ht).le
      have hy : (x.1, -x.2) ∈ q ×ˢ I+ :=
        ⟨hx.1, neg_nonneg.mpr ht', by linarith [hx.2.1]⟩
      have hval := (hkeepM x ⟨hB.1 hx.1, hx.2.1, ht'⟩).trans
        (hHMSide (x.1, -x.2) hy)
      have hvalue : Fm (x.1, -x.2) = F.map x := by
        change F.map (x.1, - -x.2) = F.map x
        simp only [neg_neg, Prod.mk.eta]
      exact hval.trans hvalue
  refine ⟨H, hH, hcenter, hside, ?_⟩
  intro x
  constructor
  · intro hxF
    obtain ⟨y, hy, hyx⟩ := F.frontier_image_subset ⟨(H x).property.1, hxF⟩
    have he : H ⟨y, ⟨hB.1 hy.1, hy.2⟩⟩ = H x :=
      Subtype.ext ((hside y hy).trans hyx)
    have hey : y = (x : E × ℝ) := congrArg Subtype.val (H.injective he)
    have hyF : y.1 ∈ (T.marked 1).space := (F.proper y hy).mp (hyx.symm ▸ hxF)
    exact congrArg Prod.fst hey ▸ hyF
  · intro hxF
    have hxq : (x : E × ℝ).1 ∈ q := by
      rw [show q = T.dualRegionRim {(p : E)} ∩ (T.marked 2).space from rfl,
        T.vertex_base_rim_eq]
      exact Or.inr ⟨x.property.1, hxF⟩
    rw [hside (x : E × ℝ) ⟨hxq, x.property.2⟩]
    exact (F.proper x ⟨hxq, x.property.2⟩).mpr hxF

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalFrontierProduct
section
/-!
# The complete original frontier product with prescribed edge fibers

The following record retains one total map on the whole original
boundary base. The next module constructs it from the same chosen
lower family. See Hudson1969, pp.15--19,58--63 and rigidity030.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

open Classical in
/-- One full original frontier product preserving the already chosen
incident boundary-edge products. Its producer assumes no frontier
product or extra side data. See rigidity030. -/
structure OriginalFrontierProduct (P : OriginalLowerProducts T)
    (p : (T.marked 2).vertices) where
  map : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  piecewiseAffine : FinitePiecewiseAffineOn map
    ((T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I)
  injective : InjOn map
    ((T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I)
  image_eq : map ''
      ((T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I) =
    (T.vertexBlock p).space ∩ (T.marked 1).space
  central : ∀ x ∈ T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space,
    map (x, 0) = x
  rim : ∀ x ∈ (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I,
    map x ∈ ((T.vertexBlock p).link p).space ↔
      x.1 ∈ ((T.vertexBlock p).link p).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ x ∈ (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I,
    0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I,
    T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  keep_edge : ∀ s ∈ (T.marked 2).faces, s ∈ (T.marked 1).faces →
    (p : T.index → ℝ × V3) ∈ s → s.card = 2 → ∀ t ∈ I,
      map (s.centroid ℝ id, t) = P.map s (s.centroid ℝ id, t)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Affine.Mathlib.ConvexAffineSectionBallPair
section
/-!
# Actual finite PL ball pairs of convex affine sections

The finite inequalities construct the section triangulation. Its
complete frontier comes from the exact convex-section frontier
identity. See Hudson1969, pp.12--19 and rigidity029, section1.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Finite ι]

/-- Finite inequalities and an actual affine retraction construct
the entire section ball pair, with its full ambient-frontier contact.
See rigidity029, section1. -/
theorem isFinitePLBallPair_convex_affine_section
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (L : ι → E →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1})
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F)
    (hleft : Function.LeftInverse r a) (ha0 : a 0 = 0) :
    IsFinitePLBallPair F (C ∩ range a) (frontier C ∩ range a) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hright : LeftInvOn a r (range a) := by
    rintro x ⟨y, rfl⟩
    rw [hleft y]
  have hrange : range a = {x | a (r x) = x} := by
    ext x
    exact ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
  have hclosed : IsClosed (range a) := by
    rw [hrange]
    exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
  have himage : r '' (C ∩ range a) = a ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ C
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, mem_range_self y⟩, hleft y⟩
  have hCp : IsCompact (a ⁻¹' C) := himage ▸ (hC.inter_right hclosed).image r.continuous
  have hcvp : Convex ℝ (a ⁻¹' C) := hcv.affine_preimage a.toAffineMap
  have hz : (0 : F) ∈ interior (a ⁻¹' C) := by
    apply preimage_interior_subset_interior_preimage a.continuous
    change a 0 ∈ interior C
    rwa [ha0]
  let forms : Finset (F →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ F 1)
  have hforms : a ⁻¹' C = {x | ∀ A ∈ forms, A x ≤ 0} := by
    ext x
    simp only [mem_preimage, hrep, mem_ofPred_eq, forms, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, AffineMap.const_apply,
      LinearMap.coe_toAffineMap, sub_nonpos]
    rfl
  obtain ⟨K, hK, hKs⟩ := hCp.exists_finite_triangulation_of_halfspaces forms hforms
  have hball := isFinitePLBallPair_of_compact_convex hCp hcvp ⟨0, hz⟩ K hK hKs
  have h := hball.affine_image a hleft.injective.injOn
  rwa [a.frontier_preimage_convex hC.isClosed hcv ⟨0, ha0.symm ▸ hzero⟩,
    image_preimage_eq_inter_range, image_preimage_eq_inter_range] at h

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalFrontierVertex
section
/-!
# The whole old-frontier vertex disk in the original model

The actual convex chart keeps the full old-boundary cut. Its affine
plane section and the same finite PL inverse construct the entire
frontier disk with its complete link rim. See Hudson1969, pp.12--19,
58--63 and rigidity029, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The entire original boundary contact is a finite PL disk,
whose full rim is its actual ambient-link contact. All section data
are constructed from the original T. See rigidity029, section2. -/
theorem frontier_vertex_ballPair (p : (T.marked 2).vertices)
    (hpfront : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    IsFinitePLBallPair P2 ((T.vertexBlock p).space ∩ (T.marked 1).space)
      (((T.vertexBlock p).space ∩ (T.marked 1).space) ∩
        ((T.vertexBlock p).link p).space) := by
  let N := T.vertexBlock p
  obtain ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hbp, hlink, _, _, _, hfront⟩ :=
    T.exists_vertex_base_convex_chart p
  have htrue := hbp.mpr hpfront
  have hboundary (x : N.space) : (x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔
      (G x : C3).1.1 = 0 := by
    simpa only [htrue, true_and] using hfront x
  let a : P2 →L[ℝ] C3 :=
    { toFun := fun z => ((0, z.1), z.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := by fun_prop }
  let r : C3 →L[ℝ] P2 :=
    { toFun := fun z => (z.1.2, z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  have harange : range a = {x : C3 | x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x.1.2, x.2), Prod.ext (Prod.ext hx.symm rfl) rfl⟩
  have hsection := isFinitePLBallPair_convex_affine_section hC hcv hz L hrep
    a.toContinuousAffineMap r.toContinuousAffineMap (fun _ => rfl) rfl
  change IsFinitePLBallPair P2 (C ∩ range a) (frontier C ∩ range a) at hsection
  rw [harange] at hsection
  obtain ⟨g, hg, hgval⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hgval] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set C3) (S : Set (T.index → ℝ × V3))
      (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : C3) ∈ U ↔ (x : T.index → ℝ × V3) ∈ S) :
      g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : T.index → ℝ × V3) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [hgval] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← hgval, G.symm_apply_apply]
  have hbody : g '' (C ∩ {x : C3 | x.1.1 = 0}) = N.space ∩ (T.marked 1).space := by
    apply himage _ _ inter_subset_left inter_subset_left
    intro x
    exact ⟨fun hx => ⟨x.property, (hboundary x).mpr hx.2⟩,
      fun hx => ⟨(G x).property, (hboundary x).mp hx.2⟩⟩
  have hrim : g '' (frontier C ∩ {x : C3 | x.1.1 = 0}) =
      (N.space ∩ (T.marked 1).space) ∩ (N.link p).space := by
    apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
      (inter_subset_left.trans inter_subset_left)
    intro x
    exact ⟨fun hx => ⟨⟨x.property, (hboundary x).mpr hx.2⟩, (hlink x).mpr hx.1⟩,
      fun hx => ⟨(hlink x).mp hx.2, (hboundary x).mp hx.1.2⟩⟩
  have hball := hsection.image_of_subset hg inter_subset_left hginj
  simpa only [hbody, hrim] using hball

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalFrontierZero
section
/-!
# The complete unchanged height-zero interval in the frontier vertex disk

The whole original boundary lies in the region, so the checked normal
zero equation holds on the complete frontier disk. The actual base
intervals retain both exact rim endpoints. See rigidity029, section3.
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
/-- Construct the full interval and both endpoints of the original
normal-zero section, retaining its actual continuous labelled height.
See rigidity029, section3. -/
theorem frontier_vertex_zero_data (p : (T.marked 2).vertices)
    (hpfront : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    ∃ a : Bool → (T.index → ℝ × V3), a false ≠ a true ∧
      IsFinitePLBallPair ℝ
        (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space)
        {a false, a true} ∧
      ContinuousOn (T.height p) ((T.vertexBlock p).space ∩ (T.marked 1).space) ∧
      ((T.vertexBlock p).space ∩ (T.marked 1).space) ∩ {x | T.height p x = 0} =
        T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space ∧
      (((T.vertexBlock p).space ∩ (T.marked 1).space) ∩
        ((T.vertexBlock p).link p).space) ∩ {x | T.height p x = 0} =
          {a false, a true} := by
  classical
  obtain ⟨u, v, huv, hA, _, hinter⟩ := T.exists_boundary_vertex_base_intervals p hpfront
  let a : Bool → (T.index → ℝ × V3) := fun k => if k then v else u
  let F := (T.vertexBlock p).space ∩ (T.marked 1).space
  let Q := F ∩ ((T.vertexBlock p).link p).space
  let A := T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space
  have hFU : F ⊆ T.dualRegion {(p : T.index → ℝ × V3)} :=
    fun _ hx => ⟨hx.1, T.boundary_space_subset_region hx.2⟩
  have hzero (x : T.index → ℝ × V3) (hx : x ∈ F) :
      T.height p x = 0 ↔ x ∈ (T.marked 2).space :=
    T.height_eq_zero_iff_on_dualRegion p (Finset.mem_singleton_self _) (hFU hx)
  have hAzero : F ∩ {x | T.height p x = 0} = A := by
    ext x
    constructor
    · intro hx
      exact ⟨(T.vertex_base_eq_inter p).symm.subset
        ⟨hx.1.1, (hzero x hx.1).mp hx.2⟩, hx.1.2⟩
    · intro hx
      have hxB := (T.vertex_base_eq_inter p).subset hx.1
      exact ⟨⟨hxB.1, hx.2⟩, (hzero x ⟨hxB.1, hx.2⟩).mpr hxB.2⟩
  have hAF : A ⊆ F :=
    fun _ hx => ⟨((T.vertex_base_eq_inter p).subset hx.1).1, hx.2⟩
  have hAQ : A ∩ Q = {u, v} := by
    rw [← hinter]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.1.1, hx.2.2⟩,
      fun hx => ⟨hx.1, hAF hx.1, hx.2.2⟩⟩
  have hQzero : Q ∩ {x | T.height p x = 0} = {u, v} := by
    rw [← hAQ]
    ext x
    exact ⟨fun hx => ⟨hAzero.subset ⟨hx.1.1, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, (hAzero.symm.subset hx.1).2⟩⟩
  exact ⟨a, huv, hA,
    (T.continuousOn_height_dualRegion p (Finset.mem_singleton_self _)).mono hFU,
    hAzero, hQzero⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalIncidentEdgeLink
section
/-!
# Entire original edge duals in the endpoint vertex link

The unchanged ambient centroid labels exclude the endpoint from every
edge-dual face. The whole face hull therefore lies in the actual
vertex link. See Hudson1969, pp.58--63 and rigidity029, section4.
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
/-- Retain the complete dual of an original incident disk edge on
the actual vertex link, including every prescribed time fiber.
See rigidity029, section4. -/
theorem edge_dual_subset_vertex_link (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) (hps : (p : T.index → ℝ × V3) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.barycentricDualBlock s).space ⊆ ((T.vertexBlock p).link p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.vertexBlock p
  have hpK : {(p : T.index → ℝ × V3)} ∈ T.ambient.faces :=
    T.ambient.down_closed (T.marked_le 2 hs)
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty _)
  have hstar : N.closedStar p = N := (T.vertexBlock_centered_chart p).2.2.1
  change (T.ambient.barycentricDualBlock s).space ⊆ (N.link p).space
  intro x hx
  obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hfN : f ∈ N.faces := T.ambient.barycentricDualBlock_antitone
    (Finset.singleton_subset_iff.mpr hps) hf
  have hpnot : (p : T.index → ℝ × V3) ∉ f := by
    intro hpf
    obtain ⟨u, hu, hsu, hup⟩ := hf.2 p hpf
    have he : (⟨u, hu⟩ : T.ambient.faces) = ⟨{(p : T.index → ℝ × V3)}, hpK⟩ :=
      T.ambient.faceCentroid_injective (by
        simpa only [Finset.centroid_singleton, id_eq] using hup)
    have huone : u = {(p : T.index → ℝ × V3)} := congrArg Subtype.val he
    have hle := Finset.card_le_card hsu
    rw [huone, Finset.card_singleton, hcard] at hle
    omega
  have hfst : f ∈ (N.closedStar p).faces := hstar.symm ▸ hfN
  exact (N.link p).convexHull_subset_space ⟨hfN, hpnot, hfst.2⟩ hxf

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalFrontierEndpoints
section
/-!
# Actual original boundary-edge labels of frontier-base endpoints

The complete rim dual meets the ambient vertex link in its own link.
Its whole faces are singleton centroids because the original square
rim has dimension one. See Hudson1969, pp.8--9 and rigidity029, section4.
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
/-- Every whole frontier-base endpoint is precisely an original
boundary disk edge centroid, with its complete original face label.
See rigidity029, section4. -/
theorem mem_boundary_vertex_base_endpoints_iff (p : (T.marked 2).vertices)
    (hpfront : (p : T.index → ℝ × V3) ∈ (T.marked 1).space)
    (x : T.index → ℝ × V3) :
    x ∈ (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ∩
        ((T.vertexBlock p).link p).space ↔
      ∃ s : Finset (T.index → ℝ × V3), s ∈ (T.marked 2).faces ∧
        s ∈ (T.marked 1).faces ∧ (p : T.index → ℝ × V3) ∈ s ∧
        s.card = 2 ∧ s.centroid ℝ id = x := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  let N := T.vertexBlock p
  let M := (T.marked 3).barycentricDualBlock {(p : T.index → ℝ × V3)}
  have hpB : {(p : T.index → ℝ × V3)} ∈ (T.marked 1).faces :=
    (SimplicialComplex.vertex_mem_subcomplex_space_iff (T.marked_le 1)
      (T.marked_le 2 p.property)).mp hpfront
  have hpQ : {(p : T.index → ℝ × V3)} ∈ (T.marked 3).faces :=
    (T.disk_face_mem_boundary_iff p.property).mp hpB
  have hM : T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space = M.space := by
    change (T.dualRegion {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ∩
      (T.marked 1).space = M.space
    rw [T.dualRegion_inter_disk, T.disk_dual_inter_boundary]
  have hstar : M.closedStar p = M := by
    simpa only [Finset.centroid_singleton, id_eq] using
      (T.marked 3).barycentricDualBlock_closedStar_faceCentroid hpQ
  have hlink : (M.link p).space = M.space ∩ (N.link p).space :=
    SimplicialComplex.link_space_eq_inter_of_closedStar_eq N M
      (T.ambient.barycentricDualBlock_mono_of_subcomplex
        (T.marked 3) (T.marked_le 3) {(p : T.index → ℝ × V3)}) p hstar
  rw [hM, ← hlink]
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨a, ha, hfaces, hchain, hfa⟩ :=
      ((T.marked 3).barycentricSubdivision_faces_of_face_chains f).mp hf.1.1
    have hdata (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) :
        (p : T.index → ℝ × V3) ∈ u ∧ u.card = 2 := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : (T.marked 3).faces) = ⟨u, hfaces u hu⟩ :=
        (T.marked 3).faceCentroid_injective hvu
      have hvu' : v = u := congrArg Subtype.val he
      have hpu : (p : T.index → ℝ × V3) ∈ u :=
        hvu' ▸ hpv (Finset.mem_singleton_self _)
      have hne : {(p : T.index → ℝ × V3)} ≠ u := by
        intro hueq
        apply hf.2.1
        simpa only [← hueq, Finset.centroid_singleton, id_eq] using hcu
      have hlt := Finset.card_lt_card
        ((Finset.singleton_subset_iff.mpr hpu).ssubset_of_ne hne)
      have hle := T.rim_face_card_le (hfaces u hu)
      rw [Finset.card_singleton] at hlt
      exact ⟨hpu, by omega⟩
    obtain ⟨s, hs⟩ := ha
    have hsame (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) : u = s := by
      rcases hchain u hu s hs with h | h
      · exact Finset.eq_of_subset_of_card_le h (by rw [(hdata u hu).2, (hdata s hs).2])
      · exact (Finset.eq_of_subset_of_card_le h
          (by rw [(hdata u hu).2, (hdata s hs).2])).symm
    have hsub : (f : Set (T.index → ℝ × V3)) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact congrArg (fun v : Finset (T.index → ℝ × V3) => v.centroid ℝ id) (hsame u hu)
    have hxs : x = s.centroid ℝ id := by
      simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono hsub hxf
    exact ⟨s, T.rim_le_disk (hfaces s hs), T.rim_le_boundary (hfaces s hs),
      (hdata s hs).1, (hdata s hs).2, hxs.symm⟩
  · rintro ⟨s, hsD, hsB, hps, hcard, rfl⟩
    have hsQ := (T.disk_face_mem_boundary_iff hsD).mp hsB
    have hstrict : {(p : T.index → ℝ × V3)} ≠ s := by
      intro heq
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, hcard] at hc
      omega
    simpa only [Finset.centroid_singleton, id_eq] using
      (T.marked 3).cofaceCentroid_mem_dualBlock_link hpQ hsQ
        (Finset.singleton_subset_iff.mpr hps) hstrict

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.HamiltonProperDiskSignedProduct
section
/-!
# A complete signed interval product with prescribed endpoint fibers

Construct both actual signed half-disks, extend their whole rectangle
boundaries, and paste across the unchanged central interval. Both end
fibers and all endpoint times are retained. See Hudson pp.15--19, 58--63
and M76 derivation351d.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
local notation "I-" => Icc (-1 : ℝ) 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Two complete prescribed endpoint fibers determine a finite PL
product across the actual signed disk. The whole zero interval, rim,
and both sign preimages are retained. See derivation351d. -/
theorem exists_signed_interval_product {N Q B : Set E} (a : Bool → E)
    (hN : IsFinitePLBallPair (ℝ × ℝ) N Q)
    (hB : IsFinitePLBallPair ℝ B {a false, a true}) (ha : a false ≠ a true)
    (f : E → ℝ) (hf : ContinuousOn f N)
    (hzero : N ∩ {x | f x = 0} = B)
    (hqzero : Q ∩ {x | f x = 0} = {a false, a true})
    (F : Bool → ℝ → E) (hF : ∀ i, FinitePiecewiseAffineOn (F i) I)
    (hi : ∀ i, InjOn (F i) I) (hFa : ∀ i, F i 0 = a i)
    (hFQ : ∀ i, F i '' I ⊆ Q)
    (hdis : Disjoint (F false '' I) (F true '' I))
    (hFpos : ∀ i t, t ∈ I → (0 ≤ f (F i t) ↔ 0 ≤ t))
    (hFneg : ∀ i t, t ∈ I → (f (F i t) ≤ 0 ↔ t ≤ 0)) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.IsFinitePL ∧
      (∀ x : B, (H ⟨((x : E), 0), x.property, by norm_num⟩ : E) = x) ∧
      (∀ i (t : I), (H ⟨(a i, (t : ℝ)), by
        refine ⟨hB.1 ?_, t.property⟩
        cases i <;> simp⟩ : E) = F i t) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)), (H x : E) ∈ Q ↔
        (x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨
          (x : E × ℝ).2 ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)), 0 ≤ f (H x) ↔ 0 ≤ (x : E × ℝ).2) ∧
      ∀ x : (B ×ˢ I : Set (E × ℝ)), f (H x) ≤ 0 ↔ (x : E × ℝ).2 ≤ 0 := by
  let Nm := N ∩ {x | f x ≤ 0}
  let Np := N ∩ {x | 0 ≤ f x}
  let Qm := Q ∩ {x | f x ≤ 0}
  let Qp := Q ∩ {x | 0 ≤ f x}
  have hBN : B ⊆ N := fun _ hx => (hzero.symm.subset hx).1
  have hBzero : ∀ x ∈ B, f x = 0 := fun _ hx => (hzero.symm.subset hx).2
  have hBQ : B ∩ Q = {a false, a true} := by
    apply Subset.antisymm
    · exact fun x hx => hqzero.subset ⟨hx.2, hBzero x hx.1⟩
    · intro x hx
      have hz := hqzero.symm.subset hx
      exact ⟨hzero.subset ⟨hN.1 hz.1, hz.2⟩, hz.1⟩
  have hm : ∃ x ∈ Q, f x < 0 := by
    refine ⟨F false (-1), hFQ false ⟨-1, by norm_num, rfl⟩, ?_⟩
    exact lt_of_not_ge (fun h => by
      have := (hFpos false (-1) (by norm_num)).mp h
      norm_num at this)
  have hp : ∃ x ∈ Q, 0 < f x := by
    refine ⟨F false 1, hFQ false ⟨1, by norm_num, rfl⟩, ?_⟩
    exact lt_of_not_ge (fun h => by
      have := (hFneg false 1 (by norm_num)).mp h
      norm_num at this)
  have hcuts := hN.signed_halves_of_zero_arc f hf hB ha hzero hqzero hm hp
  obtain ⟨U, V, hU, hV, hUV, _⟩ := hN.exists_boundary_arcs
    (hqzero.symm.subset (Or.inl rfl)).1 (hqzero.symm.subset (Or.inr rfl)).1 ha
  have hrims := isFinitePLBallPair_signed_halves_of_arcs hU hV hUV f
    (hf.mono hN.1) hqzero hm hp
  have hBm : B ∩ Qm = {a false, a true} := by
    ext x
    constructor
    · exact fun hx => hBQ.subset ⟨hx.1, hx.2.1⟩
    · intro hx
      have h := hBQ.symm.subset hx
      exact ⟨h.1, h.2, (hBzero x h.1).le⟩
  have hBp : B ∩ Qp = {a false, a true} := by
    ext x
    constructor
    · exact fun hx => hBQ.subset ⟨hx.1, hx.2.1⟩
    · intro hx
      have h := hBQ.symm.subset hx
      exact ⟨h.1, h.2, (hBzero x h.1).ge⟩
  have hI := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  have hIplus : I+ ⊆ I := fun _ hx => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
  have hFp (i : Bool) : FinitePiecewiseAffineOn (F i) I+ := by
    rw [← hKI]
    exact (hF i).restrict K hK (hKI.subset.trans hIplus)
  let r : ℝ →ᴬ[ℝ] ℝ := -(ContinuousAffineMap.id ℝ ℝ)
  have hr : FinitePiecewiseAffineOn r I+ := ⟨K, hK, hKI, K.affineOnFaces_affine r⟩
  have hrI : MapsTo r I+ I := by
    intro t ht
    change -t ∈ I
    constructor <;> linarith [ht.1, ht.2]
  let Fm : Bool → ℝ → E := fun i t => F i (-t)
  have hFm (i : Bool) : FinitePiecewiseAffineOn (Fm i) I+ := (hF i).comp hr hrI
  have him (i : Bool) : InjOn (Fm i) I+ := by
    intro x hx y hy hxy
    exact neg_injective (hi i (hrI hx) (hrI hy) hxy)
  have hFpm (i : Bool) : F i '' I+ ⊆ Qp := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hFQ i ⟨t, hIplus ht, rfl⟩, (hFpos i t (hIplus ht)).mpr ht.1⟩
  have hFmm (i : Bool) : Fm i '' I+ ⊆ Qm := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hFQ i ⟨-t, hrI ht, rfl⟩,
      (hFneg i (-t) (hrI ht)).mpr (neg_nonpos.mpr ht.1)⟩
  have hFmsub (i : Bool) : Fm i '' I+ ⊆ F i '' I := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, hrI ht, rfl⟩
  have hNmp : IsFinitePLBallPair (ℝ × ℝ) Nm (B ∪ Qm) := by
    simpa only [union_comm] using hcuts.1
  obtain ⟨P, hP, hP0, hPF, hPQ, hPB⟩ := exists_interval_half_product a hB ha
    hcuts.2 hrims.2 hBp (show (0 : ℝ) < 1 by norm_num) F hFp
    (fun i => (hi i).mono hIplus) hFa hFpm
    (hdis.mono (image_mono hIplus) (image_mono hIplus))
  obtain ⟨M, hM, hM0, hMF, hMQ, hMB⟩ := exists_interval_half_product a hB ha
    hNmp hrims.1 hBm (show (0 : ℝ) < 1 by norm_num) Fm hFm him
    (by intro i; simpa only [Fm, neg_zero] using hFa i) hFmm
    (hdis.mono (hFmsub false) (hFmsub true))
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hnegball := hB.prod (isFinitePLBallPair_Icc (show (-1 : ℝ) < 0 by norm_num))
  have hncopy := hnegball
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := hncopy
  have hj : FinitePiecewiseAffineOn j (B ×ˢ I-) :=
    ⟨L, hL, hLs, L.affineOnFaces_affine j⟩
  have hji : InjOn j (B ×ˢ I-) := by
    intro x _ y _ h
    change (x.1, -x.2) = (y.1, -y.2) at h
    have hfirst := congrArg (fun z : E × ℝ => z.1) h
    have hsecond := congrArg (fun z : E × ℝ => z.2) h
    apply Prod.ext
    · exact hfirst
    · exact neg_injective hsecond
  have hjimage : j '' (B ×ˢ I-) = B ×ˢ I+ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ I+
      constructor <;> linarith [hy.2.1, hy.2.2]
    · rintro ⟨hx, ht⟩
      refine ⟨(x.1, -x.2), ⟨hx, ?_⟩, ?_⟩
      · constructor <;> linarith [ht.1, ht.2]
      · change (x.1, - -x.2) = x
        simp only [neg_neg, Prod.mk.eta]
  have hjex := hj.exists_homeomorph_image hji
  rw [hjimage] at hjex
  obtain ⟨J, hJ, hJval⟩ := hjex
  let M' := J.trans M
  have hM' : M'.IsFinitePL := hJ.trans hM
  have hM'0 (x : B) : (M' ⟨((x : E), 0), x.property, by norm_num⟩ : E) = x := by
    have heq : J ⟨((x : E), 0), x.property, by norm_num⟩ =
        ⟨((x : E), 0), x.property, by norm_num⟩ := by
      apply Subtype.ext
      rw [hJval]
      change ((x : E), -(0 : ℝ)) = ((x : E), 0)
      rw [neg_zero]
    change (M (J _) : E) = x
    rw [heq]
    exact hM0 x
  have hM'B (x : (B ×ˢ I- : Set (E × ℝ))) :
      (M' x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    change (M (J x) : E) ∈ B ↔ _
    rw [hMB, hJval]
    change -(x : E × ℝ).2 = 0 ↔ _
    exact neg_eq_zero
  have hM'Q (x : (B ×ˢ I- : Set (E × ℝ))) :
      (M' x : E) ∈ Qm ↔ (x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨
        (x : E × ℝ).2 = -1 := by
    change (M (J x) : E) ∈ Qm ↔ _
    rw [hMQ, hJval]
    change _ ∨ -(x : E × ℝ).2 = 1 ↔ _
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  have hoverlap (x : (B ×ˢ I- : Set (E × ℝ))) :
      (x : E × ℝ) ∈ B ×ˢ I+ ↔ (M' x : E) ∈ Np := by
    have hx0 : (x : E × ℝ) ∈ B ×ˢ I+ ↔ (x : E × ℝ).2 = 0 := by
      constructor
      · exact fun h => le_antisymm x.property.2.2 h.2.1
      · intro h
        exact ⟨x.property.1, by rw [h]; norm_num⟩
    rw [hx0, ← hM'B]
    constructor
    · exact fun h => ⟨hBN h, (hBzero _ h).ge⟩
    · exact fun h => hzero.subset ⟨h.1, le_antisymm (M' x).property.2 h.2⟩
  have hagree (x : E × ℝ) (hmx : x ∈ B ×ˢ I-) (hpx : x ∈ B ×ˢ I+) :
      (M' ⟨x, hmx⟩ : E) = P ⟨x, hpx⟩ := by
    have ht : x.2 = 0 := le_antisymm hmx.2.2 hpx.2.1
    have hx : x = (x.1, 0) := Prod.ext rfl ht
    have hxM : (⟨x, hmx⟩ : (B ×ˢ I- : Set (E × ℝ))) =
        ⟨(x.1, 0), hmx.1, by norm_num⟩ := Subtype.ext hx
    have hxP : (⟨x, hpx⟩ : (B ×ˢ I+ : Set (E × ℝ))) =
        ⟨(x.1, 0), hpx.1, by norm_num⟩ := Subtype.ext hx
    rw [hxM, hxP]
    exact (hM'0 ⟨_, hmx.1⟩).trans (hP0 ⟨_, hpx.1⟩).symm
  obtain ⟨G, hG, hGM, hGP⟩ := Homeomorph.exists_union_finitePL M' P hM' hP hoverlap hagree
  have hsource : (B ×ˢ I-) ∪ (B ×ˢ I+) = B ×ˢ I := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
      · exact ⟨h.1, (by norm_num : (-1 : ℝ) ≤ 0).trans h.2.1, h.2.2⟩
    · intro h
      exact (le_total x.2 0).elim
        (fun ht => Or.inl ⟨h.1, h.2.1, ht⟩) (fun ht => Or.inr ⟨h.1, ht, h.2.2⟩)
  have htarget : Nm ∪ Np = N := by
    ext x
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      exact (le_total (f x) 0).elim (fun ht => Or.inl ⟨h, ht⟩) (fun ht => Or.inr ⟨h, ht⟩)
  let H := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr htarget))
  have hH : H.IsFinitePL := hG.setCongr hsource htarget
  have hkeepM (x : (B ×ˢ I- : Set (E × ℝ))) :
      (H ⟨x, hsource.subset (Or.inl x.property)⟩ : E) = M' x := hGM x
  have hkeepP (x : (B ×ˢ I+ : Set (E × ℝ))) :
      (H ⟨x, hsource.subset (Or.inr x.property)⟩ : E) = P x := hGP x
  have hMmem := H.mem_subset_iff_of_extension M'
    (fun _ hx => hsource.subset (Or.inl hx)) inter_subset_left
    (fun x => Subtype.ext (hkeepM x))
  have hPmem := H.mem_subset_iff_of_extension P
    (fun _ hx => hsource.subset (Or.inr hx)) inter_subset_left
    (fun x => Subtype.ext (hkeepP x))
  refine ⟨H, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hkeepP ⟨((x : E), 0), x.property, by norm_num⟩).trans (hP0 x)
  · intro i t
    have hai : a i ∈ B := by apply hB.1; cases i <;> simp
    by_cases ht : 0 ≤ (t : ℝ)
    · exact (hkeepP ⟨(a i, (t : ℝ)), hai, ht, t.property.2⟩).trans
        (hPF i ⟨t, ht, t.property.2⟩)
    · have ht' : (t : ℝ) ≤ 0 := (lt_of_not_ge ht).le
      have hneg : -(t : ℝ) ∈ I+ := ⟨neg_nonneg.mpr ht', by linarith [t.property.1]⟩
      have hJt : J ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩ =
          ⟨(a i, -(t : ℝ)), hai, hneg⟩ := Subtype.ext (hJval _)
      have hmval : (M' ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩ : E) = F i t := by
        change (M (J ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩) : E) = F i t
        rw [hJt]
        simpa only [Fm, neg_neg] using hMF i ⟨-(t : ℝ), hneg⟩
      exact (hkeepM ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩).trans hmval
  · intro x
    by_cases ht : 0 ≤ (x : E × ℝ).2
    · let xp : (B ×ˢ I+ : Set (E × ℝ)) := ⟨x, x.property.1, ht, x.property.2.2⟩
      rw [hkeepP xp]
      have hmem : (P xp : E) ∈ Q ↔ (P xp : E) ∈ Qp :=
        ⟨fun h => ⟨h, (P xp).property.2⟩, And.left⟩
      rw [hmem, hPQ]
      change ((x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨ (x : E × ℝ).2 = 1) ↔ _ ∨
        (x : E × ℝ).2 = -1 ∨ (x : E × ℝ).2 = 1
      have hn : (x : E × ℝ).2 ≠ -1 := by linarith
      simp only [hn, false_or]
    · have ht' : (x : E × ℝ).2 ≤ 0 := (lt_of_not_ge ht).le
      let xm : (B ×ˢ I- : Set (E × ℝ)) := ⟨x, x.property.1, x.property.2.1, ht'⟩
      rw [hkeepM xm]
      have hmem : (M' xm : E) ∈ Q ↔ (M' xm : E) ∈ Qm :=
        ⟨fun h => ⟨h, (M' xm).property.2⟩, And.left⟩
      rw [hmem, hM'Q]
      change ((x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨ (x : E × ℝ).2 = -1) ↔ _ ∨
        (x : E × ℝ).2 = -1 ∨ (x : E × ℝ).2 = 1
      have hn : (x : E × ℝ).2 ≠ 1 := by linarith
      simp only [hn, or_false]
  · intro x
    have h := hPmem x
    change ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 ∈ I+) ↔
      ((H x : E) ∈ N ∧ 0 ≤ f (H x)) at h
    simpa only [mem_Icc, x.property.1, x.property.2.2, (H x).property,
      true_and, and_true] using h.symm
  · intro x
    have h := hMmem x
    change ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 ∈ I-) ↔
      ((H x : E) ∈ N ∧ f (H x) ≤ 0) at h
    simpa only [mem_Icc, x.property.1, x.property.2.1, (H x).property,
      true_and] using h.symm

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalFrontierProductConstruction
section
/-!
# Construct the original frontier product from the same lower family

The actual two boundary-edge labels give complete prescribed fibers.
Their full images are disjoint by the checked lower-family overlap
equations, and the signed interval extension retains both in full.
See Hudson1969, pp.15--19,58--63 and rigidity030.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

/-- Construct the complete old-frontier product from the once-chosen
original lower family, preserving every full incident edge fiber.
See rigidity030, sections1--5. -/
theorem OriginalLowerProducts.exists_frontier_vertex_product (P : OriginalLowerProducts T)
    (p : (T.marked 2).vertices)
    (hpfront : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    Nonempty (OriginalFrontierProduct P p) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let A := T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space
  let F := (T.vertexBlock p).space ∩ (T.marked 1).space
  let Q := F ∩ ((T.vertexBlock p).link p).space
  obtain ⟨a, ha, hA, hf, hzero, hqzero⟩ := T.frontier_vertex_zero_data p hpfront
  have haA (i : Bool) : a i ∈ A := by
    apply hA.1
    cases i <;> simp
  have haQ (i : Bool) : a i ∈ Q := by
    apply (hqzero.symm.subset ?_).1
    cases i <;> simp
  have hsel (i : Bool) : ∃ s : Finset (T.index → ℝ × V3),
      s ∈ (T.marked 2).faces ∧ s ∈ (T.marked 1).faces ∧
      (p : T.index → ℝ × V3) ∈ s ∧ s.card = 2 ∧ s.centroid ℝ id = a i :=
    (T.mem_boundary_vertex_base_endpoints_iff p hpfront (a i)).mp
      ⟨haA i, (haQ i).2⟩
  choose s hsD hsF hps hsc hsa using hsel
  have hscle (i : Bool) : 2 ≤ (s i).card := by rw [hsc i]
  have haBase (i : Bool) : a i ∈ T.diskDualBase (s i) := by
    rw [← hsa i]
    have hxD : (s i).centroid ℝ id ∈ (T.marked 2).space :=
      (T.marked 2).convexHull_subset_space (hsD i)
        ((s i).centroid_mem_convexHull ((T.marked 2).nonempty_of_mem_faces (hsD i)))
    exact ⟨⟨(T.ambient.barycentricDualBlock (s i)).vertices_subset_space
      (T.ambient.faceCentroid_mem_barycentricDualBlock_vertices (T.marked_le 2 (hsD i))),
      T.disk_space_subset_region hxD⟩, hxD⟩
  let fiber : Bool → ℝ → (T.index → ℝ × V3) := fun i t => P.map (s i) (a i, t)
  have hI := isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  have hfiber (i : Bool) : FinitePiecewiseAffineOn (fiber i) I := by
    let f : ℝ →ᴬ[ℝ] (T.index → ℝ × V3) × ℝ :=
      (ContinuousAffineMap.const ℝ ℝ (a i)).prod (ContinuousAffineMap.id ℝ ℝ)
    have hfpl : FinitePiecewiseAffineOn f I := ⟨K, hK, hKI, K.affineOnFaces_affine f⟩
    exact (P.piecewiseAffine (s i) (hsD i) (hscle i)).comp hfpl
      (fun _ ht => ⟨haBase i, ht⟩)
  have hfi (i : Bool) : InjOn (fiber i) I := by
    intro x hx y hy he
    exact congrArg Prod.snd
      (P.injective (s i) (hsD i) (hscle i) ⟨haBase i, hx⟩ ⟨haBase i, hy⟩ he)
  have hfa (i : Bool) : fiber i 0 = a i :=
    P.central (s i) (hsD i) (hscle i) (a i) (haBase i)
  have hfimage (i : Bool) : fiber i '' I = T.dualRegion (s i) ∩ (T.marked 1).space := by
    change (fun t => P.map (s i) (a i, t)) '' I = _
    rw [← hsa i]
    exact P.boundary_image (s i) (hsD i) (hsc i) (hsF i)
  have hfQ (i : Bool) : fiber i '' I ⊆ Q := by
    intro x hx
    have hxR := (hfimage i).subset hx
    have hxlink := T.edge_dual_subset_vertex_link p (hsD i) (hsc i) (hps i) hxR.1.1
    have hxN : x ∈ (T.vertexBlock p).space :=
      SimplicialComplex.space_subset_of_le
        (show (T.vertexBlock p).link p ≤ T.vertexBlock p from fun _ ht => ht.1) hxlink
    exact ⟨⟨hxN, hxR.2⟩, hxlink⟩
  have hdis : Disjoint (fiber false '' I) (fiber true '' I) := by
    apply disjoint_left.mpr
    rintro y ⟨t, ht, hty⟩ ⟨u, hu, huy⟩
    have hy0 : y ∈ T.dualRegion (s false) :=
      (P.image_eq _ (hsD false) (hscle false)).subset
        ⟨(a false, t), ⟨haBase false, ht⟩, hty⟩
    have hy1 : y ∈ T.dualRegion (s true) :=
      (P.image_eq _ (hsD true) (hscle true)).subset
        ⟨(a true, u), ⟨haBase true, hu⟩, huy⟩
    obtain ⟨x, hx, hxy⟩ :=
      (P.overlap_image _ (hsD false) (hscle false) _ (hsD true) (hscle true)).symm.subset
        ⟨hy0, hy1⟩
    have hx0 : x = (a false, t) :=
      P.injective _ (hsD false) (hscle false) ⟨hx.1.1, hx.2⟩ ⟨haBase false, ht⟩
        (hxy.trans hty.symm)
    have hx1 : x = (a true, u) :=
      P.injective _ (hsD true) (hscle true) ⟨hx.1.2, hx.2⟩ ⟨haBase true, hu⟩
        ((P.agrees _ (hsD false) (hscle false) _ (hsD true) (hscle true) x hx).symm.trans
          (hxy.trans huy.symm))
    exact ha (congrArg Prod.fst (hx0.symm.trans hx1))
  have hfpos (i : Bool) (t : ℝ) (ht : t ∈ I) :
      0 ≤ T.height p (fiber i t) ↔ 0 ≤ t :=
    P.positive _ (hsD i) (hscle i) p (hps i) (a i, t) ⟨haBase i, ht⟩
  have hfneg (i : Bool) (t : ℝ) (ht : t ∈ I) :
      T.height p (fiber i t) ≤ 0 ↔ t ≤ 0 :=
    P.negative _ (hsD i) (hscle i) p (hps i) (a i, t) ⟨haBase i, ht⟩
  obtain ⟨H, hH, hH0, hHF, hHQ, hHP, hHM⟩ :=
    HamiltonIndexOne.exists_signed_interval_product a
      (T.frontier_vertex_ballPair p hpfront) hA ha (T.height p) hf hzero hqzero
      fiber hfiber hfi hfa hfQ hdis hfpos hfneg
  obtain ⟨g, hg, hgH⟩ := hH
  have hAend (x : T.index → ℝ × V3) (hx : x ∈ A) :
      x ∈ ((T.vertexBlock p).link p).space ↔ x ∈ ({a false, a true} : Set (T.index → ℝ × V3)) := by
    have hz := hzero.symm.subset hx
    constructor
    · exact fun hl => hqzero.subset ⟨⟨hz.1, hl⟩, hz.2⟩
    · exact fun he => (hqzero.symm.subset he).1.2
  refine ⟨{
    map := g
    piecewiseAffine := hg
    injective := ?_
    image_eq := ?_
    central := ?_
    rim := ?_
    positive := ?_
    negative := ?_
    keep_edge := ?_ }⟩
  · intro x hx y hy he
    have heH : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hgH ⟨x, hx⟩).trans (he.trans (hgH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective heH)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hgH ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hgH, H.apply_symm_apply]
  · intro x hx
    exact (hgH ⟨(x, 0), hx, by norm_num⟩).symm.trans (hH0 ⟨x, hx⟩)
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    have hmem : (H ⟨x, hx⟩ : T.index → ℝ × V3) ∈ ((T.vertexBlock p).link p).space ↔
        (H ⟨x, hx⟩ : T.index → ℝ × V3) ∈ Q :=
      (and_iff_right (H ⟨x, hx⟩).property).symm
    exact hmem.trans ((hHQ ⟨x, hx⟩).trans (or_congr (hAend x.1 hx.1).symm Iff.rfl))
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    exact hHP ⟨x, hx⟩
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    exact hHM ⟨x, hx⟩
  · intro t htD htF hpt htc v hv
    have hend := (T.mem_boundary_vertex_base_endpoints_iff p hpfront
      (t.centroid ℝ id)).mpr ⟨t, htD, htF, hpt, htc, rfl⟩
    have he := (hAend _ hend.1).mp hend.2
    have hkeep (i : Bool) (hi : t.centroid ℝ id = a i) :
        g (t.centroid ℝ id, v) = P.map t (t.centroid ℝ id, v) := by
      have hts : t = s i := by
        have h : (⟨t, T.marked_le 2 htD⟩ : T.ambient.faces) =
            ⟨s i, T.marked_le 2 (hsD i)⟩ := T.ambient.faceCentroid_injective
          (show (t.centroid ℝ id) = (s i).centroid ℝ id from hi.trans (hsa i).symm)
        exact congrArg Subtype.val h
      rw [hi, ← hgH ⟨(a i, v), haA i, hv⟩]
      exact (hHF i ⟨v, hv⟩).trans (by change P.map (s i) _ = P.map t _; rw [hts])
    rcases he with he | he
    · exact hkeep false he
    · exact hkeep true he

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coverings.OriginalVertexRimCover
section
/-!
# The full original incident-edge cover of a vertex base rim

A least original coface in each whole barycentric chain supplies an
actual incident disk edge. Its complete geometric face lies in that
edge dual. See Hudson1969, pp.8--9,58--63 and rigidity031, section1.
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
/-- The entire original outer base rim is the exact union of bases
of the actual incident disk edges. See rigidity031, section1. -/
theorem vertex_outer_base_eq_iUnion_edges (p : (T.marked 2).vertices) :
    T.diskDualBase {(p : T.index → ℝ × V3)} ∩ ((T.vertexBlock p).link p).space =
      ⋃ s ∈ (T.marked 2).faces, ⋃ (_ : s.card = 2),
        ⋃ (_ : (p : T.index → ℝ × V3) ∈ s), T.diskDualBase s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let N := T.vertexBlock p
  let L := (T.marked 2).barycentricDualBlock {(p : T.index → ℝ × V3)}
  have hLN : L ≤ N := T.ambient.barycentricDualBlock_mono_of_subcomplex
    (T.marked 2) (T.marked_le 2) {(p : T.index → ℝ × V3)}
  have hstar : L.closedStar p = L := by
    simpa only [L, Finset.centroid_singleton, id_eq] using
      (T.marked 2).barycentricDualBlock_closedStar_faceCentroid p.property
  have hlink : (L.link p).space = L.space ∩ (N.link p).space :=
    N.link_space_eq_inter_of_closedStar_eq L hLN p hstar
  have hbase : T.diskDualBase {(p : T.index → ℝ × V3)} = L.space :=
    T.dualRegion_inter_disk {(p : T.index → ℝ × V3)}
  ext x
  constructor
  · intro hx
    have hxL : x ∈ (L.link p).space := hlink.symm.subset ⟨hbase.subset hx.1, hx.2⟩
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hxL
    obtain ⟨a, ha, hfaces, hchain, hfa⟩ :=
      ((T.marked 2).barycentricSubdivision_faces_of_face_chains f).mp hf.1.1
    have hdata (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) :
        (p : T.index → ℝ × V3) ∈ u ∧ u ≠ {(p : T.index → ℝ × V3)} := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : (T.marked 2).faces) = ⟨u, hfaces u hu⟩ :=
        (T.marked 2).faceCentroid_injective hvu
      have hvu' : v = u := congrArg Subtype.val he
      refine ⟨hvu' ▸ hpv (Finset.mem_singleton_self _), ?_⟩
      intro hueq
      apply hf.2.1
      simpa only [hueq, Finset.centroid_singleton, id_eq] using hcu
    obtain ⟨v, hv, hminimal⟩ := a.exists_min_image Finset.card ha
    have hleast (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) : v ⊆ u := by
      rcases hchain v hv u hu with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hminimal u hu)).symm.subset
    have hnot : ¬ v ⊆ {(p : T.index → ℝ × V3)} := fun h => (hdata v hv).2
      (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (hdata v hv).1))
    obtain ⟨q, hqv, hqnot⟩ := Finset.not_subset.mp hnot
    have hqp : q ≠ (p : T.index → ℝ × V3) := by
      simpa only [Finset.mem_singleton] using hqnot
    let s : Finset (T.index → ℝ × V3) := {(p : T.index → ℝ × V3), q}
    have hps : (p : T.index → ℝ × V3) ∈ s := Finset.mem_insert_self _ _
    have hsv : s ⊆ v := Finset.insert_subset_iff.mpr
      ⟨(hdata v hv).1, Finset.singleton_subset_iff.mpr hqv⟩
    have hs : s ∈ (T.marked 2).faces :=
      (T.marked 2).down_closed (hfaces v hv) hsv ⟨p, hps⟩
    have hcard : s.card = 2 := by simp only [s, Finset.card_pair (Ne.symm hqp)]
    have hfedge : f ∈ ((T.marked 2).barycentricDualBlock s).faces := by
      refine ⟨hf.1.1, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact ⟨u, hfaces u hu, hsv.trans (hleast u hu), huy⟩
    have hxbase : x ∈ T.diskDualBase s :=
      (T.dualRegion_inter_disk s).symm.subset
        (((T.marked 2).barycentricDualBlock s).convexHull_subset_space hfedge hxf)
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨hcard, hps, hxbase⟩⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hcard, hps, hx⟩ := mem_iUnion₂.mp hx
    have hxN : x ∈ N.space := SimplicialComplex.space_subset_of_le
      (T.ambient.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hps)) hx.1.1
    exact ⟨(T.vertex_base_eq_inter p).symm.subset ⟨hxN, hx.2⟩,
      T.edge_dual_subset_vertex_link p hs hcard hps hx.1.1⟩

open Classical in
/-- The whole base rim includes every incident edge base and the
entire old-frontier base contact. See rigidity031, section1. -/
theorem vertex_base_rim_eq_edges_union_frontier (p : (T.marked 2).vertices) :
    T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space =
      (⋃ s ∈ (T.marked 2).faces, ⋃ (_ : s.card = 2),
        ⋃ (_ : (p : T.index → ℝ × V3) ∈ s), T.diskDualBase s) ∪
          (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) := by
  rw [T.vertex_base_rim_eq, T.vertex_outer_base_eq_iUnion_edges]

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Regions.OriginalVertexFrontierContact
section
/-!
# Entire original frontier contacts of vertex and lower-face bases

Literal dual/subcomplex intersection identities exclude all contact
for a missing old-boundary face. No interior in the graph ambient
is used. See Hudson1969, pp.8--9 and rigidity031, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- A nonboundary disk face has no whole-base old-frontier contact.
The actual rim dual is empty because its label is not a rim face.
See rigidity031, section2. -/
theorem nonboundary_base_contact_empty {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hsF : s ∉ (T.marked 1).faces) :
    T.diskDualBase s ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  let : Fintype (T.marked 3).faces := (T.marked_finite 3).fintype
  have hnot : s ∉ (T.marked 3).faces := fun h => hsF (T.rim_le_boundary h)
  change (T.dualRegion s ∩ (T.marked 2).space) ∩ (T.marked 1).space = ∅
  rw [T.dualRegion_inter_disk, T.disk_dual_inter_boundary]
  exact (T.marked 3).barycentricDualBlock_space_eq_empty_of_not_face
    ((T.marked 2).nonempty_of_mem_faces hs) hnot

open Classical in
/-- Contact of any point of the whole vertex dual with the actual
old-boundary mark forces its original vertex into that mark.
See rigidity031, section2. -/
theorem vertex_mem_boundary_of_dual_contact (p : (T.marked 2).vertices)
    {x : T.index → ℝ × V3} (hxN : x ∈ (T.vertexBlock p).space)
    (hxF : x ∈ (T.marked 1).space) : (p : T.index → ℝ × V3) ∈ (T.marked 1).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  by_contra hn
  have hnot : {(p : T.index → ℝ × V3)} ∉ (T.marked 1).faces :=
    fun h => hn ((T.marked 1).vertices_subset_space h)
  have he : (T.vertexBlock p).space ∩ (T.marked 1).space = ∅ := by
    rw [show (T.vertexBlock p).space =
      (T.ambient.barycentricDualBlock {(p : T.index → ℝ × V3)}).space from rfl,
      T.ambient.barycentricDualBlock_space_inter_subcomplex
        (T.marked 1) (T.marked_le 1)]
    exact (T.marked 1).barycentricDualBlock_space_eq_empty_of_not_face
      (Finset.singleton_nonempty _) hnot
  exact he.subset ⟨hxN, hxF⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexBandGluing
section
/-!
# Paste the complete original vertex band with every prescribed fiber

The same lower family and whole original frontier product agree on
their full overlaps. Exact shared-image and properness equations prove
injectivity across all pieces. See Hudson1969, pp.15--19,58--63 and031.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

/-- Construct the complete original base-rim band from one actual
lower family. Every higher-face product and the entire old-frontier
contact are retained pointwise. See rigidity031, sections3--5. -/
theorem OriginalLowerProducts.exists_vertex_band (P : OriginalLowerProducts T)
    (p : (T.marked 2).vertices) : Nonempty (OriginalVertexBand P p) := by
  classical
  let E := T.index → ℝ × V3
  let q := T.dualRegionRim {(p : E)} ∩ (T.marked 2).space
  let Q := T.dualRegionRim {(p : E)}
  let A := T.diskDualBase {(p : E)} ∩ (T.marked 1).space
  let J := {s : Finset E // s ∈ (T.marked 2).faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}
  have hJset : {s : Finset E | s ∈ (T.marked 2).faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}.Finite :=
    (T.marked_finite 2).subset (fun _ hs => hs.1)
  let : Finite J := hJset.to_subtype
  let K := J ⊕ PLift ((p : E) ∈ (T.marked 1).space)
  let G : ((p : E) ∈ (T.marked 1).space) → OriginalFrontierProduct P p :=
    fun hp => Classical.choice (P.exists_frontier_vertex_product p hp)
  let S : K → Set E := fun i => match i with
    | .inl s => T.diskDualBase s
    | .inr _ => A
  let f : K → E × ℝ → E := fun i => match i with
    | .inl s => P.map s
    | .inr h => (G h.down).map
  have hqB : q ⊆ T.diskDualBase {(p : E)} := (T.vertex_base_ballPair p).1
  have hAQ : A ⊆ q := by
    change A ⊆ T.dualRegionRim {(p : E)} ∩ (T.marked 2).space
    rw [T.vertex_base_rim_eq]
    exact subset_union_right
  have hstrict (s : J) : {(p : E)} ⊂ (s : Finset E) := by
    apply (Finset.singleton_subset_iff.mpr s.property.2.2).ssubset_of_ne
    intro he
    have hc := s.property.2.1
    rw [← he, Finset.card_singleton] at hc
    omega
  have htarget (s : J) : T.dualRegion s ⊆ Q :=
    T.dualRegion_subset_rim_of_ssubset p.property (hstrict s)
  have hSq (i : K) : S i ⊆ q := by
    rcases i with s | h
    · exact fun _ hx => ⟨htarget s hx.1, hx.2⟩
    · exact hAQ
  have hfrontp {x : E} (hxN : x ∈ (T.vertexBlock p).space)
      (hxF : x ∈ (T.marked 1).space) : (p : E) ∈ (T.marked 1).space :=
    T.vertex_mem_boundary_of_dual_contact p hxN hxF
  have hcover : (⋃ i : K, S i) = q := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hSq i hi
    · intro x hx
      rw [show q = T.dualRegionRim {(p : E)} ∩ (T.marked 2).space from rfl,
        T.vertex_base_rim_eq_edges_union_frontier] at hx
      rcases hx with hx | hx
      · simp only [mem_iUnion] at hx
        obtain ⟨s, hs, hc, hp, hx⟩ := hx
        exact mem_iUnion.mpr ⟨Sum.inl ⟨s, hs, by omega, hp⟩, hx⟩
      · have hp := hfrontp ((T.vertex_base_eq_inter p).subset hx.1).1 hx.2
        exact mem_iUnion.mpr ⟨Sum.inr ⟨hp⟩, hx⟩
  have hcoverI : (⋃ i : K, S i ×ˢ I) = q ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hcover.subset (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  have hfaceFront (s : J) {x : E} (hx : x ∈ T.diskDualBase s)
      (hxF : x ∈ (T.marked 1).space) :
      (s : Finset E) ∈ (T.marked 1).faces ∧ (s : Finset E).card = 2 ∧
        x = (s : Finset E).centroid ℝ id := by
    have hsF : (s : Finset E) ∈ (T.marked 1).faces := by
      by_contra hn
      exact (T.nonboundary_base_contact_empty s.property.1 hn).subset ⟨hx, hxF⟩
    have hle := T.disk_face_card_le s.property.1
    have hlo := s.property.2.1
    have hne : (s : Finset E).card ≠ 3 :=
      fun hc => T.disk_triangle_not_boundary s.property.1 hc hsF
    have hc : (s : Finset E).card = 2 := by omega
    exact ⟨hsF, hc, (T.boundary_edge_base_contact s.property.1 hc hsF).subset ⟨hx, hxF⟩⟩
  have hcrossAgree (s : J) (h : PLift ((p : E) ∈ (T.marked 1).space))
      (x : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : x ∈ S (.inr h) ×ˢ I) :
      f (.inl s) x = f (.inr h) x := by
    obtain ⟨hsF, hc, hcenter⟩ := hfaceFront s hx.1 hy.1.2
    have he : x = ((s : Finset E).centroid ℝ id, x.2) := Prod.ext hcenter rfl
    change P.map s x = (G h.down).map x
    rw [he]
    exact ((G h.down).keep_edge s s.property.1 hsF s.property.2.2 hc x.2 hx.2).symm
  have hagree (i j : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) (hy : x ∈ S j ×ˢ I) :
      f i x = f j x := by
    rcases i with s | h <;> rcases j with t | k
    · exact P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1
        x ⟨⟨hx.1, hy.1⟩, hx.2⟩
    · exact hcrossAgree s k x hx hy
    · exact (hcrossAgree t h x hy hx).symm
    · rfl
  have hlocalPL (i : K) : FinitePiecewiseAffineOn (f i) (S i ×ˢ I) := by
    rcases i with s | h
    · exact P.piecewiseAffine s s.property.1 s.property.2.1
    · exact (G h.down).piecewiseAffine
  have hlocalInside (i : K) : MapsTo (f i) (S i ×ˢ I) Q := by
    rcases i with s | h
    · intro x hx
      exact htarget s ((P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩)
    · intro x hx
      have hF := (G h.down).image_eq.subset ⟨x, hx, rfl⟩
      exact Or.inr hF
  have hlocalCentral (i : K) (x : E) (hx : x ∈ S i) : f i (x, 0) = x := by
    rcases i with s | h
    · exact P.central s s.property.1 s.property.2.1 x hx
    · exact (G h.down).central x hx
  have hlocalPos (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      0 ≤ T.height p (f i x) ↔ 0 ≤ x.2 := by
    rcases i with s | h
    · exact P.positive s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).positive x hx
  have hlocalNeg (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      T.height p (f i x) ≤ 0 ↔ x.2 ≤ 0 := by
    rcases i with s | h
    · exact P.negative s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).negative x hx
  have hlocalProper (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      f i x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
    rcases i with s | h
    · exact P.proper s s.property.1 s.property.2.1 x hx
    · exact iff_of_true ((G h.down).image_eq.subset ⟨x, hx, rfl⟩).2 hx.1.2
  have hcrossInjective (s : J) (h : PLift ((p : E) ∈ (T.marked 1).space))
      (x y : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : y ∈ S (.inr h) ×ˢ I)
      (he : f (.inl s) x = f (.inr h) y) : x = y := by
    have hyF : f (.inr h) y ∈ (T.marked 1).space :=
      ((G h.down).image_eq.subset ⟨y, hy, rfl⟩).2
    have hxF : x.1 ∈ (T.marked 1).space := (hlocalProper (.inl s) x hx).mp (he.symm ▸ hyF)
    have hx' : x ∈ S (.inr h) ×ˢ I := ⟨⟨hqB (hSq (.inl s) hx.1), hxF⟩, hx.2⟩
    exact (G h.down).injective hx' hy ((hcrossAgree s h x hx hx').symm.trans he)
  have hlocalInjective (i j : K) (x y : E × ℝ)
      (hx : x ∈ S i ×ˢ I) (hy : y ∈ S j ×ˢ I) (he : f i x = f j y) : x = y := by
    rcases i with s | h <;> rcases j with t | k
    · change P.map s x = P.map t y at he
      have hy0 : P.map s x ∈ T.dualRegion s :=
        (P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩
      have hy1 : P.map s x ∈ T.dualRegion t := he.symm ▸
        (P.image_eq t t.property.1 t.property.2.1).subset ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzx⟩ :=
        (P.overlap_image s s.property.1 s.property.2.1
          t t.property.1 t.property.2.1).symm.subset ⟨hy0, hy1⟩
      have hzx' : z = x := P.injective s s.property.1 s.property.2.1
        ⟨hz.1.1, hz.2⟩ hx hzx
      subst z
      exact P.injective t t.property.1 t.property.2.1 ⟨hz.1.2, hz.2⟩ hy
        ((P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1 x hz).symm.trans he)
    · exact hcrossInjective s k x y hx hy he
    · exact (hcrossInjective t h y x hy hx he.symm).symm
    · exact (G h.down).injective hx hy he
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ i : K, S i ×ˢ I then
    f (mem_iUnion.mp hx).choose x else 0
  have hvalue (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) : g x = f i x := by
    have hu : x ∈ ⋃ i : K, S i ×ˢ I := mem_iUnion.mpr ⟨i, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact hagree _ i x (mem_iUnion.mp hu).choose_spec hx
  have hgPL : FinitePiecewiseAffineOn g (q ×ˢ I) := by
    rw [← hcoverI]
    exact FinitePiecewiseAffineOn.iUnion fun i =>
      (hlocalPL i).congr (fun x hx => (hvalue i x hx).symm)
  refine ⟨{
    map := g
    piecewiseAffine := hgPL
    injective := ?_
    inside := ?_
    central := ?_
    positive := ?_
    negative := ?_
    proper := ?_
    keep_face := ?_
    frontier_image_subset := ?_ }⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcoverI.symm.subset hy)
    exact hlocalInjective i k x y hi hk
      ((hvalue i x hi).symm.trans (he.trans (hvalue k y hk)))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    rw [hvalue i x hi]
    exact hlocalInside i hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    exact (hvalue i (x, 0) ⟨hi, by norm_num⟩).trans (hlocalCentral i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    rw [hvalue i x hi]
    exact hlocalPos i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    rw [hvalue i x hi]
    exact hlocalNeg i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcoverI.symm.subset hx)
    rw [hvalue i x hi]
    exact hlocalProper i x hi
  · intro s hs hc hp x hx
    exact hvalue (.inl ⟨s, hs, hc, hp⟩) x hx
  · intro x hx
    have hp := hfrontp hx.1 hx.2
    obtain ⟨y, hy, hyx⟩ := (G hp).image_eq.symm.subset hx
    exact ⟨y, ⟨hAQ hy.1, hy.2⟩, (hvalue (.inr ⟨hp⟩) y hy).trans hyx⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalBoundaryEdgeFiber
section
/-!
# The entire old-frontier fiber of each original boundary edge

The actual planar original frontier star orders both whole interval
endpoints by the same fixed weighted normal coordinate.
See Hudson1969, pp.15--19,58--63 and rigidity025, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The whole original boundary contact is one finite PL signed
fiber, with its original edge centroid and every incident vertex
label. No boundary interval supplier is consumed. See rigidity025. -/
theorem exists_boundary_edge_fiber
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) (hsB : s ∈ (T.marked 1).faces) :
    ∃ F : ℝ → (T.index → ℝ × V3), FinitePiecewiseAffineOn F I ∧ InjOn F I ∧
      F '' I = T.dualRegion s ∩ (T.marked 1).space ∧ F 0 = s.centroid ℝ id ∧
      (∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        0 ≤ T.height p (F r) ↔ 0 ≤ r) ∧
      ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        T.height p (F r) ≤ 0 ↔ r ≤ 0 := by
  classical
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).face_subset_vertices hs hp0⟩
  have hps : (p : T.index → ℝ × V3) ∈ s := hp0
  have hpfront : (T.inverse p : X) ∈ frontier R :=
    (T.inverse_mem_boundary_iff (T.ambient.subset_space (T.marked_le 1 hsB) hps)).mpr
      ((T.marked 1).subset_space hsB hps)
  obtain ⟨f, hf, hfi, _, hfval⟩ := T.exists_frontier_star_plane_chart p hpfront
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hpair, _⟩ :=
    T.exists_frontier_edge_dual_interval hs hsB hcard
  have hNF : T.dualRegion s ∩ (T.marked 1).space =
      ((T.marked 1).barycentricDualBlock s).space := T.dualRegion_inter_boundary s
  have hzero : (T.dualRegion s ∩ (T.marked 1).space) ∩
      {x | T.height p x = 0} = {s.centroid ℝ id} := by
    rw [← T.boundary_edge_base_contact hs hcard hsB]
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1.1, (T.height_eq_zero_iff_on_dualRegion p hps hx.1.1).mp hx.2⟩,
        hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1.1, hx.2⟩,
        (T.height_eq_zero_iff_on_dualRegion p hps hx.1.1).mpr hx.1.2⟩
  let ell : P2 →ₗ[ℝ] ℝ := T.weight (T.chart_index p) • LinearMap.snd ℝ ℝ ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : P2 →ₗ[ℝ] ℝ => m (0, 1)) he
    apply T.weight_nonzero (T.chart_index p)
    change T.weight (T.chart_index p) * 1 = 0 at hz
    simpa only [mul_one] using hz
  have heval (x : T.index → ℝ × V3) : ell (f x) = T.height p x := by
    rw [hfval]
    rfl
  have hstar {v : Finset (T.index → ℝ × V3)} (hv : v ∈ (T.marked 1).faces)
      (hsv : s ⊆ v) : v ∈ ((T.marked 1).closedStar p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have hvertexzero : ∀ x ∈ s, ell (f x) = 0 := by
    intro x hx
    rw [heval]
    have hsstar : s ∈ (T.ambient.closedStar p).faces :=
      ⟨T.marked_le 2 hs,
        by simpa only [Finset.insert_eq_of_mem hps] using T.marked_le 2 hs⟩
    have hxD := (T.marked 2).subset_space hs hx
    exact (T.height_eq_zero_iff p ((T.ambient.closedStar p).subset_space hsstar hx)
      (T.disk_space_subset_region hxD)).mpr hxD
  have hsign := hf.opposite_centroid_signs hfi (hstar hsB Subset.rfl)
    (hstar ht hst) (hstar hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell hvertexzero
  change (ell (f (t.centroid ℝ id)) < 0 ∧ 0 < ell (f (u.centroid ℝ id))) ∨
    (0 < ell (f (t.centroid ℝ id)) ∧ ell (f (u.centroid ℝ id)) < 0) at hsign
  simp only [heval] at hsign
  obtain ⟨F, hF, hi, him, h0, _, hpos, hneg⟩ :=
    exists_finitePL_fiber_of_paired_ends (hNF.symm ▸ hpair) (T.height p)
      ((T.continuousOn_height_dualRegion p hps).mono inter_subset_left) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_⟩
  · intro q hqs r hr
    have hx : F r ∈ T.dualRegion s := (him.subset (mem_image_of_mem F hr)).1
    have heq := (T.dualRegion_halves_eq p q hs hps hqs).1
    have he : 0 ≤ T.height q (F r) ↔ 0 ≤ T.height p (F r) :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.dualRegion s := (him.subset (mem_image_of_mem F hr)).1
    have heq := (T.dualRegion_halves_eq p q hs hps hqs).2
    have he : T.height q (F r) ≤ 0 ↔ T.height p (F r) ≤ 0 :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalEdgeEndpoints
section
/-!
# Both complete prescribed endpoint fibers of every original disk edge

The exact original cofaces supply the already chosen triangle maps.
Boundary edges retain the entire original frontier fiber as well.
See Hudson1969, pp.58--63 and rigidity026, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

/-- Actual endpoint data produced from the original model and the
already constructed triangle family. Full maps are retained before
extension. See rigidity026, section1. -/
structure OriginalEdgeEndpoints (F : OriginalTriangleFibers T)
    (s : Finset (T.index → ℝ × V3)) where
  endpoint : Bool → (T.index → ℝ × V3)
  distinct : endpoint false ≠ endpoint true
  base : IsFinitePLBallPair ℝ (T.dualRegion s ∩ (T.marked 2).space)
    {endpoint false, endpoint true}
  base_rim : T.dualRegionRim s ∩ (T.marked 2).space = {endpoint false, endpoint true}
  fiber : Bool → ℝ → (T.index → ℝ × V3)
  piecewiseAffine : ∀ i, FinitePiecewiseAffineOn (fiber i) I
  injective : ∀ i, InjOn (fiber i) I
  central : ∀ i, fiber i 0 = endpoint i
  image_subset : ∀ i, fiber i '' I ⊆ T.dualRegionRim s
  disjoint : Disjoint (fiber false '' I) (fiber true '' I)
  positive : ∀ i, ∀ p : (T.marked 2).vertices,
    (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I, 0 ≤ T.height p (fiber i r) ↔ 0 ≤ r
  negative : ∀ i, ∀ p : (T.marked 2).vertices,
    (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I, T.height p (fiber i r) ≤ 0 ↔ r ≤ 0
  coface : ∀ t ∈ (T.marked 2).faces, t.card = 3 → s ⊆ t →
    ∃ i, endpoint i = t.centroid ℝ id ∧ EqOn (fiber i) (F.map t) I
  boundary : s ∈ (T.marked 1).faces → ∃ i, endpoint i = s.centroid ℝ id ∧
    fiber i '' I = T.dualRegion s ∩ (T.marked 1).space

private theorem original_edge_base_of_two_rim_marks
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) {x y : T.index → ℝ × V3} (hxy : x ≠ y)
    (hx : x ∈ T.dualRegionRim s ∩ (T.marked 2).space)
    (hy : y ∈ T.dualRegionRim s ∩ (T.marked 2).space) :
    IsFinitePLBallPair ℝ (T.dualRegion s ∩ (T.marked 2).space) {x, y} ∧
      T.dualRegionRim s ∩ (T.marked 2).space = {x, y} := by
  obtain ⟨a, z, _, hB, hQ⟩ := T.exists_edge_zero_arc hs hcard
  have hx' := hQ.subset hx
  have hy' := hQ.subset hy
  have he : ({x, y} : Set (T.index → ℝ × V3)) = {a, z} := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact False.elim (hxy rfl)
    · rfl
    · exact pair_comm _ _
    · exact False.elim (hxy rfl)
  exact ⟨he.symm ▸ hB, hQ.trans he.symm⟩

/-- The actual original edge incidence supplies both entire endpoint
maps, all triangle restrictions and the whole old-frontier fiber.
No incidence or disjointness supplier is used. See rigidity026. -/
theorem OriginalTriangleFibers.exists_edge_endpoints [T2Space X]
    (F : OriginalTriangleFibers T)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) : Nonempty (OriginalEdgeEndpoints F s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  have htri {t : Finset (T.index → ℝ × V3)} (_ht : t ∈ (T.marked 2).faces)
      (htc : t.card = 3) (hst : s ⊆ t) : T.dualRegion t ⊆ T.dualRegionRim s := by
    apply T.dualRegion_subset_rim_of_ssubset hs
    refine hst.ssubset_of_ne ?_
    intro he
    have hc := congrArg Finset.card he
    omega
  have hcenter {t : Finset (T.index → ℝ × V3)} (ht : t ∈ (T.marked 2).faces)
      (htc : t.card = 3) (hst : s ⊆ t) :
      t.centroid ℝ id ∈ T.dualRegionRim s ∩ (T.marked 2).space := by
    have hx := (T.triangle_base_eq_singleton ht htc).symm.subset
      (show t.centroid ℝ id ∈ ({t.centroid ℝ id} : Set (T.index → ℝ × V3)) from rfl)
    exact ⟨htri ht htc hst hx.1, hx.2⟩
  by_cases hsB : s ∈ (T.marked 1).faces
  · obtain ⟨t, ht, hst, htc, hunique⟩ := T.exists_rim_edge_triangle_coface hs hcard
      ((T.disk_face_mem_boundary_iff hs).mp hsB)
    obtain ⟨B, hB, hiB, himB, h0B, hposB, hnegB⟩ :=
      T.exists_boundary_edge_fiber hs hcard hsB
    have hcs : s.centroid ℝ id ∈
        (T.dualRegion s ∩ (T.marked 2).space) ∩ (T.marked 1).space :=
      (T.boundary_edge_base_contact hs hcard hsB).symm.subset rfl
    have hcsQ : s.centroid ℝ id ∈ T.dualRegionRim s ∩ (T.marked 2).space :=
      ⟨Or.inr ⟨hcs.1.1.1, hcs.2⟩, hcs.1.2⟩
    have hne : s.centroid ℝ id ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : (T.marked 2).faces) = ⟨t, ht⟩ :=
        (T.marked 2).faceCentroid_injective he
      have hc := congrArg (fun a : (T.marked 2).faces => a.val.card) heq
      change s.card = t.card at hc
      omega
    obtain ⟨hbase, hrim⟩ := original_edge_base_of_two_rim_marks hs hcard hne
      hcsQ (hcenter ht htc hst)
    let a : Bool → (T.index → ℝ × V3) :=
      fun i => if i then t.centroid ℝ id else s.centroid ℝ id
    let g : Bool → ℝ → (T.index → ℝ × V3) := fun i => if i then F.map t else B
    refine ⟨⟨a, hne, hbase, hrim, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact hB
      · exact F.piecewiseAffine t ht htc
    · intro i
      cases i
      · exact hiB
      · exact F.injective t ht htc
    · intro i
      cases i
      · exact h0B
      · exact F.central t ht htc
    · intro i
      cases i
      · intro x hx
        have hxB := himB.subset hx
        exact Or.inr ⟨hxB.1.1, hxB.2⟩
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
    · change Disjoint (B '' I) (F.map t '' I)
      rw [himB, F.image_eq t ht htc]
      exact disjoint_left.mpr (fun _ hx hy =>
        (T.triangle_dualRegion_inter_boundary ht htc).subset ⟨hy, hx.2⟩)
    · intro i p hp r hr
      cases i
      · exact hposB p hp r hr
      · exact F.positive t ht htc p (hst hp) r hr
    · intro i p hp r hr
      cases i
      · exact hnegB p hp r hr
      · exact F.negative t ht htc p (hst hp) r hr
    · intro u hu huc hsu
      have he := hunique u hu hsu huc
      subst u
      exact ⟨true, rfl, fun _ _ => rfl⟩
    · intro _
      exact ⟨false, rfl, himB⟩
  · have hsQ : s ∉ (T.marked 3).faces :=
      fun h => hsB ((T.disk_face_mem_boundary_iff hs).mpr h)
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hcofaces⟩ :=
      T.exists_interior_edge_triangle_cofaces hs hcard hsQ
    have hne : t.centroid ℝ id ≠ u.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 2).faces) = ⟨u, hu⟩ :=
        (T.marked 2).faceCentroid_injective he
      exact htu (congrArg Subtype.val heq)
    obtain ⟨hbase, hrim⟩ := original_edge_base_of_two_rim_marks hs hcard hne
      (hcenter ht htc hst) (hcenter hu huc hsu)
    have hnotface : t ∪ u ∉ (T.marked 2).faces := by
      intro hface
      have hbnd := T.disk_face_card_le hface
      have het : t = t ∪ u :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have heu : u = t ∪ u :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact htu (het.trans heu.symm)
    have hdis : Disjoint (T.dualRegion t) (T.dualRegion u) := by
      apply disjoint_iff_inter_eq_empty.mpr
      rw [T.dualRegion_inter]
      apply T.dualRegion_eq_empty_of_not_disk_face
        (((T.marked 2).nonempty_of_mem_faces ht).mono Finset.subset_union_left) ?_ hnotface
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (T.marked 2).face_subset_vertices ht hx
      · exact (T.marked 2).face_subset_vertices hu hx
    let a : Bool → (T.index → ℝ × V3) :=
      fun i => if i then u.centroid ℝ id else t.centroid ℝ id
    let g : Bool → ℝ → (T.index → ℝ × V3) := fun i => if i then F.map u else F.map t
    refine ⟨⟨a, hne, hbase, hrim, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact F.piecewiseAffine t ht htc
      · exact F.piecewiseAffine u hu huc
    · intro i
      cases i
      · exact F.injective t ht htc
      · exact F.injective u hu huc
    · intro i
      cases i
      · exact F.central t ht htc
      · exact F.central u hu huc
    · intro i
      cases i
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
      · exact (F.image_eq u hu huc).subset.trans (htri hu huc hsu)
    · change Disjoint (F.map t '' I) (F.map u '' I)
      rwa [F.image_eq t ht htc, F.image_eq u hu huc]
    · intro i p hp r hr
      cases i
      · exact F.positive t ht htc p (hst hp) r hr
      · exact F.positive u hu huc p (hsu hp) r hr
    · intro i p hp r hr
      cases i
      · exact F.negative t ht htc p (hst hp) r hr
      · exact F.negative u hu huc p (hsu hp) r hr
    · intro v hv hvc hsv
      rcases hcofaces v hv hsv hvc with rfl | rfl
      · exact ⟨false, rfl, fun _ _ => rfl⟩
      · exact ⟨true, rfl, fun _ _ => rfl⟩
    · exact fun h => False.elim (hsB h)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalEdgeProducts
section
/-!
# Actual original edge products with all prescribed whole fibers

The checked signed rectangle extension uses the constructed original
endpoint maps. Its entire image and injectivity retain precisely the
old-frontier contact and all unchanged triangle restrictions.
See Hudson1969, pp.15--19,58--63 and rigidity026, sections2--4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

/-- The original signed disk constructs a whole finite PL edge
product with every prescribed triangle map and the entire original
boundary fiber. All endpoint data are produced internally.
See rigidity026, sections2--4. -/
theorem OriginalTriangleFibers.exists_edge_product (F : OriginalTriangleFibers T)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) :
    ∃ P : OriginalDiskFaceProduct T s,
      (∀ t ∈ (T.marked 2).faces, t.card = 3 → s ⊆ t →
        ∀ x ∈ (T.dualRegion t ∩ (T.marked 2).space) ×ˢ I, P.map x = F.map t x.2) ∧
      (s ∈ (T.marked 1).faces →
        (fun r : ℝ => P.map (s.centroid ℝ id, r)) '' I =
          T.dualRegion s ∩ (T.marked 1).space) := by
  classical
  obtain ⟨endpoints⟩ := F.exists_edge_endpoints hs hcard
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).face_subset_vertices hs hp0⟩
  have hps : (p : T.index → ℝ × V3) ∈ s := hp0
  let B := T.dualRegion s ∩ (T.marked 2).space
  have hN := T.edge_region_ball p hps hs hcard
  have hzero : T.dualRegion s ∩ {x | T.height p x = 0} = B := by
    ext x
    exact and_congr_right (fun hx => T.height_eq_zero_iff_on_dualRegion p hps hx)
  have hqzero : T.dualRegionRim s ∩ {x | T.height p x = 0} =
      {endpoints.endpoint false, endpoints.endpoint true} := by
    rw [← endpoints.base_rim]
    ext x
    exact and_congr_right (fun hx => T.height_eq_zero_iff_on_dualRegion p hps (hN.1 hx))
  obtain ⟨G, hG, hG0, hGF, hGrim, hGpos, hGneg⟩ :=
    HamiltonIndexOne.exists_signed_interval_product endpoints.endpoint hN endpoints.base
      endpoints.distinct (T.height p) (T.continuousOn_height_dualRegion p hps)
      hzero hqzero endpoints.fiber endpoints.piecewiseAffine endpoints.injective
      endpoints.central endpoints.image_subset endpoints.disjoint
      (fun i r hr => endpoints.positive i p hps r hr)
      (fun i r hr => endpoints.negative i p hps r hr)
  obtain ⟨g, hg, hval⟩ := hG
  have hi : InjOn g (B ×ˢ I) := by
    intro x hx y hy he
    have hxy : G ⟨x, hx⟩ = G ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (G.injective hxy)
  have him : g '' (B ×ˢ I) = T.dualRegion s := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval ⟨x, hx⟩) ▸ (G ⟨x, hx⟩).property
    · intro y hy
      let x := G.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      exact (hval x).symm.trans (congrArg Subtype.val (G.apply_symm_apply ⟨y, hy⟩))
  have haB (i : Bool) : endpoints.endpoint i ∈ B := by
    apply endpoints.base.1
    cases i <;> simp
  have hkeep (i : Bool) (r : ℝ) (hr : r ∈ I) :
      g (endpoints.endpoint i, r) = endpoints.fiber i r :=
    (hval ⟨(endpoints.endpoint i, r), haB i, hr⟩).symm.trans (hGF i ⟨r, hr⟩)
  have hboundary (hsB : s ∈ (T.marked 1).faces) :
      (fun r : ℝ => g (s.centroid ℝ id, r)) '' I =
        T.dualRegion s ∩ (T.marked 1).space := by
    obtain ⟨i, hi0, hiF⟩ := endpoints.boundary hsB
    rw [← hiF]
    apply image_congr
    intro r hr
    simpa only [hi0] using hkeep i r hr
  have hproperG : ∀ x ∈ B ×ˢ I, g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
    intro x hx
    by_cases hsB : s ∈ (T.marked 1).faces
    · have hcontact := T.boundary_edge_base_contact hs hcard hsB
      have hcs : s.centroid ℝ id ∈ B ∩ (T.marked 1).space := hcontact.symm.subset rfl
      constructor
      · intro hgf
        obtain ⟨r, hr, he⟩ := (hboundary hsB).symm.subset
          ⟨him.subset (mem_image_of_mem g hx), hgf⟩
        have hxeq := hi ⟨hcs.1, hr⟩ hx he
        have hfirst := congrArg (fun z : (T.index → ℝ × V3) × ℝ => z.1) hxeq
        exact hfirst ▸ hcs.2
      · intro hxf
        have hfirst : x.1 = s.centroid ℝ id := hcontact.subset ⟨hx.1, hxf⟩
        have hxval : g (s.centroid ℝ id, x.2) = g x :=
          congrArg g (Prod.ext hfirst.symm rfl)
        exact ((hboundary hsB).subset ⟨x.2, hx.2, hxval⟩).2
    · let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
      have hempty : T.dualRegion s ∩ (T.marked 1).space = ∅ := by
        rw [T.dualRegion_inter_boundary]
        exact (T.marked 1).barycentricDualBlock_space_eq_empty_of_not_face
          ((T.marked 2).nonempty_of_mem_faces hs) hsB
      exact iff_of_false
        (fun h => hempty.subset ⟨him.subset (mem_image_of_mem g hx), h⟩)
        (fun h => hempty.subset ⟨hx.1.1, h⟩)
  have hrimG : ∀ x ∈ B ×ˢ I,
      g x ∈ T.dualRegionRim s ↔ x.1 ∈ T.dualRegionRim s ∩ (T.marked 2).space ∨
        x.2 ∈ ({-1, 1} : Set ℝ) := by
    intro x hx
    rw [← hval ⟨x, hx⟩, hGrim, endpoints.base_rim]
  have hposG : ∀ q : (T.marked 2).vertices, (q : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ B ×ˢ I, 0 ≤ T.height q (g x) ↔ 0 ≤ x.2 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have heq := (T.dualRegion_halves_eq p q hs hps hqs).1
    have he : 0 ≤ T.height q (g x) ↔ 0 ≤ T.height p (g x) :=
      ⟨fun h => (heq.symm.subset ⟨hxm, h⟩).2, fun h => (heq.subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact hGpos ⟨x, hx⟩
  have hnegG : ∀ q : (T.marked 2).vertices, (q : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ B ×ˢ I, T.height q (g x) ≤ 0 ↔ x.2 ≤ 0 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have heq := (T.dualRegion_halves_eq p q hs hps hqs).2
    have he : T.height q (g x) ≤ 0 ↔ T.height p (g x) ≤ 0 :=
      ⟨fun h => (heq.symm.subset ⟨hxm, h⟩).2, fun h => (heq.subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact hGneg ⟨x, hx⟩
  let P : OriginalDiskFaceProduct T s :=
    { map := g
      piecewiseAffine := hg
      injective := hi
      image_eq := him
      central := fun x hx =>
        (hval ⟨(x, 0), hx, by norm_num⟩).symm.trans (hG0 ⟨x, hx⟩)
      proper := hproperG
      rim := hrimG
      positive := hposG
      negative := hnegG }
  refine ⟨P, ?_, hboundary⟩
  intro t ht htc hst x hx
  obtain ⟨i, hi0, hieq⟩ := endpoints.coface t ht htc hst
  have hfirst : x.1 = endpoints.endpoint i :=
    ((T.triangle_base_eq_singleton ht htc).subset hx.1).trans hi0.symm
  calc
    P.map x = g (endpoints.endpoint i, x.2) := congrArg g (Prod.ext hfirst rfl)
    _ = endpoints.fiber i x.2 := hkeep i x.2 hx.2
    _ = F.map t x.2 := hieq hx.2

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalLowerProductConstruction
section
/-!
# Construction of one complete original lower-product family

Every edge keeps the once-chosen triangle maps. Actual dual unions
and fullness give exact whole shared sources and images, including
all original boundary points and endpoint times.
See Hudson1969, pp.8--9,58--63 and rigidity027.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The same original model constructs all edge and triangle
products with literal full overlaps and original boundary fibers.
No lower-family supplier occurs. See rigidity027, sections1--4. -/
theorem exists_lower_products : Nonempty (OriginalLowerProducts T) := by
  classical
  obtain ⟨F⟩ := T.exists_triangle_fibers
  let S := {s : Finset (T.index → ℝ × V3) // s ∈ (T.marked 2).faces ∧ 2 ≤ s.card}
  have hpieces (s : S) : ∃ P : OriginalDiskFaceProduct T s,
      (∀ t ∈ (T.marked 2).faces, t.card = 3 → (s : Finset (T.index → ℝ × V3)) ⊆ t →
        ∀ x ∈ T.diskDualBase t ×ˢ I, P.map x = F.map t x.2) ∧
      ((s : Finset (T.index → ℝ × V3)).card = 2 →
        (s : Finset (T.index → ℝ × V3)) ∈ (T.marked 1).faces →
        (fun r : ℝ => P.map ((s : Finset (T.index → ℝ × V3)).centroid ℝ id, r)) '' I =
          T.dualRegion s ∩ (T.marked 1).space) := by
    have hbound := T.disk_face_card_le s.property.1
    by_cases hc : (s : Finset (T.index → ℝ × V3)).card = 2
    · obtain ⟨P, hP, hPB⟩ := F.exists_edge_product s.property.1 hc
      exact ⟨P, hP, fun _ => hPB⟩
    · have hsc : (s : Finset (T.index → ℝ × V3)).card = 3 := by omega
      obtain ⟨P, hP⟩ := F.exists_triangle_product s.property.1 hsc
      refine ⟨P, ?_, fun h => False.elim (hc h)⟩
      intro t _ htc hst x _
      have he : (s : Finset (T.index → ℝ × V3)) = t :=
        Finset.eq_of_subset_of_card_le hst (by omega)
      exact (hP x).trans
        (congrArg (fun v : Finset (T.index → ℝ × V3) => F.map v x.2) he)
  choose P htri hfront using hpieces
  let g : Finset (T.index → ℝ × V3) → (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3) :=
    fun s => if h : s ∈ (T.marked 2).faces ∧ 2 ≤ s.card then (P ⟨s, h⟩).map else fun _ => 0
  have hval (s : S) : g s = (P s).map := by
    simp only [g, dif_pos s.property]
    rfl
  have hrestrict {s t : Finset (T.index → ℝ × V3)}
      (hs : s ∈ (T.marked 2).faces) (hsc : 2 ≤ s.card)
      (ht : t ∈ (T.marked 2).faces) (hst : s ⊆ t) :
      EqOn (g s) (g t) (T.diskDualBase t ×ˢ I) := by
    have htc : 2 ≤ t.card := hsc.trans (Finset.card_le_card hst)
    by_cases he : s = t
    · subst t
      exact fun _ _ => rfl
    · have hc3 : t.card = 3 := by
        have hstrict := Finset.card_lt_card (hst.ssubset_of_ne he)
        have hbound := T.disk_face_card_le ht
        omega
      intro x hx
      rw [hval ⟨s, hs, hsc⟩, hval ⟨t, ht, htc⟩]
      exact (htri ⟨s, hs, hsc⟩ t ht hc3 hst x hx).trans
        (htri ⟨t, ht, htc⟩ t ht hc3 Subset.rfl x hx).symm
  have hbaseinter (s t : Finset (T.index → ℝ × V3)) :
      T.diskDualBase s ∩ T.diskDualBase t = T.diskDualBase (s ∪ t) := by
    change (T.dualRegion s ∩ (T.marked 2).space) ∩
      (T.dualRegion t ∩ (T.marked 2).space) = T.dualRegion (s ∪ t) ∩ (T.marked 2).space
    rw [← T.dualRegion_inter]
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
  have hempty {s t : Finset (T.index → ℝ × V3)}
      (hs : s ∈ (T.marked 2).faces) (ht : t ∈ (T.marked 2).faces)
      (hu : s ∪ t ∉ (T.marked 2).faces) : T.dualRegion (s ∪ t) = ∅ := by
    apply T.dualRegion_eq_empty_of_not_disk_face
      (((T.marked 2).nonempty_of_mem_faces hs).mono Finset.subset_union_left) ?_ hu
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (T.marked 2).face_subset_vertices hs hx
    · exact (T.marked 2).face_subset_vertices ht hx
  have hbaseempty {s t : Finset (T.index → ℝ × V3)}
      (hs : s ∈ (T.marked 2).faces) (ht : t ∈ (T.marked 2).faces)
      (hu : s ∪ t ∉ (T.marked 2).faces) : T.diskDualBase (s ∪ t) = ∅ := by
    change T.dualRegion (s ∪ t) ∩ (T.marked 2).space = ∅
    rw [hempty hs ht hu, empty_inter]
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).piecewiseAffine
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).injective
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).image_eq
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).central
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).proper
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).rim
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).positive
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).negative
  · intro s hs hc t ht hst x hx
    exact hrestrict hs hc ht hst hx
  · intro s hs hsc t ht htc x hx
    have hxU : x ∈ T.diskDualBase (s ∪ t) ×ˢ I :=
      ⟨(hbaseinter s t).subset hx.1, hx.2⟩
    by_cases hu : s ∪ t ∈ (T.marked 2).faces
    · exact (hrestrict hs hsc hu Finset.subset_union_left hxU).trans
        (hrestrict ht htc hu Finset.subset_union_right hxU).symm
    · exact False.elim ((hbaseempty hs ht hu).subset hxU.1)
  · intro s hs hsc t ht htc
    rw [hbaseinter, T.dualRegion_inter]
    by_cases hu : s ∪ t ∈ (T.marked 2).faces
    · have huc : 2 ≤ (s ∪ t).card :=
        hsc.trans (Finset.card_le_card Finset.subset_union_left)
      calc
        g s '' (T.diskDualBase (s ∪ t) ×ˢ I) =
            g (s ∪ t) '' (T.diskDualBase (s ∪ t) ×ˢ I) :=
          image_congr (hrestrict hs hsc hu Finset.subset_union_left)
        _ = T.dualRegion (s ∪ t) := by
          rw [hval ⟨s ∪ t, hu, huc⟩]
          exact (P ⟨s ∪ t, hu, huc⟩).image_eq
    · rw [hbaseempty hs ht hu, empty_prod, image_empty, hempty hs ht hu]
  · intro s hs hc hsB
    have hsc : 2 ≤ s.card := by omega
    rw [hval ⟨s, hs, hsc⟩]
    exact hfront ⟨s, hs, hsc⟩ hc hsB

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalVertexProductConstruction
section
/-!
# Construct the complete original vertex-product family

Every extension retains the same once-chosen lower maps. Exact dual
intersections and fullness prove all shared-image equations, including
empty intersections. See Hudson1969, pp.58--63 and rigidity033.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

/-- Extend the actual whole bands over the same original lower
family, with complete source and target overlaps. See rigidity033. -/
theorem OriginalLowerProducts.exists_vertex_products_of_bands
    (P : OriginalLowerProducts T)
    (F : ∀ p : (T.marked 2).vertices, OriginalVertexBand P p) :
    Nonempty (OriginalVertexProducts T) := by
  classical
  let E := T.index → ℝ × V3
  choose H hH hcenter hside hproper using fun p => (F p).exists_product
  choose f hf hvalue using hH
  have hinj (p : (T.marked 2).vertices) :
      InjOn (f p) (T.diskDualBase {(p : E)} ×ˢ I) := by
    intro x hx y hy he
    have hxy : H p ⟨x, hx⟩ = H p ⟨y, hy⟩ :=
      Subtype.ext ((hvalue p ⟨x, hx⟩).trans (he.trans (hvalue p ⟨y, hy⟩).symm))
    exact congrArg Subtype.val ((H p).injective hxy)
  have himage (p : (T.marked 2).vertices) :
      f p '' (T.diskDualBase {(p : E)} ×ˢ I) = T.dualRegion {(p : E)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hvalue p ⟨y, hy⟩]
      exact (H p ⟨y, hy⟩).property
    · intro hx
      let y := (H p).symm ⟨x, hx⟩
      refine ⟨y, y.property, ?_⟩
      rw [← hvalue p y]
      exact congrArg Subtype.val ((H p).apply_symm_apply ⟨x, hx⟩)
  have hkeep (p : (T.marked 2).vertices) {s : Finset E}
      (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 2) (hps : (p : E) ∈ s)
      (x : E × ℝ) (hx : x ∈ T.diskDualBase s ×ˢ I) : f p x = P.map s x := by
    have hsingle : {(p : E)} ∈ (T.marked 2).faces := p.property
    have hstrict : ({(p : E)} : Finset E) ⊂ s := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hps, ?_⟩
      intro he
      have hc : 1 = 2 := by
        simpa only [Finset.card_singleton, hcard] using congrArg Finset.card he
      omega
    have hxq : x ∈ (T.dualRegionRim {(p : E)} ∩ (T.marked 2).space) ×ˢ I :=
      ⟨⟨T.dualRegion_subset_rim_of_ssubset hsingle hstrict hx.1.1, hx.1.2⟩, hx.2⟩
    have hxB : x ∈ T.diskDualBase {(p : E)} ×ˢ I :=
      ⟨(T.vertex_base_ballPair p).1 hxq.1, hx.2⟩
    exact (hvalue p ⟨x, hxB⟩).symm.trans
      ((hside p x hxq).trans ((F p).keep_face s hs hcard.ge hps x hx))
  have hpairs (p q : (T.marked 2).vertices) :
      T.diskDualBase {(p : E)} ∩ T.diskDualBase {(q : E)} =
        T.diskDualBase {(p : E), (q : E)} ∧
      T.dualRegion {(p : E)} ∩ T.dualRegion {(q : E)} =
        T.dualRegion {(p : E), (q : E)} := by
    have he : T.dualRegion {(p : E)} ∩ T.dualRegion {(q : E)} =
        T.dualRegion {(p : E), (q : E)} := by
      simpa only [Finset.singleton_union] using T.dualRegion_inter {(p : E)} {(q : E)}
    refine ⟨?_, he⟩
    change (T.dualRegion {(p : E)} ∩ (T.marked 2).space) ∩
      (T.dualRegion {(q : E)} ∩ (T.marked 2).space) =
        T.dualRegion {(p : E), (q : E)} ∩ (T.marked 2).space
    rw [← he]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hempty (p q : (T.marked 2).vertices)
      (hs : ({(p : E), (q : E)} : Finset E) ∉ (T.marked 2).faces) :
      T.dualRegion {(p : E), (q : E)} = ∅ := by
    apply T.dualRegion_eq_empty_of_not_disk_face
      ⟨p, Finset.mem_insert_self _ _⟩ ?_ hs
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact p.property
    · exact q.property
  refine ⟨{
    map := f
    piecewiseAffine := hf
    injective := hinj
    image_eq := himage
    central := ?_
    proper := ?_
    agrees := ?_
    overlap_image := ?_ }⟩
  · intro p x hx
    exact (hvalue p ⟨(x, 0), ⟨hx, by norm_num⟩⟩).symm.trans (hcenter p x hx)
  · intro p x hx
    rw [← hvalue p ⟨x, hx⟩]
    exact hproper p ⟨x, hx⟩
  · intro p q x hx
    by_cases hpq : p = q
    · subst q
      rfl
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ (T.marked 2).faces
    · have hxs : x ∈ T.diskDualBase {(p : E), (q : E)} ×ˢ I :=
        ⟨(hpairs p q).1.subset hx.1, hx.2⟩
      exact (hkeep p hs hcard (Finset.mem_insert_self _ _) x hxs).trans
        (hkeep q hs hcard (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hxs).symm
    · have hxs := (hpairs p q).1.subset hx.1
      have hxN : x.1 ∈ T.dualRegion {(p : E), (q : E)} := hxs.1
      rw [hempty p q hs] at hxN
      exact False.elim hxN
  · intro p q
    by_cases hpq : p = q
    · subst q
      simpa only [inter_self] using himage p
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    rw [(hpairs p q).1, (hpairs p q).2]
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ (T.marked 2).faces
    · rw [← P.image_eq _ hs hcard.ge]
      exact image_congr (fun x hx => hkeep p hs hcard (Finset.mem_insert_self _ _) x hx)
    · have hbaseEmpty : T.diskDualBase {(p : E), (q : E)} = ∅ := by
        change T.dualRegion {(p : E), (q : E)} ∩ (T.marked 2).space = ∅
        rw [hempty p q hs, empty_inter]
      rw [hbaseEmpty, empty_prod, image_empty, hempty p q hs]

/-- Construct every original vertex extension from one actual lower
family, building the complete bands internally. See rigidity033. -/
theorem OriginalLowerProducts.exists_vertex_products (P : OriginalLowerProducts T) :
    Nonempty (OriginalVertexProducts T) := by
  classical
  exact P.exists_vertex_products_of_bands
    (fun p => Classical.choice (P.exists_vertex_band p))

/-- The original retained model alone produces the complete finite
vertex family. No product or overlap supplier is assumed. See033. -/
theorem OriginalProperDiskTriangulation.exists_vertex_products
    (T : OriginalProperDiskTriangulation e R j) : Nonempty (OriginalVertexProducts T) := by
  classical
  exact (Classical.choice T.exists_lower_products).exists_vertex_products

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalDiskProductConstruction
section
/-!
# Construct the whole product in the original PL atlas

Compose the literal model inverse with the actual finite product.
The exact image, central disk and old frontier survive on the entire
closed source. See Hudson1969, pp.15--19,58--63 and rigidity034.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

open Classical in
/-- Return the actual model product through the original inverse,
retaining the exact whole dual-union image. See rigidity034, section4. -/
theorem OriginalProperDiskTriangulation.exists_disk_product
    (T : OriginalProperDiskTriangulation e R j) :
    ∃ P : OriginalDiskProduct e R j,
      P.map '' (D ×ˢ I) = (fun x => (T.inverse x : X)) ''
        (⋃ p : (T.marked 2).vertices, T.dualRegion {(p : T.index → ℝ × V3)}) := by
  classical
  let E := T.index → ℝ × V3
  obtain ⟨P⟩ := T.exists_vertex_products
  obtain ⟨k, hk, hki, hkimage, hkcentral, hkproper⟩ := P.exists_parameter_product
  have hregion : MapsTo k (D ×ˢ I) (T.marked 0).space := by
    intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hkimage.subset ⟨x, hx, rfl⟩)
    exact hp.2
  have hcarrier : MapsTo k (D ×ˢ I) T.ambient.space :=
    fun x hx => SimplicialComplex.space_subset_of_le (T.marked_le 0) (hregion hx)
  let J : V2 × ℝ → X := (fun x => (T.inverse x : X)) ∘ k
  have hJ : PolyhedralPLInCharts e J (D ×ˢ I) := by
    obtain ⟨K, hK, hKs, hKfaces⟩ := hk
    have hkK : FinitePiecewiseAffineOn k K.space := ⟨K, hK, rfl, hKfaces⟩
    have hcomp := T.inverse_originalPL.comp_finitePiecewiseAffineOn K hK hkK
      (fun x hx => hcarrier (hKs.subset hx))
    exact hKs ▸ hcomp
  have hJi : InjOn J (D ×ˢ I) := by
    intro x hx y hy heq
    exact hki hx hy (T.inverse_injOn (hcarrier hx) (hcarrier hy) heq)
  let : CompactSpace (D ×ˢ I : Set (V2 × ℝ)) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  have hemb : Topology.IsClosedEmbedding (fun z : (D ×ˢ I : Set (V2 × ℝ)) => J z) :=
    hJ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hJi x.property y.property hxy))
  let QP : OriginalDiskProduct e R j := {
    map := J
    polyhedral := hJ
    injective := hJi
    embedding := hemb
    inside := fun x hx => (T.inverse_mem_region_iff (hcarrier hx)).mpr (hregion hx)
    central := hkcentral
    proper := fun x hx => (T.inverse_mem_boundary_iff (hcarrier hx)).trans (hkproper x hx) }
  refine ⟨QP, ?_⟩
  change ((fun x : E => (T.inverse x : X)) ∘ k) '' (D ×ˢ I) = _
  rw [Set.image_comp, hkimage]

/-- The original compact PL domain and actual entire proper disk
construct its whole original-atlas product. Every helper family is
produced internally. See rigidity034, section5. -/
theorem exists_original_disk_product
    (hR : IsCompact R) (he : PLDomain e R)
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    Nonempty (OriginalDiskProduct e R j) := by
  obtain ⟨T⟩ := exists_original_proper_disk_triangulation hR he hj hemb hDR hproper
  obtain ⟨P, _⟩ := T.exists_disk_product
  exact ⟨P⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalProductNeighborhood
section
/-!
# An actual original-relative neighborhood in the full product image

The original graph pulls back a neighborhood of the whole disk
subcomplex. Its image lies in the exact constructed product, with
no graph-ambient interior inference. See Hudson1969, pp.8--9 and035.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- The whole original disk has a genuine R-open neighborhood
inside the inverse of the complete region-dual union. See035, section1. -/
theorem exists_relative_neighborhood_in_dual_union :
    ∃ W : Set R, IsOpen W ∧
      (∀ (z : V2) (hz : z ∈ D), (⟨j z, T.disk_in_region hz⟩ : R) ∈ W) ∧
      (Subtype.val : R → X) '' W ⊆ (fun x => (T.inverse x : X)) ''
        (⋃ p : (T.marked 2).vertices, T.dualRegion {(p : T.index → ℝ × V3)}) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  obtain ⟨O, hO, hDO, hON⟩ := T.ambient.exists_open_barycentricNeighborhood (T.marked_le 2)
  let W : Set R := (fun x : R => T.graph x) ⁻¹' O
  have hW : IsOpen W := hO.preimage (T.graph_continuous.comp continuous_subtype_val)
  refine ⟨W, hW, ?_, ?_⟩
  · intro z hz
    apply hDO
    exact T.disk_space.symm.subset ⟨j z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hFx : T.graph x ∈ (T.marked 0).space :=
      T.region_space.symm.subset ⟨x, x.property, rfl⟩
    have hFxN := hON ⟨hx, SimplicialComplex.space_subset_of_le (T.marked_le 0) hFx⟩
    rw [T.ambient.barycentricNeighborhood_space_eq_iUnion_dualBlocks] at hFxN
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hFxN
    refine ⟨T.graph x, mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxp, hFx⟩⟩, ?_⟩
    have hxC : (x : X) ∈ T.neighborhood := interior_subset (T.region_interior x.property)
    change (T.inverse (T.graph x) : X) = (x : X)
    rw [← T.model_eq ⟨x, hxC⟩, T.inverse_eq (T.model ⟨x, hxC⟩),
      T.model.symm_apply_apply]

/-- The actually produced product contains an original-relative
open neighborhood of its entire central disk. See035, section1. -/
theorem exists_disk_product_with_neighborhood [T2Space X] :
    ∃ P : OriginalDiskProduct e R j, ∃ W : Set R, IsOpen W ∧
      (∀ (z : V2) (hz : z ∈ D), (⟨j z, T.disk_in_region hz⟩ : R) ∈ W) ∧
      (Subtype.val : R → X) '' W ⊆ P.map '' (D ×ˢ I) := by
  obtain ⟨P, hPimage⟩ := T.exists_disk_product
  obtain ⟨W, hW, hcenter, himage⟩ := T.exists_relative_neighborhood_in_dual_union
  exact ⟨P, W, hW, hcenter, hPimage.symm ▸ himage⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalProductThinStrips
section
/-!
# Whole thin strips are open in the original region

The actual open part of the constructed range and compactness give
one closed thin product inside it. The induced topology then proves
openness of every smaller whole strip. See rigidity035, sections2--3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- An actual original-relative neighborhood inside the complete
range makes every sufficiently thin whole open strip R-open.
The closed thin strip remains in that neighborhood. See035. -/
theorem OriginalDiskProduct.exists_thin_open_strips (P : OriginalDiskProduct e R j)
    {W : Set R} (hW : IsOpen W)
    (hcenter : ∀ z : D,
      (⟨P.map ((z : V2), 0), P.inside ⟨z.property, by norm_num⟩⟩ : R) ∈ W)
    (hWimage : (Subtype.val : R → X) '' W ⊆ P.map '' (D ×ˢ I)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      MapsTo P.map (D ×ˢ Icc (-δ) δ) ((Subtype.val : R → X) '' W) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) := by
  let f : D × I → R := fun z =>
    ⟨P.map ((z.1 : V2), (z.2 : ℝ)), P.inside ⟨z.1.property, z.2.property⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact P.polyhedral.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property, z.2.property⟩)
  have hemb : Topology.IsEmbedding f :=
    (P.embedding.isEmbedding.comp (Homeomorph.Set.prod D I).symm.isEmbedding).codRestrict
      R (fun z => P.inside ⟨z.1.property, z.2.property⟩)
  have hWrange : W ⊆ range f := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hWimage ⟨y, hy, rfl⟩
    exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩), Subtype.ext hzy⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  obtain ⟨δ, hδ, hδsmall, hstrip⟩ := hf.exists_closed_strip_subset hW hcenter
  refine ⟨δ, hδ, hδsmall, ?_, ?_⟩
  · intro z hz
    have htI : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨f (⟨z.1, hz.1⟩, ⟨z.2, htI⟩),
      hstrip ⟨z.1, hz.1⟩ ⟨z.2, htI⟩ (abs_le.mpr hz.2), rfl⟩
  · intro ε hε hεδ
    let S : Set (D × I) := {z | (z.2 : ℝ) ∈ Ioo (-ε) ε}
    have hS : IsOpen S := isOpen_Ioo.preimage
      (continuous_subtype_val.comp continuous_snd)
    have hSW : f '' S ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      apply hstrip z.1 z.2
      exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hopen := hemb.isInducing.isOpen_image_of_subset_open hS hW hSW hWrange
    have heq : f '' S = (Subtype.val : R → X) ⁻¹'
        (P.map '' (D ×ˢ Ioo (-ε) ε)) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        exact ⟨((z.1 : V2), (z.2 : ℝ)), ⟨z.1.property, hz⟩,
          congrArg (Subtype.val : R → X) hzy⟩
      · rintro ⟨z, hz, hzy⟩
        have htI : z.2 ∈ I := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
        exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, htI⟩), hz.2, Subtype.ext hzy⟩
    exact heq ▸ hopen

end PoincareMT.M76
end
