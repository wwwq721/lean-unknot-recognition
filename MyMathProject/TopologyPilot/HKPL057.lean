-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL022
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL033
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL048
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL053
import MyMathProject.TopologyPilot.HKPL054
import MyMathProject.TopologyPilot.HKPL056

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.NormalizedIdentityTube
section
set_option maxHeartbeats 1200000
/-!
# Normalize the actual identity-period tube for annulus surgery

The whole cut-cylinder fiber law becomes equality modulo the original
period. The coordinate change retains the entire image and both sheets.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

theorem normalized_identity_tube_fibers
    {X : Type*} {L d α β : ℝ} (hL : 0 < L) (hd : 0 < d) (hab : α < β)
    (τ : C3 → X)
    (hfib : ∀ x ∈ signedTubeDiamond ×ˢ Icc α β,
      ∀ y ∈ signedTubeDiamond ×ˢ Icc α β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = α ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = α))) :
    ∀ z ∈ _root_.Dehn.identityTube L d, ∀ w ∈ _root_.Dehn.identityTube L d,
      (τ ∘ periodicTubeCoordinates L d α β) z =
        (τ ∘ periodicTubeCoordinates L d α β) w ↔
      z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
  intro z hz w hw
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (β - α) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  have hcp : ((β - α) / (4 * L)) * (4 * L) = β - α := div_mul_cancel₀ _ hp.ne'
  have hxy : (periodicTubeCoordinates L d α β z).1 =
      (periodicTubeCoordinates L d α β w).1 ↔ z.1 = w.1 := by
    change signedSquareToDiamond (d⁻¹ • z.1) =
      signedSquareToDiamond (d⁻¹ • w.1) ↔ _
    exact signedSquareToDiamond.injective.eq_iff.trans
      (smul_right_injective _ (inv_ne_zero hd.ne')).eq_iff
  have htime (s t : ℝ) :
      α + ((β - α) / (4 * L)) * s = α + ((β - α) / (4 * L)) * t ↔ s = t :=
    add_left_cancel_iff.trans (mul_right_inj' hc.ne')
  have hstart (s : ℝ) : α + ((β - α) / (4 * L)) * s = α ↔ s = 0 := by
    simpa only [mul_zero, add_zero] using htime s 0
  have hend (s : ℝ) : α + ((β - α) / (4 * L)) * s = β ↔ s = 4 * L := by
    have h := htime s (4 * L)
    simpa only [hcp, add_sub_cancel] using h
  rw [Function.comp_apply, Function.comp_apply,
    hfib _ (periodicTubeCoordinates_mapsTo hL hd hab hz)
      _ (periodicTubeCoordinates_mapsTo hL hd hab hw), hxy,
    AddCircle.coe_eq_coe_iff_eq_or_endpoints hz.2 hw.2]
  change z.1 = w.1 ∧
    ((α + ((β - α) / (4 * L)) * z.2 = α + ((β - α) / (4 * L)) * w.2) ∨
      (α + ((β - α) / (4 * L)) * z.2 = α ∧
        α + ((β - α) / (4 * L)) * w.2 = β) ∨
      (α + ((β - α) / (4 * L)) * z.2 = β ∧
        α + ((β - α) / (4 * L)) * w.2 = α)) ↔ _
  rw [htime, hstart, hend, hend, hstart]

/-- Construct the whole normalized map, with exact periodic fibers and the
same target neighborhood, from the actual diamond cut-cylinder map. -/
theorem exists_normalized_identity_tube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L d α β : ℝ} (hL : 0 < L) (hd : 0 < d) (hab : α < β)
    (τ : C3 → E) (hτ : FinitePiecewiseAffineOn τ (signedTubeDiamond ×ˢ Icc α β))
    (S : Fin 2 → Set E)
    (hsheet : ∀ j x, x ∈ signedTubeDiamond ×ˢ Icc α β →
      (τ x ∈ S j ↔ x.1 ∈ signedTubeSheet j))
    (hfib : ∀ x ∈ signedTubeDiamond ×ˢ Icc α β,
      ∀ y ∈ signedTubeDiamond ×ˢ Icc α β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = α ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = α))) :
    ∃ σ : C3 → E,
      σ = τ ∘ periodicTubeCoordinates L d α β ∧
      FinitePiecewiseAffineOn σ (_root_.Dehn.identityTube L d) ∧
      σ '' _root_.Dehn.identityTube L d = τ '' (signedTubeDiamond ×ˢ Icc α β) ∧
      (∀ z ∈ _root_.Dehn.identityTube L d, ∀ w ∈ _root_.Dehn.identityTube L d,
        σ z = σ w ↔ z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∧
      ∀ j z, z ∈ _root_.Dehn.identityTube L d →
        (σ z ∈ S j ↔ z.1.2 = if j = 0 then z.1.1 else -z.1.1) := by
  refine ⟨τ ∘ periodicTubeCoordinates L d α β, rfl,
    hτ.comp (periodicTubeCoordinates_finitePL hL hd α β)
      (periodicTubeCoordinates_mapsTo hL hd hab), ?_,
    normalized_identity_tube_fibers hL hd hab τ hfib, ?_⟩
  · rw [image_comp, periodicTubeCoordinates_image hL hd hab]
  · intro j z hz
    exact (hsheet j _ (periodicTubeCoordinates_mapsTo hL hd hab hz)).trans
      (periodicTubeCoordinates_sheet hL hd hab j z hz)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PairedSourceAnnuli
section
set_option maxHeartbeats 1200000
/-!
# The actual two source annuli of a paired circle tube

Both annuli are constructed from the planar sheet inverses. Their
complete images exhaust the original source preimage of the tube,
and the whole source and target parametrizations are retained.
-/

set_option autoImplicit false
open Set Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => Metric.closedBall (0 : V2) 1

def sourceTubeDiagonal (j : Fin 2) (u : ℝ) : P2 := (u, if j = 0 then u else -u)

theorem periodicTubeCoordinates_diagonal (L d a b s u : ℝ) (j : Fin 2) :
    periodicTubeCoordinates L d a b (sourceTubeDiagonal j u, s) =
      signedSheetStripMap j (sourceStripPeriodCoordinates L d a b (s, u)) := by
  fin_cases j <;> ext <;>
    simp [periodicTubeCoordinates_apply, sourceTubeDiagonal, signedSheetStripMap_apply,
      sourceStripPeriodCoordinates_apply, signedSquareToDiamond_apply, div_eq_inv_mul] <;> ring

theorem exists_signedSheetStripMap_eq {a b : ℝ} (j : Fin 2)
    (z : P2 × ℝ) (hz : z ∈ signedTubeDiamond ×ˢ Icc a b)
    (hs : z.1 ∈ signedTubeSheet j) :
    ∃ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, signedSheetStripMap j x = z := by
  have hzero := (signedTubeSheet_coordinate_iff z.1 hz.1 j).mp hs
  have hbound := (signedTubeDiamond_coordinate_iff z.1).mp hz.1
  fin_cases j
  · have h0 : z.1.1 = 0 := hzero
    have hb : |z.1.2| ≤ 1 := by simpa [h0] using hbound
    refine ⟨(z.1.2, z.2), ⟨abs_le.mp hb, hz.2⟩, ?_⟩
    ext <;> simp [signedSheetStripMap_apply, h0]
  · have h0 : z.1.2 = 0 := hzero
    have hb : |z.1.1| ≤ 1 := by simpa [h0] using hbound
    refine ⟨(z.1.1, z.2), ⟨abs_le.mp hb, hz.2⟩, ?_⟩
    ext <;> simp [signedSheetStripMap_apply, h0]

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

theorem OrdinaryIntervalMarkedModel.graph_injOn_clip (D : OrdinaryIntervalMarkedModel old i)
    (j : Fin 2) : InjOn (D.graph ∘ f) (D.clips j.castSucc).space := by
  intro x hx y hy hxy
  have hx' := (D.clips_data j.castSucc).2.1.subset hx
  have hy' := (D.clips_data j.castSucc).2.1.subset hy
  have heq := D.graph_separates (f x) hx'.2 (f y) hxy
  have hinj : Topology.IsEmbedding (fun z : (D.source j.castSucc).space => f z) := by
    fin_cases j
    · exact D.left_embedding
    · exact D.right_embedding
  exact congrArg Subtype.val (hinj.injective (a₁ := ⟨x, hx'.1⟩)
    (a₂ := ⟨y, hy'.1⟩) heq)

/-- A whole tube's original source preimage is exactly the two
constructed sheet-strip images. No other source point is omitted. -/
theorem OrdinaryIntervalMarkedModel.source_tube_preimage
    (D : OrdinaryIntervalMarkedModel old i) {a b : ℝ}
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (hK : MapsTo sigma (signedTubeDiamond ×ˢ Icc a b) D.complex.space)
    (hsheet : ∀ (j : Fin 2) (z : ↥(signedTubeDiamond ×ˢ Icc a b)),
      sigma z ∈ (D.marks (.inr j.castSucc)).space ↔ z.1.1 ∈ signedTubeSheet j)
    (phi : Fin 2 → P2 → V2)
    (hclip : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi j x ∈ (D.clips j.castSucc).space)
    (hvalue : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      f (phi j x) = (D.inverse (sigma (signedSheetStripMap j x)) : X))
    (hgraph : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      D.graph (f (phi j x)) = sigma (signedSheetStripMap j x)) :
    D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
      (signedTubeDiamond ×ˢ Icc a b)) =
      (phi 0 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∪
        (phi 1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) := by
  ext x
  constructor
  · rintro ⟨hxD, z, hz, hzx⟩
    have hxcore : f x ∈ D.core := hzx ▸ (D.inverse (sigma z)).property
    have hxclips : x ∈ (D.clips 0).space ∪ (D.clips 1).space :=
      D.complete_core_preimage.subset ⟨hxD, hxcore⟩
    have hex : ∃ j : Fin 2, x ∈ (D.clips j.castSucc).space := by
      rcases hxclips with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨j, hx⟩ := hex
    have hgx : D.graph (f x) = sigma z :=
      (congrArg D.graph hzx.symm).trans (D.graph_inverse _ (hK hz))
    have hzmark : sigma z ∈ (D.marks (.inr j.castSucc)).space := by
      exact hgx ▸ (D.clips_data j.castSucc).2.2.2.subset ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwz⟩ := exists_signedSheetStripMap_eq j z hz
      ((hsheet j ⟨z, hz⟩).mp hzmark)
    have hwx : phi j w = x := D.graph_injOn_clip j (hclip j w hw) hx
      ((hgraph j w hw).trans ((congrArg sigma hwz).trans hgx.symm))
    have hximage : x ∈ phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := ⟨w, hw, hwx⟩
    fin_cases j
    · exact Or.inl hximage
    · exact Or.inr hximage
  · have hmem (j : Fin 2) : phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) ⊆
        D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
          (signedTubeDiamond ×ˢ Icc a b)) := by
      rintro _ ⟨w, hw, rfl⟩
      have hwsource := ((D.clips_data j.castSucc).2.1.subset (hclip j w hw)).1
      exact ⟨D.source_subset j.castSucc hwsource, signedSheetStripMap j w,
        signedSheetStripMap_mem j hw, (hvalue j w hw).symm⟩
    exact fun hx => hx.elim (fun h => hmem 0 h) (fun h => hmem 1 h)

/- The full axis image also retains the entire original circle, not
just the points encountered by one parameterization. -/
theorem OrdinaryIntervalMarkedModel.source_circle_subset_strip_image
    (D : OrdinaryIntervalMarkedModel old i) {a b : ℝ}
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (haxisImage : (fun t => sigma ((0, 0), t)) '' Icc a b = (D.marks (.inr 2)).space)
    (phi : Fin 2 → P2 → V2)
    (hclip : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi j x ∈ (D.clips j.castSucc).space)
    (hgraph : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      D.graph (f (phi j x)) = sigma (signedSheetStripMap j x))
    (j : Fin 2) :
    old.pieces (if j = 0 then i else old.mate i) ⊆
      phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  intro x hx
  have himage : f '' old.pieces (if j = 0 then i else old.mate i) =
      f '' old.pieces i := by
    fin_cases j
    · rfl
    · exact old.piece_image_mate i
  have hsource : x ∈ (D.source j.castSucc).space := by
    fin_cases j
    · exact D.left_contains hx
    · exact D.right_contains hx
  have hximage : f x ∈ f '' old.pieces i := himage.subset (mem_image_of_mem f hx)
  have hxcore : f x ∈ D.core := interior_subset (D.core_neighborhood hximage)
  have hxclip : x ∈ (D.clips j.castSucc).space :=
    (D.clips_data j.castSucc).2.1.symm.subset ⟨hsource, hxcore⟩
  have hmark : D.graph (f x) ∈ (D.marks (.inr 2)).space := by
    apply (D.marks_image 2).symm.subset
    refine ⟨f x, ⟨hxcore, ?_⟩, rfl⟩
    rwa [D.selected_source]
  obtain ⟨t, ht, htx⟩ := haxisImage.symm.subset hmark
  have h0t : (0, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := ⟨by norm_num, ht⟩
  have hstrip : signedSheetStripMap j (0, t) = ((0, 0), t) := by
    fin_cases j <;> simp [signedSheetStripMap_apply]
  refine ⟨(0, t), h0t, D.graph_injOn_clip j (hclip j _ h0t) hxclip ?_⟩
  exact (hgraph j _ h0t).trans ((congrArg sigma hstrip).trans htx)

/-- The actual paired tube constructs two disjoint finite PL source
annuli, retaining their whole normalized target parameters and exactly
the entire old source preimage of the physical tube. -/
theorem OrdinaryIntervalMarkedModel.exists_paired_source_annuli
    (D : OrdinaryIntervalMarkedModel old i) {a b L d : ℝ}
    (hab : a < b) (hd : 0 < d) (hwidth : 4 * d < L)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3)) (closing : Fin 2 → Bool)
    (hPL : FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc a b))
    (hK : MapsTo sigma (signedTubeDiamond ×ˢ Icc a b) D.complex.space)
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          signedTubeReflection closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          signedTubeReflection closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).HasSimplicialEdges) (hinjP : ∀ j, Function.Injective (P j))
    (hboundary : ∀ j, (P j).boundary ℝ = old.pieces (if j = 0 then i else old.mate i))
    (hsheet : ∀ (j : Fin 2) (x : ↥(signedTubeDiamond ×ˢ Icc a b)),
      sigma x ∈ (D.marks (.inr j.castSucc)).space ↔
        (x : P2 × ℝ).1 ∈ signedTubeSheet j)
    (haxis : ∀ x : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x ∈ (D.marks (.inr 2)).space ↔ (x : P2 × ℝ).1 = (0, 0))
    (haxisImage : (fun t => sigma ((0, 0), t)) '' Icc a b = (D.marks (.inr 2)).space) :
    ∃ (A : Fin 2 → Set V2) (c : ∀ j, squareAnnulus L d ≃ₜ A j),
      (∀ j, closing j = true) ∧
      (∀ j, (c j).IsFinitePL ∧ (c j).symm.IsFinitePL) ∧
      (∀ j, A j ⊆ (D.clips j.castSucc).space) ∧ Disjoint (A 0) (A 1) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f (c j ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩) =
        (D.inverse (sigma (periodicTubeCoordinates L d a b
          (sourceTubeDiagonal j u, s))) : X)) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        D.graph (f (c j ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩)) =
        sigma (periodicTubeCoordinates L d a b (sourceTubeDiagonal j u, s))) ∧
      (∀ j (p : squareAnnulus L d), (c j p : V2) ∈ (P j).boundary ℝ ↔ depth L p = 0) ∧
      (∀ j, (fun p : squareAnnulus L d => (c j p : V2)) '' {p | depth L p = 0} =
        (P j).boundary ℝ) ∧
      D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma (periodicTubeCoordinates L d a b z)) : X)) ''
        _root_.Dehn.identityTube L d) = A 0 ∪ A 1 := by
  classical
  have hL : 0 < L := by linarith
  obtain ⟨phi, hclosing, hphiPL, hclip, hvalue, hgraph, hmiddle, hphiFib⟩ :=
    D.exists_paired_source_strips hab sigma closing hPL hfib n P hP hinjP
      hboundary hsheet haxis
  choose c hc hci hcperiod using fun j =>
    exists_source_annulus_of_endpoint_strip hd hwidth hab (phi j) (hphiPL j) (hphiFib j)
  let A : Fin 2 → Set V2 := fun j => phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)
  have hAsub (j : Fin 2) : A j ⊆ (D.clips j.castSucc).space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hclip j x hx
  have hsource (j : Fin 2) : A j ⊆ (D.source j.castSucc).space :=
    fun _ hx => ((D.clips_data j.castSucc).2.1.subset (hAsub j hx)).1
  have hdis : Disjoint (A 0) (A 1) := D.disjoint.mono (hsource 0) (hsource 1)
  have hcval (j : Fin 2) (p : squareAnnulus L d) (s : ℝ) (hs : s ∈ Icc 0 (4 * L))
      (hp : (p : P2) = annulusMap L hL ((s : AddCircle (4 * L)), depth L p)) :
      (c j p : V2) = phi j (sourceStripPeriodCoordinates L d a b (s, depth L p)) := by
    have hu : depth L p ∈ Icc (-d) d := mem_squareAnnulus_iff_depth.mp p.property
    have heq : p = ⟨annulusMap L hL ((s : AddCircle (4 * L)), depth L p),
        _root_.Dehn.annulus_period_point_mem hd hwidth _ ⟨depth L p, hu⟩⟩ := Subtype.ext hp
    calc
      (c j p : V2) = c j ⟨annulusMap L hL ((s : AddCircle (4 * L)), depth L p),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ ⟨depth L p, hu⟩⟩ :=
        congrArg (fun q => (c j q : V2)) heq
      _ = phi j (depth L p / d, a + ((b - a) / (4 * L)) * s) := hcperiod j s hs ⟨_, hu⟩
      _ = _ := congrArg (phi j)
        (sourceStripPeriodCoordinates_apply L d a b (s, depth L p)).symm
  have htrace (j : Fin 2) (p : squareAnnulus L d) :
      (c j p : V2) ∈ (P j).boundary ℝ ↔ depth L p = 0 := by
    obtain ⟨s, hs, hp⟩ := exists_period_parameter_of_depth hd hwidth p
    have hu := mem_squareAnnulus_iff_depth.mp p.property
    rw [hcval j p s hs hp, hmiddle j _
      (sourceStripPeriodCoordinates_mapsTo hL hd hab ⟨hs, hu⟩),
      sourceStripPeriodCoordinates_apply]
    simp [div_eq_zero_iff, hd.ne']
  refine ⟨A, c, hclosing, fun j => ⟨hc j, hci j⟩, hAsub, hdis, ?_, ?_, htrace, ?_, ?_⟩
  · intro j s hs u
    rw [hcperiod j s hs u, periodicTubeCoordinates_diagonal]
    have hx := sourceStripPeriodCoordinates_mapsTo hL hd hab (show
      (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
    simpa only [sourceStripPeriodCoordinates_apply] using hvalue j _ hx
  · intro j s hs u
    rw [hcperiod j s hs u, periodicTubeCoordinates_diagonal]
    have hx := sourceStripPeriodCoordinates_mapsTo hL hd hab (show
      (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
    simpa only [sourceStripPeriodCoordinates_apply] using hgraph j _ hx
  · intro j
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (htrace j p).mpr hp
    · intro hx
      have hxA : x ∈ A j := D.source_circle_subset_strip_image sigma haxisImage
        phi hclip hgraph j ((hboundary j).subset hx)
      refine ⟨(c j).symm ⟨x, hxA⟩, ?_, ?_⟩
      · apply (htrace j _).mp
        simpa only [Homeomorph.apply_symm_apply] using hx
      · exact congrArg Subtype.val ((c j).apply_symm_apply _)
  · have himage : (fun z => (D.inverse (sigma (periodicTubeCoordinates L d a b z)) : X)) ''
        _root_.Dehn.identityTube L d =
        (fun z => (D.inverse (sigma z) : X)) '' (signedTubeDiamond ×ˢ Icc a b) := by
      change ((fun z => (D.inverse (sigma z) : X)) ∘ periodicTubeCoordinates L d a b) '' _ = _
      rw [image_comp, periodicTubeCoordinates_image hL hd hab]
    rw [himage]
    exact D.source_tube_preimage sigma hK hsheet phi hclip hvalue hgraph

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.TubeArmReindex
section
set_option maxHeartbeats 1200000
/-!
# Linear reindexing of the four arms of a paired circle tube

Independent reversals of the two diagonal source coordinates are signed
coordinate permutations of the physical transverse square. These preserve
the whole tube, its exact fibers, and its original chartwise PL map.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

/-- Reverse either diagonal arm coordinate independently. -/
def pairedArmReindex (r₀ r₁ : Bool) : P2 ≃L[ℝ] P2 :=
  if r₀ then
    if r₁ then ContinuousLinearEquiv.neg ℝ else
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans (ContinuousLinearEquiv.neg ℝ)
  else if r₁ then ContinuousLinearEquiv.prodComm ℝ ℝ ℝ else ContinuousLinearEquiv.refl ℝ P2

theorem pairedArmReindex_diagonal (r₀ r₁ : Bool) (j : Fin 2) (u : ℝ) :
    pairedArmReindex r₀ r₁ (PoincareMT.M76.Dehn.sourceTubeDiagonal j u) =
      PoincareMT.M76.Dehn.sourceTubeDiagonal j
        (if (if j = 0 then r₀ else r₁) then -u else u) := by
  fin_cases j <;> cases r₀ <;> cases r₁ <;>
    simp [pairedArmReindex, PoincareMT.M76.Dehn.sourceTubeDiagonal]

theorem pairedArmReindex_involutive (r₀ r₁ : Bool) :
    Function.Involutive (pairedArmReindex r₀ r₁) := by
  intro p
  cases r₀ <;> cases r₁ <;> ext <;> simp [pairedArmReindex]

theorem pairedArmReindex_mem_square (r₀ r₁ : Bool) (d : ℝ) (p : P2) :
    pairedArmReindex r₀ r₁ p ∈ Icc (-d) d ×ˢ Icc (-d) d ↔
      p ∈ Icc (-d) d ×ˢ Icc (-d) d := by
  cases r₀ <;> cases r₁ <;>
    simp only [pairedArmReindex, Bool.false_eq_true, if_false, if_true,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodComm_apply, ContinuousLinearEquiv.neg_apply,
      mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg, Prod.fst_swap, Prod.snd_swap] <;>
    constructor <;> intro h <;>
    constructor <;> constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

/-- Reindex the transverse arms while keeping the complete period fixed. -/
def pairedTubeReindex (r₀ r₁ : Bool) : C3 ≃L[ℝ] C3 :=
  (pairedArmReindex r₀ r₁).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem pairedTubeReindex_mem (r₀ r₁ : Bool) (L d : ℝ) (z : C3) :
    pairedTubeReindex r₀ r₁ z ∈ identityTube L d ↔ z ∈ identityTube L d := by
  change (pairedArmReindex r₀ r₁ z.1 ∈ Icc (-d) d ×ˢ Icc (-d) d ∧
    z.2 ∈ Icc 0 (4 * L)) ↔ _
  rw [pairedArmReindex_mem_square]
  rfl

theorem pairedTubeReindex_image (r₀ r₁ : Bool) (L d : ℝ) :
    pairedTubeReindex r₀ r₁ '' identityTube L d = identityTube L d := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (pairedTubeReindex_mem r₀ r₁ L d z).mpr hz
  · intro z hz
    refine ⟨pairedTubeReindex r₀ r₁ z, (pairedTubeReindex_mem r₀ r₁ L d z).mpr hz, ?_⟩
    exact Prod.ext (pairedArmReindex_involutive r₀ r₁ z.1) rfl

/-- The actual reindexed physical map has the same whole image and exact
periodic fibers as the original tube. -/
theorem pairedTubeReindex_map
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X F) {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (r₀ r₁ : Bool)
    (τ : C3 → X) (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) :
    PolyhedralPLInCharts e (τ ∘ pairedTubeReindex r₀ r₁) (identityTube L d) ∧
      (τ ∘ pairedTubeReindex r₀ r₁) '' identityTube L d = τ '' identityTube L d ∧
      ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
        (τ ∘ pairedTubeReindex r₀ r₁) z = (τ ∘ pairedTubeReindex r₀ r₁) w ↔
          z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
  have hmap : MapsTo (pairedTubeReindex r₀ r₁) (identityTube L d) (identityTube L d) :=
    fun z hz ↦ (pairedTubeReindex_mem r₀ r₁ L d z).mpr hz
  have hPL : PolyhedralPLInCharts e (τ ∘ pairedTubeReindex r₀ r₁) (identityTube L d) := by
    have hI := isFinitePLBallPair_Icc (show -d < d by linarith)
    have hbox := (hI.prod hI).prod (isFinitePLBallPair_Icc (show 0 < 4 * L by positivity))
    obtain ⟨_, _, _, _, _, c, hc, _⟩ := hbox
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
    have hp : FinitePiecewiseAffineOn (pairedTubeReindex r₀ r₁) K.space :=
      ⟨K, hK, rfl, K.affineOnFaces_affine
        (pairedTubeReindex r₀ r₁).toContinuousLinearMap.toContinuousAffineMap⟩
    have hh := hτ.comp_finitePiecewiseAffineOn K hK hp
      (fun z hz ↦ hmap (hKs.subset hz))
    simpa only [identityTube, hKs] using hh
  refine ⟨hPL, ?_, ?_⟩
  · rw [image_comp, pairedTubeReindex_image]
  · intro z hz w hw
    change τ (pairedTubeReindex r₀ r₁ z) = τ (pairedTubeReindex r₀ r₁ w) ↔ _
    rw [hfib _ (hmap hz) _ (hmap hw)]
    change (pairedArmReindex r₀ r₁ z.1 = pairedArmReindex r₀ r₁ w.1 ∧ _) ↔ _
    rw [(pairedArmReindex r₀ r₁).injective.eq_iff]
    rfl

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.PairedOrientedCollars
section
set_option maxHeartbeats 1200000
/-!
# Simultaneous orientation of the two actual source collars

The two independently chosen planar orientations are absorbed into a
single signed linear reindexing of the physical tube. Both complete
period formulas then use the original two standard diagonal sheets.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

/-- Data extracted from an actual embedded annulus. This record is an
output certificate; its polygons and whole collar chart are constructed. -/
structure OrientedPolygonCollar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L d : ℝ) (A : Set E) where
  outerSize : ℕ
  innerSize : ℕ
  outer : Polygon E (outerSize + 3)
  inner : Polygon E (innerSize + 3)
  outer_simplicial : outer.HasSimplicialEdges
  outer_injective : Function.Injective outer
  inner_simplicial : inner.HasSimplicialEdges
  inner_injective : Function.Injective inner
  nested : closure inner.inside ⊆ outer.inside
  carrier : A = closure outer.inside \ inner.inside
  chart : squareAnnulus L d ≃ₜ A
  chart_PL : chart.IsFinitePL
  outer_depth : ∀ p, (chart p : E) ∈ outer.boundary ℝ ↔ depth L p = -d
  inner_depth : ∀ p, (chart p : E) ∈ inner.boundary ℝ ↔ depth L p = d

/-- Orient both source collars and the same physical tube simultaneously,
preserving its whole image and its complete periodic fiber equivalence. -/
theorem exists_paired_oriented_polygon_collars
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    (a : E ≃L[ℝ] P2) (e : ι → OpenPartialHomeomorph X F)
    {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (A : Fin 2 → Set E) (c : ∀ j, squareAnnulus L d ≃ₜ A j)
    (hc : ∀ j, (c j).IsFinitePL) (f : E → X) (τ : C3 → X)
    (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (hvalue : ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f (c j ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
        annulus_period_point_mem hd hwidth _ u⟩) =
        τ (PoincareMT.M76.Dehn.sourceTubeDiagonal j u, s)) :
    ∃ (B : ∀ j, OrientedPolygonCollar L d (A j)) (τ' : C3 → X),
      PolyhedralPLInCharts e τ' (identityTube L d) ∧
      τ' '' identityTube L d = τ '' identityTube L d ∧
      (∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
        τ' z = τ' w ↔ z.1 = w.1 ∧
          (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∧
      (∀ j p, depth L ((c j).symm ((B j).chart p)) = 0 ↔ depth L p = 0) ∧
      ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f ((B j).chart ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          annulus_period_point_mem hd hwidth _ u⟩) =
          τ' (PoincareMT.M76.Dehn.sourceTubeDiagonal j u, s) := by
  classical
  choose m n P I rev hP hPi hI hIi hn hreg r b hr hb hbi hbval hrdepth hout hin hperiod
    using fun j ↦ exists_oriented_polygon_collar a hd hwidth (c j) (hc j)
  let b' (j : Fin 2) := (b j).trans (Homeomorph.setCongr (hreg j).symm)
  have hb' (j : Fin 2) : (b' j).IsFinitePL := by
    obtain ⟨g, hg, hbg⟩ := hb j
    exact ⟨g, hg, hbg⟩
  let B (j : Fin 2) : OrientedPolygonCollar L d (A j) :=
    ⟨m j, n j, P j, I j, hP j, hPi j, hI j, hIi j, hn j, hreg j,
      b' j, hb' j, hout j, hin j⟩
  let τ' := τ ∘ pairedTubeReindex (rev 0) (rev 1)
  obtain ⟨hPL, him, hfib'⟩ := pairedTubeReindex_map e (by linarith) hd
    (rev 0) (rev 1) τ hτ hfib
  refine ⟨B, τ', hPL, him, hfib', ?_, ?_⟩
  · intro j p
    have hcp : (B j).chart p = c j (r j p) := Subtype.ext (hbval j p)
    rw [hcp, (c j).symm_apply_apply, hrdepth]
    cases rev j <;> simp
  intro j s hs u
  let v : Icc (-d) d := ⟨if rev j then -(u : ℝ) else u, by
    split_ifs <;> constructor <;> linarith [u.property.1, u.property.2]⟩
  have heq : r j ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
      annulus_period_point_mem hd hwidth _ u⟩ =
      ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), v),
        annulus_period_point_mem hd hwidth _ v⟩ := Subtype.ext (hperiod j s hs u)
  change f (b j _) = _
  rw [hbval, heq, hvalue j s hs v]
  apply congrArg τ
  apply Prod.ext
  · change PoincareMT.M76.Dehn.sourceTubeDiagonal j v =
      pairedArmReindex (rev 0) (rev 1) (PoincareMT.M76.Dehn.sourceTubeDiagonal j u)
    rw [pairedArmReindex_diagonal]
    fin_cases j <;> rfl
  · rfl

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.ComponentRetention
section
set_option maxHeartbeats 1200000
/-!
# Whole-component retention in circle surgery

Each other connected old double component avoids the two selected
polygon boundaries. The canonical closed source disks therefore put
the entire component in one retained piece, or in the discarded open
annulus in the nested case. See Dehn022, section 10, and Hatcher 2014,
section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- A connected set avoiding the whole frontier of a closed region lies
entirely in its interior or entirely outside the closed region. -/
theorem component_sides_of_disjoint_frontier
    {E : Type*} [TopologicalSpace E] {K A : Set E}
    (hK : IsPreconnected K) (hA : IsClosed A) (havoid : Disjoint K (frontier A)) :
    K ⊆ interior A ∨ K ⊆ Aᶜ := by
  apply hK.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases hxA : x ∈ A
  · by_cases hxi : x ∈ interior A
    · exact Or.inl hxi
    · exact False.elim (disjoint_left.mp havoid hx ⟨subset_closure hxA, hxi⟩)
  · exact Or.inr hxA

/-- Exact alternatives for an unaffected component when `Q` is the
inner polygon and `P` the outer polygon. The retained source is the
closed inner disk together with the literal outer complement. -/
def NestedCircleComponentLocation {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3)) (K : Set V2) : Prop :=
  (K ⊆ Q.inside ∧ Disjoint K (D2 \ P.inside)) ∨
    (K ⊆ D2 \ closure P.inside ∧ Disjoint K (closure Q.inside)) ∨
    (K ⊆ P.inside \ closure Q.inside ∧
      Disjoint K (closure Q.inside ∪ (D2 \ P.inside)))

/-- Exact alternatives for an unaffected component when the two closed
polygon disks are disjoint. The third piece is the literal square with
both polygon interiors removed. -/
def DisjointCircleComponentLocation {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3)) (K : Set V2) : Prop :=
  (K ⊆ P.inside ∧ Disjoint K (closure Q.inside) ∧
    Disjoint K (D2 \ (P.inside ∪ Q.inside))) ∨
    (K ⊆ Q.inside ∧ Disjoint K (closure P.inside) ∧
      Disjoint K (D2 \ (P.inside ∪ Q.inside))) ∨
    K ⊆ D2 \ (closure P.inside ∪ closure Q.inside)

/-- The actual polygon frontiers, rather than supplied containment
alternatives, determine the location of an unaffected nested component. -/
theorem nested_circle_component_location {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hnest : closure Q.inside ⊆ P.inside)
    {K : Set V2} (hK : IsPreconnected K) (hKD : K ⊆ D2)
    (hKP : Disjoint K (P.boundary ℝ)) (hKQ : Disjoint K (Q.boundary ℝ)) :
    NestedCircleComponentLocation P Q K := by
  obtain ⟨_, hiP, hfP, _⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  obtain ⟨_, hiQ, hfQ, _⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
  have hsideP := component_sides_of_disjoint_frontier hK isClosed_closure (hfP ▸ hKP)
  have hsideQ := component_sides_of_disjoint_frontier hK isClosed_closure (hfQ ▸ hKQ)
  rw [hiP] at hsideP
  rw [hiQ] at hsideQ
  rcases hsideQ with hQin | hQout
  · exact Or.inl ⟨hQin, disjoint_left.mpr
      (fun x hx hxout ↦ hxout.2 (hnest (subset_closure (hQin hx))))⟩
  · rcases hsideP with hPin | hPout
    · refine Or.inr (Or.inr ⟨fun x hx ↦ ⟨hPin hx, hQout hx⟩, ?_⟩)
      apply disjoint_left.mpr
      intro x hx hret
      rcases hret with hq | hp
      · exact hQout hx hq
      · exact hp.2 (hPin hx)
    · refine Or.inr (Or.inl ⟨fun x hx ↦ ⟨hKD hx, hPout hx⟩, ?_⟩)
      exact disjoint_left.mpr (fun x hx hq ↦ hPout hx (subset_closure (hnest hq)))

/-- The nested retained union either contains the whole old component
or is disjoint from it; no component is cut into smaller parts. -/
theorem NestedCircleComponentLocation.retained_or_disjoint {m n : ℕ}
    {P : Polygon V2 (m + 3)} {Q : Polygon V2 (n + 3)} {K : Set V2}
    (h : NestedCircleComponentLocation P Q K) :
    K ⊆ closure Q.inside ∪ (D2 \ P.inside) ∨
      Disjoint K (closure Q.inside ∪ (D2 \ P.inside)) := by
  rcases h with ⟨hi, _⟩ | ⟨ho, _⟩ | ⟨_, hd⟩
  · exact Or.inl (fun x hx ↦ Or.inl (subset_closure (hi hx)))
  · exact Or.inl (fun x hx ↦ Or.inr ⟨(ho hx).1, fun hp ↦ (ho hx).2 (subset_closure hp)⟩)
  · exact Or.inr hd

/-- Connected components avoiding the selected disjoint circles lie
wholly in one literal source disk or in the common exterior. -/
theorem disjoint_circle_component_location {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hdisj : Disjoint (closure P.inside) (closure Q.inside))
    {K : Set V2} (hK : IsPreconnected K) (hKD : K ⊆ D2)
    (hKP : Disjoint K (P.boundary ℝ)) (hKQ : Disjoint K (Q.boundary ℝ)) :
    DisjointCircleComponentLocation P Q K := by
  obtain ⟨_, hiP, hfP, _⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  obtain ⟨_, hiQ, hfQ, _⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
  have hsideP := component_sides_of_disjoint_frontier hK isClosed_closure (hfP ▸ hKP)
  have hsideQ := component_sides_of_disjoint_frontier hK isClosed_closure (hfQ ▸ hKQ)
  rw [hiP] at hsideP
  rw [hiQ] at hsideQ
  rcases hsideP with hPin | hPout
  · refine Or.inl ⟨hPin, hdisj.mono_left (hPin.trans subset_closure), ?_⟩
    exact disjoint_left.mpr (fun x hx ho ↦ ho.2 (Or.inl (hPin hx)))
  · rcases hsideQ with hQin | hQout
    · refine Or.inr (Or.inl ⟨hQin, hdisj.symm.mono_left (hQin.trans subset_closure), ?_⟩)
      exact disjoint_left.mpr (fun x hx ho ↦ ho.2 (Or.inr (hQin hx)))
    · exact Or.inr (Or.inr (fun x hx ↦
        ⟨hKD hx, fun h ↦ h.elim (hPout hx) (hQout hx)⟩))

/-- The disjoint case retains the whole component in one of the three
literal closed source pieces used by the source-disk construction. -/
theorem DisjointCircleComponentLocation.retained_piece {m n : ℕ}
    {P : Polygon V2 (m + 3)} {Q : Polygon V2 (n + 3)} {K : Set V2}
    (h : DisjointCircleComponentLocation P Q K) :
    K ⊆ closure P.inside ∨ K ⊆ closure Q.inside ∨ K ⊆ D2 \ (P.inside ∪ Q.inside) := by
  rcases h with ⟨hP, _, _⟩ | ⟨hQ, _, _⟩ | ho
  · exact Or.inl (hP.trans subset_closure)
  · exact Or.inr (Or.inl (hQ.trans subset_closure))
  · exact Or.inr (Or.inr (fun x hx ↦ ⟨(ho hx).1, fun h ↦
      (ho hx).2 (h.elim (fun hp ↦ Or.inl (subset_closure hp))
        (fun hq ↦ Or.inr (subset_closure hq)))⟩))

/-- The actual old double-component family and two selected polygon
members determine all source-region and whole-component alternatives.
Boundary avoidance is derived from the original pairwise disjointness. -/
theorem old_circle_component_source_cases
    {X I : Type*} {f : V2 → X} (U : I → Set V2) (a b : I) (hab : a ≠ b)
    (hcover : ⋃ i, U i = PoincareMT.M76.Dehn.doubleLocusOn f D2)
    (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i k ↦ Disjoint (U i) (U k)))
    {m n : ℕ} (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (ha : U a = P.boundary ℝ) (hb : U b = Q.boundary ℝ) :
    (closure Q.inside ⊆ P.inside ∧
      ∀ i, i ≠ a → i ≠ b → NestedCircleComponentLocation P Q (U i)) ∨
    (closure P.inside ⊆ Q.inside ∧
      ∀ i, i ≠ a → i ≠ b → NestedCircleComponentLocation Q P (U i)) ∨
    (Disjoint (closure P.inside) (closure Q.inside) ∧
      ∀ i, i ≠ a → i ≠ b → DisjointCircleComponentLocation P Q (U i)) := by
  have hUD (i : I) : U i ⊆ D2 := by
    intro x hx
    exact (hcover.subset (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hboundary : Disjoint (P.boundary ℝ) (Q.boundary ℝ) := by
    rw [← ha, ← hb]
    exact hpairwise hab
  obtain ⟨_, _, hiP, hiQ, _, _, _, _, hcases⟩ :=
    interior_polygon_source_regions P Q hP hinjP hQ hinjQ hboundary hPsq hQsq
  rw [hiP, hiQ] at hcases
  have havoid (i : I) (hia : i ≠ a) (hib : i ≠ b) :
      Disjoint (U i) (P.boundary ℝ) ∧ Disjoint (U i) (Q.boundary ℝ) := by
    rw [← ha, ← hb]
    exact ⟨hpairwise hia, hpairwise hib⟩
  rcases hcases with hPQ | hQP | hd
  · refine Or.inr (Or.inl ⟨hPQ, ?_⟩)
    intro i hia hib
    exact nested_circle_component_location Q P hQ hinjQ hP hinjP hQsq hPsq hPQ
      (hconn i).isPreconnected (hUD i) (havoid i hia hib).2 (havoid i hia hib).1
  · refine Or.inl ⟨hQP, ?_⟩
    intro i hia hib
    exact nested_circle_component_location P Q hP hinjP hQ hinjQ hPsq hQsq hQP
      (hconn i).isPreconnected (hUD i) (havoid i hia hib).1 (havoid i hia hib).2
  · refine Or.inr (Or.inr ⟨hd, ?_⟩)
    intro i hia hib
    exact disjoint_circle_component_location P Q hP hinjP hQ hinjQ hPsq hQsq hd
      (hconn i).isPreconnected (hUD i) (havoid i hia hib).1 (havoid i hia hib).2

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.PairedParameters
section
set_option maxHeartbeats 1200000
/-!
# Synchronized parameters of distinct paired double circles

The actual polygon gives a finite PL square-rim parameter. Restricting
the original partner produces the other whole source parameter. Their
physical circle is embedded and has exactly these two source fibers.
This is the paired-circle input in Dehn022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Construct both whole source parameters and the embedded physical
circle, with its exact two-component full preimage and interior location. -/
theorem OrdinaryDoubleCurveModel.exists_paired_circle_parameters
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hi : old.mate i ≠ i)
    {n : ℕ} (P : Polygon V2 (n + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    (hQ : Disjoint (old.pieces i) Q2) :
    ∃ (a : Q2 ≃ₜ old.pieces i) (b : Q2 ≃ₜ old.pieces (old.mate i)) (circle : V2 → X),
      a.IsFinitePL ∧ b.IsFinitePL ∧
      (∀ u : Q2, ∃ hx : (a u : V2) ∈ doubleLocusOn f D2,
        (b u : V2) = (old.partner ⟨a u, hx⟩ : V2)) ∧
      IsEmbedding (fun u : Q2 ↦ circle u) ∧ PolyhedralPLInCharts e circle Q2 ∧
      (∀ u : Q2, circle u = f (a u) ∧ circle u = f (b u)) ∧
      circle '' Q2 = f '' old.pieces i ∧ MapsTo circle Q2 (interior R) ∧
      ∀ x ∈ D2, f x ∈ circle '' Q2 ↔ x ∈ old.pieces i ∪ old.pieces (old.mate i) := by
  obtain ⟨a0, ha0, _, _⟩ := exists_square_polygon_uniform_boundary P hP hPi
  let a : Q2 ≃ₜ old.pieces i := a0.trans (Homeomorph.setCongr hPs)
  have ha : a.IsFinitePL := by
    obtain ⟨l, hl, hlval⟩ := ha0
    exact ⟨l, hl, hlval⟩
  obtain ⟨l, hl, hlval⟩ := ha
  have hlimage : l '' Q2 = old.pieces i := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← hlval ⟨u, hu⟩]
      exact (a ⟨u, hu⟩).property
    · intro hx
      refine ⟨a.symm ⟨x, hx⟩, (a.symm ⟨x, hx⟩).property, ?_⟩
      rw [← hlval, a.apply_symm_apply]
  obtain ⟨K, hK, hKs⟩ := hl.exists_finite_triangulation_image
  have hKi : K.space = old.pieces i := hKs.trans hlimage
  let d := old.partner.restrictSubsets (old.piece_subset_double i)
    (old.piece_subset_double (old.mate i)) (old.partner_component_iff i)
  have hd : d.IsFinitePL := old.partnerPL.restrictSubsets (old.piece_subset_double i)
    (old.piece_subset_double (old.mate i)) (old.partner_component_iff i) K hK hKi
  let b := a.trans d
  have hb : b.IsFinitePL := (show a.IsFinitePL from ⟨l, hl, hlval⟩).trans hd
  let circle := f ∘ l
  have hcval (u : Q2) : circle u = f (a u) := congrArg f (hlval u).symm
  have hcval' (u : Q2) : circle u = f (b u) :=
    (hcval u).trans (old.partner_value ⟨a u, old.piece_subset_double i (a u).property⟩).symm
  have hlD : MapsTo l Q2 D2 := fun x hx ↦
    (old.piece_subset_double i (hlimage.subset ⟨x, hx, rfl⟩)).1
  have hcPL : PolyhedralPLInCharts e circle Q2 := by
    obtain ⟨J, hJ, hJs, hJa⟩ := hl
    have h := hf.comp_finitePiecewiseAffineOn J hJ
      (show FinitePiecewiseAffineOn l J.space from ⟨J, hJ, rfl, hJa⟩)
      (by simpa only [hJs] using hlD)
    simpa only [hJs] using h
  have hci : Function.Injective (fun u : Q2 ↦ circle u) := by
    intro u v huv
    exact a.injective (Subtype.ext ((old.injOn_piece_of_mate_ne i hi)
      (a u).property (a v).property ((hcval u).symm.trans (huv.trans (hcval v)))))
  have himage : circle '' Q2 = f '' old.pieces i := by
    rw [← hlimage, ← image_comp]
  have hinside : MapsTo circle Q2 (interior R) := by
    intro u hu
    rw [hcval ⟨u, hu⟩]
    have hx := old.piece_subset_double i (a ⟨u, hu⟩).property
    have hfR := hin hx.1
    have hn : f (a ⟨u, hu⟩) ∉ frontier R := fun h ↦
      disjoint_left.mp hQ (a ⟨u, hu⟩).property ((hfront _ hx.1).mp h)
    by_contra hni
    exact hn ⟨subset_closure hfR, hni⟩
  refine ⟨a, b, circle, ⟨l, hl, hlval⟩, hb,
    fun u ↦ ⟨old.piece_subset_double i (a u).property, rfl⟩,
    (hcPL.continuousOn.domRestrict.isClosedEmbedding hci).isEmbedding,
    hcPL, fun u ↦ ⟨hcval u, hcval' u⟩, himage, hinside, ?_⟩
  intro x hx
  rw [himage]
  exact old.piece_image_preimage i x hx

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.PairedMarkedModel
section
set_option maxHeartbeats 1200000
/-!
# Common marked models of actual paired double circles

The finite paired source geometry gives one globally separating graph
model inside any prescribed open neighborhood of the physical component.
For an interior polygon component the whole model and its crossing charts
can be chosen inside the region interior, with no frontier mark.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Construct the common marked model for any finite component with a distinct
mate, inside a prescribed open neighborhood of its actual physical image.
The existing model record has no interval or endpoint hypothesis. -/
theorem OrdinaryDoubleCurveModel.exists_paired_marked_model_in_open
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index) (hi : old.mate i ≠ i)
    (S : SimplicialComplex ℝ V2) (hS : S.faces.Finite) (hSs : S.space = old.pieces i)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ D : OrdinaryIntervalMarkedModel old i, D.target ⊆ W := by
  classical
  obtain ⟨P, Q, U, V, O₀, B₀, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, hPPL, hQPL,
      hO₀, hAO₀, hfull₀, hinter₀, hB₀⟩ := old.exists_paired_component_charts hf i hi
  let O := O₀ ∩ W
  let B (y : f '' old.pieces i) := (B₀ y).restrOpen W hW
  have hO : IsOpen O := hO₀.inter hW
  have hAO : f '' old.pieces i ⊆ O := fun y hy ↦ ⟨hAO₀ hy, hAW hy⟩
  have hfull (x : V2) (hx : x ∈ D2) (hfx : f x ∈ O) :
      x ∈ P.space ∪ Q.space := hfull₀ x hx hfx.1
  have hinter : O ∩ (f '' P.space ∩ f '' Q.space) = f '' old.pieces i := by
    apply Subset.antisymm
    · intro y hy
      exact hinter₀.subset ⟨hy.1.1, hy.2⟩
    · intro y hy
      exact ⟨hAO hy, (hinter₀.symm.subset hy).2⟩
  have hB (y : f '' old.pieces i) :
      (y : X) ∈ (B y).source ∧ (B y).source ⊆ O ∧
      (∀ k, (e k).symm.trans (B y) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ z ∈ (B y).source, z ∈ f '' P.space ↔ B y z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ (B y).source, z ∈ f '' Q.space ↔ B y z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ (B y).source,
        z ∈ f '' old.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      ((B y).source ⊆ interior R ∨
        ((∀ z ∈ (B y).source, z ∈ R ↔ 0 ≤ B y z 2) ∧
          ∀ z ∈ (B y).source, z ∈ frontier R ↔ B y z 2 = 0)) := by
    refine ⟨⟨(hB₀ y).1, hAW y.property⟩,
      fun z hz ↦ ⟨(hB₀ y).2.1 hz.1, hz.2⟩, ?_,
      fun z hz ↦ (hB₀ y).2.2.2.1 z hz.1,
      fun z hz ↦ (hB₀ y).2.2.2.2.1 z hz.1,
      fun z hz ↦ (hB₀ y).2.2.2.2.2.1 z hz.1, ?_⟩
    · intro k
      apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
      exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp ((hB₀ y).2.2.1 k)).mono
        ((e k).symm.trans (B y)).open_source (fun z hz ↦ ⟨hz.1, hz.2.1⟩)
    · rcases (hB₀ y).2.2.2.2.2.2 with hin | ⟨hr, hfr⟩
      · exact Or.inl (fun z hz ↦ hin hz.1)
      · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hfr z hz.1⟩
  let source : Fin 3 → SimplicialComplex ℝ V2 := ![P, Q, S]
  have hsource : ∀ j, (source j).faces.Finite := by
    intro j
    fin_cases j <;> assumption
  have hSD : S.space ⊆ D2 := fun x hx ↦ (old.piece_subset_double i (hSs ▸ hx)).1
  have hsourceD : ∀ j, (source j).space ⊆ D2 := by
    intro j
    fin_cases j <;> assumption
  have hSPL := hf.restrict_finite S hS hSD
  have hsourcePL : ∀ j, PolyhedralPLInCharts e f (source j).space := by
    intro j
    fin_cases j <;> assumption
  have hAc : IsCompact (f '' old.pieces i) :=
    (old.compact i).image_of_continuousOn
      (hf.continuousOn.mono (fun x hx ↦ (old.piece_subset_double i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, hFPL, hsep, hK0,
      hJ, hK0s, hJR, hJF, hJimage, hT, hH0, hgc, hg, hgPL, hproj⟩ :=
    exists_original_signed_tube_model he hAc hAn hO hAO (fun _ : Fin 3 ↦ V2)
      source hsource (fun _ ↦ f) hsourcePL
  have htrace (Z : Set X) :
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, ⟨(g z).property, hgz⟩, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK : F x ∈ K0.space := hK0s.symm ▸ mem_image_of_mem F hx.1
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hx.1⟩)
      change (g (F x) : X) ∈ Z
      rw [hv]
      exact hx.2
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJa : (J (.inr 2)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [hJimage, htrace]
    change F '' (C ∩ (f '' S.space)) = _
    rw [hSs]
  have hJK (j : Sum Bool (Fin 3)) : (J j).space ⊆ K0.space := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hz
    exact K0.convexHull_subset_space ((hJ j).1 ht) hzt
  obtain ⟨K, L, hK, hKK0, hL, hstars⟩ := exists_selected_compatible_chart_stars
    e he.compatible he.cover K0 hK0 hgPL hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr 2) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  refine ⟨{
    mate_ne := hi
    source := source
    source_finite := hsource
    source_subset := hsourceD
    source_PL := hsourcePL
    selected_source := hSs
    left_contains := hiP
    right_contains := hmQ
    disjoint := hPQ
    left_embedding := hPi
    right_embedding := hQi
    left_open := U
    right_open := V
    left_isOpen := hU
    right_isOpen := hV
    left_neighborhood := hiU
    right_neighborhood := hmV
    left_open_subset := hUP
    right_open_subset := hVQ
    target := O
    target_open := hO
    target_contains := hAO
    full_preimage := hfull
    intersection := hinter
    charts := B
    chart_point := fun y ↦ (hB y).1
    chart_subset := fun y ↦ (hB y).2.1
    chart_compatible := fun y ↦ (hB y).2.2.1
    chart_left := fun y ↦ (hB y).2.2.2.1
    chart_right := fun y ↦ (hB y).2.2.2.2.1
    chart_axis := fun y ↦ (hB y).2.2.2.2.2.1
    chart_region := fun y ↦ (hB y).2.2.2.2.2.2
    sample := s
    graph := F
    core := C
    complex := K
    marks := L
    homeomorph := H
    inverse := g
    clips := T
    core_compact := hC
    core_neighborhood := hAC
    core_subset := hCO
    graph_continuous := hFc
    graph_PL := hFPL
    graph_separates := hsep
    complex_finite := hK
    marks_full := fun j ↦ ⟨(hL j).1, hK.subset (hL j).1, (hL j).2.2⟩
    complex_image := hKK0.space_eq.trans hK0s
    region_image := (hL (.inl false)).2.1.trans hJR
    frontier_image := (hL (.inl true)).2.1.trans hJF
    marks_image := fun j ↦ (hL (.inr j)).2.1.trans (hJimage j)
    clips_data := fun j ↦ ⟨(hT j).1, (hT j).2.1, (hT j).2.2.1,
      (hT j).2.2.2.trans (hL (.inr j)).2.1.symm⟩
    homeomorph_value := hH0
    inverse_continuous := hKK0.space_eq.symm ▸ hgc
    inverse_value := fun z ↦ hg ⟨z, hKK0.space_eq.subset z.property⟩
    inverse_PL := hKK0.space_eq.symm ▸ hgPL
    local_projections := hproj
    selected_stars := ?_
  }, fun _ hz ↦ hz.2⟩
  intro p hp
  obtain ⟨q, hq⟩ := hstars p hp
  exact ⟨⟨g q, q.property.2⟩, hq⟩


/-- A distinct paired polygon component produces an actual marked graph model
wholly in the region interior. The original square-rim parameter and polygon
carrier are retained, as are complete source clips and affine crossing stars. -/
theorem OrdinaryDoubleCurveModel.exists_paired_circle_marked_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (hin : MapsTo f D2 R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hi : old.mate i ≠ i)
    {n : ℕ} (P : Polygon V2 (n + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    (hQ : Disjoint (old.pieces i) Q2) :
    ∃ (D : OrdinaryIntervalMarkedModel old i) (a : Q2 ≃ₜ old.pieces i),
      a.IsFinitePL ∧ D.target ⊆ interior R ∧ D.core ⊆ interior R ∧
      (∀ y, (D.charts y).source ⊆ interior R) ∧
      (D.source 2).space = P.boundary ℝ ∧ (D.clips 2).space = P.boundary ℝ ∧
      (D.marks (.inr 2)).space = (D.graph ∘ f) '' P.boundary ℝ ∧
      (D.marks (.inl true)).space = ∅ ∧
      (D.marks (.inl false)).space = D.complex.space ∧
      D2 ∩ f ⁻¹' D.core = (D.clips 0).space ∪ (D.clips 1).space := by
  obtain ⟨a, _, circle, ha, _, _, _, _, _, himage, hinside, _⟩ :=
    old.exists_paired_circle_parameters hf hin hfront i hi P hP hPi hPs hQ
  have hAin : f '' old.pieces i ⊆ interior R := by
    rw [← himage]
    rintro _ ⟨x, hx, rfl⟩
    exact hinside hx
  obtain ⟨D, htarget⟩ := old.exists_paired_marked_model_in_open hf he i hi
    (P.simplicialComplex hP) (P.finite_simplicialComplex_faces hP)
    ((P.simplicialComplex_space hP).trans hPs) isOpen_interior hAin
  have hcore : D.core ⊆ interior R := D.core_subset.trans htarget
  have hselected : (D.marks (.inr 2)).space = (D.graph ∘ f) '' P.boundary ℝ := by
    rw [← (D.clips_data 2).2.2.2, D.selected_clip, hPs]
  have hfrontier : (D.marks (.inl true)).space = ∅ := by
    rw [D.frontier_image]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨x, hx, _⟩
    exact disjoint_left.mp disjoint_interior_frontier (hcore hx.1) hx.2
  have hregion : (D.marks (.inl false)).space = D.complex.space := by
    rw [D.region_image, D.complex_image,
      inter_eq_left.mpr (hcore.trans interior_subset)]
  refine ⟨D, a, ha, htarget, hcore, fun y ↦ (D.chart_subset y).trans htarget,
    D.selected_source.trans hPs.symm, D.selected_clip.trans hPs.symm,
    hselected, hfrontier, hregion, ?_⟩
  rw [(D.clips_data 0).2.1, (D.clips_data 1).2.1]
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    rcases D.full_preimage x hx (D.core_subset hfx) with h0 | h1
    · exact Or.inl ⟨h0, hfx⟩
    · exact Or.inr ⟨h1, hfx⟩
  · rintro (h0 | h1)
    · exact ⟨D.source_subset 0 h0.1, h0.2⟩
    · exact ⟨D.source_subset 1 h1.1, h1.2⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.FiniteMarkedPolygonSubdivision
section
set_option maxHeartbeats 1200000
/-!
# One original polygon subdivision retaining all finite marks

One common ordered list of original edge parameters puts every
specified finite boundary mark and every old vertex in the same
subdivided polygon. See Hudson 1969, pp. 12--16, Alexander 1924,
pp. 6--8 and M76 derivation 286ay.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- A finite set of actual boundary marks and all old vertices
are retained in one injective simplicial polygon subdivision
with the same entire boundary. See Hudson pp. 12--16 and
M76 derivation 286ay. -/
theorem exists_subdivision_at_finite_marks (P : Polygon E (N + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {F : Set E} (hF : F.Finite) (hFP : F ⊆ P.boundary ℝ) :
    ∃ (M : ℕ) (Q : Polygon E (M + 3)), Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      range P ∪ F ⊆ range Q := by
  classical
  let : Fintype F := hF.fintype
  choose i r hr he using fun x : F =>
    P.exists_halfOpen_edge_parameter (hFP x.property)
  let T : Finset ℝ := insert 0 (insert 1 (Finset.univ.image r))
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨le_rfl, zero_le_one⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hr x).1, (hr x).2.le⟩
  obtain ⟨m, t, ht, ht0, ht1, htrange, _⟩ :=
    T.exists_ordered_partition zero_lt_one hT (by simp [T]) (by simp [T])
  have hmarked (k : Fin (N + 3)) {z : ℝ} (hz : z ∈ T) (hz1 : z < 1) :
      AffineMap.lineMap (P k) (P (finRotate (N + 3) k)) z ∈ range (P.subdivide t) := by
    obtain ⟨l, hl⟩ := htrange.symm ▸ (show z ∈ (T : Set ℝ) from hz)
    have hlast : l ≠ Fin.last (m + 1) := by
      intro h
      rw [h, ht1] at hl
      exact hz1.ne hl.symm
    obtain ⟨q, hq⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨finProdFinEquiv (k, q), ?_⟩
    rw [P.subdivide_apply, hq, hl]
  have hretain : range P ∪ F ⊆ range (P.subdivide t) := by
    intro x hx
    rcases hx with ⟨k, rfl⟩ | hx
    · simpa only [AffineMap.lineMap_apply_zero] using
        hmarked k (z := 0) (by simp [T]) zero_lt_one
    · have hrT : r ⟨x, hx⟩ ∈ T := by
        simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨⟨x, hx⟩, rfl⟩)
      obtain ⟨j, hj⟩ := hmarked (i ⟨x, hx⟩) hrT (hr ⟨x, hx⟩).2
      exact ⟨j, hj.trans (he ⟨x, hx⟩)⟩
  have hex : ∃ (L : ℕ) (Q : Polygon E L), 3 ≤ L ∧ Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      range P ∪ F ⊆ range Q := by
    refine ⟨(N + 3) * (m + 1), P.subdivide t, ?_,
      P.hasSimplicialEdges_subdivide hP hinj t ht ht0 ht1,
      P.injective_subdivide hP hinj t ht ht0 ht1,
      P.subdivide_boundary t ht ht0 ht1, hretain⟩
    have hmul : N + 3 ≤ (N + 3) * (m + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 3) (by omega : 1 ≤ m + 1)
    omega
  obtain ⟨L, Q, hL, hQ⟩ := hex
  obtain ⟨M, hM⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
  subst L
  exact ⟨M, Q, hQ⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ModelParameters
section
set_option maxHeartbeats 1200000
/-!
# Exact circle parameters and polygons in the common model

The complete selected source clip constructs its finite PL model circle
parameter. The original polygon maps to an actual embedded simplicial
polygon with exactly the selected marked carrier. A finite subdivision
retains every vertex of that marked complex in the cyclic polygon.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The graph map on the selected component is finite PL and injective,
and its entire image is exactly the selected refined mark. -/
theorem OrdinaryIntervalMarkedModel.selected_graph_finitePL
    (D : OrdinaryIntervalMarkedModel old i) :
    FinitePiecewiseAffineOn (D.graph ∘ f) (old.pieces i) ∧
      InjOn (D.graph ∘ f) (old.pieces i) ∧
      (D.graph ∘ f) '' old.pieces i = (D.marks (.inr 2)).space := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [D.selected_clip] using (D.clips_data 2).2.2.1
  · intro x hx y hy hxy
    exact old.injOn_piece_of_mate_ne i D.mate_ne hx hy
      (D.graph_separates (f x) (interior_subset (D.core_neighborhood ⟨x, hx, rfl⟩))
        (f y) hxy)
  · simpa only [D.selected_clip] using (D.clips_data 2).2.2.2

/-- Construct the actual model circle parameter and its complete physical matching. -/
theorem OrdinaryIntervalMarkedModel.exists_model_circle_parameter [T2Space X]
    (D : OrdinaryIntervalMarkedModel old i) (a : Q2 ≃ₜ old.pieces i) (ha : a.IsFinitePL) :
    ∃ b : Q2 ≃ₜ (D.marks (.inr 2)).space,
      b.IsFinitePL ∧ b.symm.IsFinitePL ∧
      (∀ u : Q2, (b u : D.sample → ℝ × V3) = D.graph (f (a u))) ∧
      (∀ u : Q2, (D.inverse (b u) : X) = f (a u)) ∧
      IsEmbedding (fun u : Q2 ↦ f (a u)) ∧
      IsEmbedding (fun z : (D.marks (.inr 2)).space ↦ (D.inverse z : X)) ∧
      (fun z ↦ (D.inverse z : X)) '' (D.marks (.inr 2)).space = f '' old.pieces i := by
  obtain ⟨hPL, hinj, himage⟩ := D.selected_graph_finitePL
  obtain ⟨q, hq, hqval⟩ := hPL.exists_homeomorph_image hinj
  let q' := q.trans (Homeomorph.setCongr himage)
  have hq' : q'.IsFinitePL := by
    obtain ⟨g, hg, hgval⟩ := hq
    exact ⟨g, hg, hgval⟩
  let b := a.trans q'
  have hb : b.IsFinitePL := ha.trans hq'
  have hbval (u : Q2) : (b u : D.sample → ℝ × V3) = D.graph (f (a u)) := hqval (a u)
  have hgb (u : Q2) : (D.inverse (b u) : X) = f (a u) := by
    have hcore : f (a u) ∈ D.core := interior_subset (D.core_neighborhood ⟨a u, (a u).property, rfl⟩)
    have hH : (b u : D.sample → ℝ × V3) =
        D.homeomorph ⟨f (a u), hcore⟩ :=
      (hbval u).trans (D.homeomorph_value ⟨f (a u), hcore⟩).symm
    rw [hH, D.inverse_value, D.homeomorph.symm_apply_apply]
  have hmarkK : (D.marks (.inr 2)).space ⊆ D.complex.space :=
    SimplicialComplex.space_subset_of_le (D.marks_full (.inr 2)).1
  have hc : Continuous (fun z : (D.marks (.inr 2)).space ↦ (D.inverse z : X)) :=
    (D.inverse_PL.continuousOn.mono hmarkK).domRestrict
  have hi' : Function.Injective (fun z : (D.marks (.inr 2)).space ↦ (D.inverse z : X)) := by
    intro z w h
    apply Subtype.ext
    have h' := congrArg D.graph h
    rwa [D.graph_inverse _ (hmarkK z.property), D.graph_inverse _ (hmarkK w.property)] at h'
  have : CompactSpace (D.marks (.inr 2)).space := isCompact_iff_compactSpace.mp
    ((D.marks (.inr 2)).isCompact_space_of_finite (D.marks_full (.inr 2)).2.1)
  have hemb := (hc.isClosedEmbedding hi').isEmbedding
  have haemb : IsEmbedding (fun u : Q2 ↦ f (a u)) := by
    have h := hemb.comp b.isEmbedding
    convert h using 1
    funext u
    exact (hgb u).symm
  refine ⟨b, hb, hb.symm, hbval, hgb, haemb, hemb, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [D.selected_source] using
      (D.mem_mark_image (D.marks_image 2) z (hmarkK hz)).mp hz
  · rintro _ ⟨x, hx, rfl⟩
    let u := a.symm ⟨x, hx⟩
    refine ⟨b u, (b u).property, ?_⟩
    exact (hgb u).trans (congrArg f (congrArg Subtype.val (a.apply_symm_apply ⟨x, hx⟩)))

/-- The original source polygon maps to an actual simple simplicial polygon
whose literal entire boundary is the selected model mark. -/
theorem OrdinaryIntervalMarkedModel.exists_model_circle_polygon
    (D : OrdinaryIntervalMarkedModel old i) {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (m : ℕ) (Q : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective Q ∧
      Q.HasSimplicialEdges ∧ Q.boundary ℝ = (D.marks (.inr 2)).space := by
  obtain ⟨hPL, hinj, himage⟩ := D.selected_graph_finitePL
  obtain ⟨m, Q, hQi, hQ, hQs⟩ := P.exists_polygon_finitePL_image hP hPi hPL hPs.subset
    (hinj.mono hPs.subset)
  exact ⟨m, Q, hQi, hQ, hQs.trans (by rw [hPs, himage])⟩

/-- The cyclic polygon can retain every vertex of the selected full subcomplex.
Its finite subdivision may also contain additional vertices. -/
theorem OrdinaryIntervalMarkedModel.exists_model_circle_polygon_with_vertices
    (D : OrdinaryIntervalMarkedModel old i) {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (m : ℕ) (Q : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective Q ∧
      Q.HasSimplicialEdges ∧ Q.boundary ℝ = (D.marks (.inr 2)).space ∧
      (D.marks (.inr 2)).vertices ⊆ range Q := by
  classical
  obtain ⟨m, Q, hQi, hQ, hQs⟩ := D.exists_model_circle_polygon P hP hPi hPs
  obtain ⟨k, W, hW, hWi, hWs, hretain⟩ := Q.exists_subdivision_at_finite_marks hQ hQi
    ((D.marks (.inr 2)).finite_vertices_of_finite_faces (D.marks_full (.inr 2)).2.1)
    (hQs.symm ▸ (D.marks (.inr 2)).vertices_subset_space)
  exact ⟨k, W, hWi, hW, hWs.trans hQs, fun z hz ↦ hretain (Or.inr hz)⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Graphs.SegmentGermDegree
section
set_option maxHeartbeats 1200000
/-!
# Actual graph degree at a half-segment endpoint

A finite geometric carrier that is locally one nondegenerate radial
segment has one link point at its endpoint. Thus its actual edge graph
has degree one there, regardless of the carrier away from that point.
This is the endpoint incidence step after Prime034, section 4.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

/-- A genuine half-segment germ determines the actual graph degree of
its marked endpoint. No global dimension or graph-purity input is used. -/
theorem ncard_neighborSet_eq_one_of_local_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) {u : E} (hu : u ≠ 0)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ↔ x ∈ segment ℝ 0 u) :
    (K.vertexAbstractComplex.edgeGraph.neighborSet ⟨0, hzero⟩).ncard = 1 := by
  have hlocal' : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | (0 : E →ₗ[ℝ] ℝ) y = 0} ↔
        x ∈ segment ℝ 0 u ∪ segment ℝ 0 u := by
    simpa using hlocal
  have hnorm : NormedSpace.normalize '' (K.link 0).space = {NormedSpace.normalize u} := by
    simpa using K.normalize_image_link_zero_of_local_segments hK hzero
      (0 : E →ₗ[ℝ] ℝ) hu hu hlocal'
  have hcard : (K.link 0).space.ncard = 1 := by
    rw [← K.injOn_normalize_link.ncard_image, hnorm, ncard_singleton]
  obtain ⟨v, hv⟩ := ncard_eq_one.mp hcard
  have hvertices : (K.link 0).vertices = {v} := by
    apply Subset.antisymm
    · exact (K.link 0).vertices_subset_space.trans hv.subset
    · have hvspace : v ∈ (K.link 0).space := hv.symm ▸ mem_singleton v
      obtain ⟨a, ha, _⟩ := mem_space_iff.mp hvspace
      obtain ⟨w, hw⟩ := (K.link 0).nonempty_of_mem_faces ha
      have hwv : w = v := hv.subset ((K.link 0).subset_space ha hw)
      exact singleton_subset_iff.mpr (hwv ▸ (K.link 0).face_subset_vertices ha hw)
  rw [K.ncard_edgeGraph_neighborSet, K.faceLink_singleton_eq_link, hvertices,
    ncard_singleton]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Graphs.TwoSegmentGermDegree
section
set_option maxHeartbeats 1200000
/-!
# Actual graph degree at a two-segment germ

Two nondegenerate segments meeting only at their common endpoint determine
exactly two link directions. For a finite graph carrier these are its two
link vertices, hence its actual edge-graph neighbors. Translation preserves
the original complex and the neighbor count. See Alexander 1924, pp. 6--8.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

/-- A full local two-segment carrier at zero gives degree two in the
actual graph. The two segments may be collinear in opposite directions. -/
theorem ncard_neighborSet_eq_two_of_local_segments_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ a ∈ K.faces, a.card ≤ 2)
    (hzero : (0 : E) ∈ K.vertices) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0})
    (hlocal : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v) :
    (K.vertexAbstractComplex.edgeGraph.neighborSet ⟨0, hzero⟩).ncard = 2 := by
  have hlocal' : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | (0 : E →ₗ[ℝ] ℝ) y = 0} ↔
        x ∈ segment ℝ 0 u ∪ segment ℝ 0 v := by
    simpa using hlocal
  have hcard : (K.link 0).space.ncard = 2 := by
    simpa using K.ncard_link_zero_of_local_segments hK hzero
      (0 : E →ₗ[ℝ] ℝ) hu hv hinter hlocal'
  have hvertices : (K.link 0).space = (K.link 0).vertices := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      have hle := hbound (insert 0 a) ha.2.2
      rw [Finset.card_insert_of_notMem ha.2.1] at hle
      have hpos := Finset.card_pos.mpr ((K.link 0).nonempty_of_mem_faces ha)
      have hacard : a.card = 1 := by omega
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hacard
      have hxw : x = w := by simpa using hxa
      exact hxw.symm ▸ ha
    · exact (K.link 0).vertices_subset_space
  rw [K.ncard_edgeGraph_neighborSet, K.faceLink_singleton_eq_link, ← hvertices]
  exact hcard

/-- A full local germ of two nondegenerate segments at a marked vertex
determines degree two in the original graph, without supplying a link model. -/
theorem ncard_neighborSet_eq_two_of_local_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ a ∈ K.faces, a.card ≤ 2)
    {p u v : E} (hp : p ∈ K.vertices) (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ K.space ↔ x ∈ segment ℝ p u ∪ segment ℝ p v) :
    (K.vertexAbstractComplex.edgeGraph.neighborSet ⟨p, hp⟩).ncard = 2 := by
  let A : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E p
  have hAi : Function.Injective A := by
    intro x y h
    change x - p = y - p at h
    simpa only [sub_add_cancel] using congrArg (fun z => z + p) h
  have hf : K.AffineOnFaces A := K.affineOnFaces_affine A
  let R := hf.embeddedImage hAi.injOn
  have hR : R.faces.Finite := hf.embeddedImage_finite hAi.injOn hK
  have hAp : A p = 0 := by simp [A]
  have hzero : (0 : E) ∈ R.vertices := by
    have h := (hf.image_mem_embeddedImage_iff hAi.injOn (K.subset_space hp)).mpr hp
    change ({0} : Finset E) ∈ R.faces
    simpa only [Finset.image_singleton, hAp] using h
  have hRbound : ∀ a ∈ R.faces, a.card ≤ 2 := by
    intro a ha
    rw [hf.embeddedImage_faces hAi.injOn] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Finset.card_image_le.trans (hbound b hb)
  have hRs : R.space = (fun x => x - p) '' K.space := hf.embeddedImage_space hAi.injOn
  have hmem (T : Set E) (x : E) : x ∈ (fun t => t - p) '' T ↔ x + p ∈ T := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa only [sub_add_cancel] using ht
    · intro hx
      exact ⟨x + p, hx, add_sub_cancel_right x p⟩
  have hseg (w : E) : (fun x => x - p) '' segment ℝ p w = segment ℝ 0 (w - p) := by
    have h := image_segment ℝ A.toAffineMap p w
    change (fun x => x - p) '' segment ℝ p w = segment ℝ (p - p) (w - p) at h
    simpa only [sub_self] using h
  have hinter' : segment ℝ 0 (u - p) ∩ segment ℝ 0 (v - p) ⊆ {0} := by
    intro x hx
    have hu' : x + p ∈ segment ℝ p u := (hmem _ x).mp ((hseg u).symm.subset hx.1)
    have hv' : x + p ∈ segment ℝ p v := (hmem _ x).mp ((hseg v).symm.subset hx.2)
    have he : x + p = p := hinter ⟨hu', hv'⟩
    exact add_right_cancel (he.trans (zero_add p).symm)
  have hc : Tendsto (fun x : E => x + p) (𝓝 0) (𝓝 p) := by
    have hc' : Continuous (fun x : E => x + p) := continuous_id.add continuous_const
    simpa only [zero_add] using hc'.tendsto (0 : E)
  have hlocalR : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ R.space ↔ x ∈ segment ℝ 0 (u - p) ∪ segment ℝ 0 (v - p) := by
    filter_upwards [hc.eventually hlocal] with x hx
    rw [hRs, ← hseg u, ← hseg v, mem_union, hmem, hmem, hmem]
    exact hx
  have hcount := R.ncard_neighborSet_eq_two_of_local_segments_zero hR hRbound hzero
    (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv) hinter' hlocalR
  rw [R.ncard_edgeGraph_neighborSet] at hcount
  have hlink := hf.ncard_embeddedImage_faceLink hAi.injOn hp
  simp only [Finset.image_singleton] at hlink
  rw [hAp] at hlink
  rw [K.ncard_edgeGraph_neighborSet]
  exact hlink.symm.trans hcount

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.CyclicModelOrder
section
set_option maxHeartbeats 1200000
/-!
# Exact cyclic order of the unchanged model circle complex

The constructed polygon carrier gives a finite affine-line cover and
actual two-segment germs. These prove the dimension bound and degree two
for the original marked complex. Cyclic graph labels then enumerate all
its actual vertices and faces without replacing its triangulation or stars.
-/

set_option autoImplicit false
open Set Metric Geometry Topology Filter

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- A complex carried by a finite polygon has only vertices and edges. -/
theorem face_card_le_two_of_polygon_carrier
    (K : SimplicialComplex ℝ E) {n : ℕ} (P : Polygon E (n + 3))
    (hKP : K.space ⊆ P.boundary ℝ) {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ 2 := by
  classical
  have hcover : convexHull ℝ (s : Set E) ⊆
      ⋃ j : Fin (n + 3), (affineSpan ℝ (P.edgeVertices j : Set E) : Set E) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hKP (K.convexHull_subset_space hs hx))
    rw [P.edgeSet_eq_convexHull] at hj
    exact mem_iUnion.mpr ⟨j, convexHull_subset_affineSpan _ hj⟩
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    (K.nonempty_of_mem_faces hs).to_set.mono (subset_convexHull ℝ _)
  obtain ⟨j, hj⟩ := (convex_convexHull ℝ (s : Set E)).exists_subset_affineSubspace_of_subset_iUnion
    hne (fun j : Fin (n + 3) ↦ affineSpan ℝ (P.edgeVertices j : Set E)) hcover
  exact ((K.indep hs).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans hj)).trans
      ((Finset.card_insert_le _ _).trans (by simp))

/-- Exact polygon carrier germs determine degree two in the original finite complex. -/
theorem polygon_carrier_two_neighbors
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPK : P.boundary ℝ = K.space) :
    ∀ v, (K.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 2 := by
  intro v
  obtain ⟨u, w, hu, hw, huw, _, hlocal⟩ := P.exists_local_segment_pair hP hPi
    (hPK.symm.subset (K.vertices_subset_space v.property))
  exact K.ncard_neighborSet_eq_two_of_local_segments hK
    (fun s hs ↦ K.face_card_le_two_of_polygon_carrier P hPK.symm.subset hs)
    v.property hu hw huw.subset (by simpa only [hPK] using hlocal)

/-- A connected finite polygon carrier has a cyclic polygon using precisely its
original complex vertices, and its faces are exactly the cyclic singletons and edges. -/
theorem exists_exact_cyclic_polygon_of_polygon_carrier
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconn : IsConnected K.space)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPK : P.boundary ℝ = K.space) :
    ∃ (m : ℕ) (Q : Polygon E (m + 3)), Function.Injective Q ∧
      Q.HasSimplicialEdges ∧ range Q = K.vertices ∧ Q.boundary ℝ = K.space ∧
      (∀ s : Finset E, s ∈ K.faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {Q j, Q (finRotate (m + 3) j)}) ∧
      ∀ s : Finset E, (s ∈ K.faces ∧ s.card = 2) ↔
        ∃ j : Fin (m + 3), s = {Q j, Q (finRotate (m + 3) j)} := by
  classical
  have : Finite K.vertices := (K.finite_vertices_of_finite_faces hK).to_subtype
  let G := K.vertexAbstractComplex.edgeGraph
  obtain ⟨m, e, he⟩ := G.exists_cyclic_labels_of_two_neighbors
    (K.connected_edgeGraph_of_isConnected hK hconn)
    (K.polygon_carrier_two_neighbors hK P hP hPi hPK)
  let Q : Polygon E (m + 3) := ⟨fun j ↦ (e j : E)⟩
  have hQi : Function.Injective Q := fun j k hjk ↦ e.injective (Subtype.ext hjk)
  have hface (j : Fin (m + 3)) : {Q j, Q (finRotate (m + 3) j)} ∈ K.faces := by
    have h := ((he (e j) (e (j + 1))).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩).2
    change ({e j, e (j + 1)} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Q, finRotate_apply, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using h
  have hdim (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 2 :=
    K.face_card_le_two_of_polygon_carrier P hPK.symm.subset hs
  have hfaces (s : Finset E) : s ∈ K.faces ↔ s.Nonempty ∧
      ∃ j : Fin (m + 3), s ⊆ {Q j, Q (finRotate (m + 3) j)} := by
    constructor
    · intro hs
      refine ⟨K.nonempty_of_mem_faces hs, ?_⟩
      have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
      have hle := hdim s hs
      by_cases hs1 : s.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs1
        have hx : x ∈ K.vertices := hs
        obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
        refine ⟨j, Finset.singleton_subset_iff.mpr ?_⟩
        have hval : Q j = x := congrArg Subtype.val hj
        rw [← hval]
        exact Finset.mem_insert_self _ _
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
        have hx : x ∈ K.vertices := K.down_closed hs
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
        have hy : y ∈ K.vertices := K.down_closed hs
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (Finset.singleton_nonempty _)
        have hadj : G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
          refine ⟨fun h ↦ hxy (congrArg Subtype.val h), ?_⟩
          change ({(⟨x, hx⟩ : K.vertices), ⟨y, hy⟩} : Finset K.vertices).map
            (Function.Embedding.subtype _) ∈ K.faces
          simpa only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] using hs
        obtain ⟨j, hj⟩ := (he _ _).mp hadj
        refine ⟨j, ?_⟩
        rcases hj with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
        · have h0 : Q j = x := congrArg Subtype.val hj0
          have h1 : Q (finRotate _ j) = y := by simpa only [finRotate_apply] using congrArg Subtype.val hj1
          rw [h0, h1]
        · have h0 : Q j = y := congrArg Subtype.val hj0
          have h1 : Q (finRotate _ j) = x := by simpa only [finRotate_apply] using congrArg Subtype.val hj1
          rw [h0, h1, Finset.pair_comm x y]
    · rintro ⟨hne, j, hj⟩
      exact K.down_closed (hface j) hj hne
  have hboundary : Q.boundary ℝ = K.space := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      apply K.convexHull_subset_space (hface j)
      simpa only [Polygon.edgeSet, affineSegment_eq_segment, Finset.coe_pair,
        convexHull_pair, finRotate_apply] using hj
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨j, hj⟩ := ((hfaces s).mp hs).2
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [Q.edgeSet_eq_convexHull]
      simpa only [Polygon.edgeVertices, finRotate_apply, Finset.coe_pair] using
        convexHull_mono hj hxs
  have hQs : Q.HasSimplicialEdges := by
    intro j k
    simpa only [Q.edgeSet_eq_convexHull, Polygon.edgeVertices, finRotate_apply, Finset.coe_pair] using
      K.inter_subset_convexHull (hface j) (hface k)
  refine ⟨m, Q, hQi, hQs, ?_, hboundary, hfaces, ?_⟩
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hx
      obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  · intro s
    constructor
    · rintro ⟨hs, hcard⟩
      obtain ⟨j, hj⟩ := ((hfaces s).mp hs).2
      exact ⟨j, Finset.eq_of_subset_of_card_le hj (by
        rw [hcard]
        exact (Finset.card_insert_le _ _).trans (by simp))⟩
    · rintro ⟨j, rfl⟩
      refine ⟨hface j, Finset.card_pair ?_⟩
      apply hQi.ne
      intro h
      have h' : (1 : Fin (m + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
      have hv := congrArg Fin.val h'
      norm_num at hv

end Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

/-- The actual selected model circle has an exact cyclic order of its unchanged
vertices and edges. All original full affine chart stars are therefore retained. -/
theorem OrdinaryIntervalMarkedModel.exists_exact_model_circle_order
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : OrdinaryIntervalMarkedModel old i) {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (m : ℕ) (Q : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective Q ∧
      Q.HasSimplicialEdges ∧ range Q = (D.marks (.inr 2)).vertices ∧
      Q.boundary ℝ = (D.marks (.inr 2)).space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ (D.marks (.inr 2)).faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {Q j, Q (finRotate (m + 3) j)}) ∧
      ∀ s : Finset (D.sample → ℝ × V3),
        (s ∈ (D.marks (.inr 2)).faces ∧ s.card = 2) ↔
          ∃ j : Fin (m + 3), s = {Q j, Q (finRotate (m + 3) j)} := by
  classical
  obtain ⟨k, Q, hQi, hQ, hQs⟩ := D.exists_model_circle_polygon P hP hPi hPs
  obtain ⟨hPL, _, himage⟩ := D.selected_graph_finitePL
  have hconn : IsConnected (D.marks (.inr 2)).space := by
    rw [← himage]
    exact (old.connected i).image (D.graph ∘ f) hPL.continuousOn
  exact (D.marks (.inr 2)).exists_exact_cyclic_polygon_of_polygon_carrier
    (D.marks_full (.inr 2)).2.1 hconn Q hQ hQi hQs

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ModelDualContacts
section
set_option maxHeartbeats 1200000
/-!
# Dual contacts of the full cyclic model

The exact cyclic face order determines every whole dual-block intersection,
including the closing joint. Fullness rules out intersections of distinct
edge joints even for a triangular circle. See Hudson 1969, pp. 8--10, 58--63.
-/

set_option autoImplicit false
open Set Geometry

namespace Geometry.SimplicialComplex

private theorem cyclic_rotate_values {n : ℕ} (i : Fin (n + 3)) :
    (finRotate (n + 3) i).val = i.val + 1 ∨
      (i.val = n + 2 ∧ (finRotate (n + 3) i).val = 0) := by
  rw [coe_finRotate]
  split_ifs with h
  · right
    subst i
    exact ⟨rfl, rfl⟩
  · exact Or.inl rfl

private theorem cyclic_rotate_ne {n : ℕ} (i : Fin (n + 3)) :
    i ≠ finRotate (n + 3) i := by
  intro h
  have hv := congrArg Fin.val h
  have := cyclic_rotate_values i
  omega

private theorem cyclic_edge_subset_index
    {E : Type*} [DecidableEq E] {n : ℕ} (p : Fin (n + 3) → E)
    (hinj : Function.Injective p) {i j : Fin (n + 3)}
    (h : ({p i, p (finRotate (n + 3) i)} : Finset E) ⊆
      {p j, p (finRotate (n + 3) j)}) : i = j := by
  have h0 := h (Finset.mem_insert_self _ _)
  have h1 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at h0 h1
  rcases h0 with h0 | h0
  · exact h0
  rcases h1 with h1 | h1
  · have h0v := congrArg Fin.val h0
    have h1v := congrArg Fin.val h1
    have := cyclic_rotate_values i
    have := cyclic_rotate_values j
    omega
  · exact False.elim ((cyclic_rotate_ne i) (h0.trans h1.symm))

/-- A full cyclic subcomplex determines its whole dual contacts, complete-link
inclusions, all nonadjacent separations, disjoint joints and full carrier. -/
theorem full_cyclic_dual_contacts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 3) → E) (hinj : Function.Injective p)
    (hverts : range p = A.vertices)
    (hfaces : ∀ s : Finset E, s ∈ A.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    (∀ i, (K.barycentricDualBlock {p i}).space ∩
        (K.barycentricDualBlock {p (finRotate (n + 3) i)}).space =
      (K.barycentricDualBlock {p i, p (finRotate (n + 3) i)}).space) ∧
    (∀ i, (K.barycentricDualBlock {p i, p (finRotate (n + 3) i)}).space ⊆
        ((K.barycentricDualBlock {p i}).link (p i)).space ∧
      (K.barycentricDualBlock {p i, p (finRotate (n + 3) i)}).space ⊆
        ((K.barycentricDualBlock {p (finRotate (n + 3) i)}).link
          (p (finRotate (n + 3) i))).space) ∧
    (∀ i j, i ≠ j → j ≠ finRotate (n + 3) i → i ≠ finRotate (n + 3) j →
      Disjoint (K.barycentricDualBlock {p i}).space
        (K.barycentricDualBlock {p j}).space) ∧
    (∀ i j, i ≠ j →
      Disjoint (K.barycentricDualBlock {p i, p (finRotate (n + 3) i)}).space
        (K.barycentricDualBlock {p j, p (finRotate (n + 3) j)}).space) ∧
    (⋃ i, (K.barycentricDualBlock {p i}).space) =
      (K.barycentricNeighborhood A).space := by
  have hv (i) : p i ∈ A.vertices := hverts ▸ mem_range_self i
  have hstrict (a b : E) (hne : a ≠ b) : ({a} : Finset E) ⊂ {a, b} := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by simp, ?_⟩
    intro heq
    have hb : b ∈ ({a} : Finset E) := by rw [heq]; simp
    exact hne (Finset.mem_singleton.mp hb).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [K.barycentricDualBlock_space_inter, Finset.singleton_union]
  · intro i
    have hne := hinj.ne (cyclic_rotate_ne i)
    constructor
    · simpa only [Finset.centroid_singleton, id_eq] using
        space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset
          (hAK (hv i)) (hstrict _ _ hne))
    · simpa only [Finset.pair_comm (p (finRotate (n + 3) i)) (p i),
        Finset.centroid_singleton, id_eq] using
        space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset
          (hAK (hv (finRotate (n + 3) i))) (hstrict _ _ hne.symm))
  · intro i j hij hji hij'
    have hnot : {p i, p j} ∉ K.faces := by
      intro hs
      have hsA := hfull _ hs (by
        intro v hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> exact hv _)
      obtain ⟨k, hk⟩ := ((hfaces _).mp hsA).2
      have hi := hk (Finset.mem_insert_self _ _)
      have hj := hk (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact hij rfl
      · exact hji rfl
      · exact hij' rfl
      · exact hij rfl
    rw [disjoint_iff_inter_eq_empty, K.barycentricDualBlock_space_inter,
      Finset.singleton_union]
    exact K.barycentricDualBlock_space_eq_empty_of_not_face
      (Finset.insert_nonempty _ _) hnot
  · intro i j hij
    have hnot : ({p i, p (finRotate (n + 3) i)} ∪
        {p j, p (finRotate (n + 3) j)} : Finset E) ∉ K.faces := by
      intro hs
      have hsA := hfull _ hs (by
        intro v hv'
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with (rfl | rfl) | (rfl | rfl) <;> exact hv _)
      obtain ⟨k, hk⟩ := ((hfaces _).mp hsA).2
      have hik := cyclic_edge_subset_index p hinj (Finset.Subset.trans
        Finset.subset_union_left hk)
      have hjk := cyclic_edge_subset_index p hinj (Finset.Subset.trans
        Finset.subset_union_right hk)
      exact hij (hik.trans hjk.symm)
    rw [disjoint_iff_inter_eq_empty, K.barycentricDualBlock_space_inter]
    exact K.barycentricDualBlock_space_eq_empty_of_not_face
      (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))) hnot
  · rw [K.barycentricNeighborhood_space_eq_iUnion_dualBlocks, ← hverts]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hxi⟩
    · intro hx
      obtain ⟨v, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩

/-- The cyclic contacts in the internal-edge plus closing-edge indexing used by
the cyclic prism gluing theorem. The closing joint lies in both entire links. -/
theorem full_cyclic_dual_contacts_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 3) → E) (hinj : Function.Injective p)
    (hverts : range p = A.vertices)
    (hfaces : ∀ s : Finset E, s ∈ A.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    let B := fun i ↦ (K.barycentricDualBlock {p i}).space
    let J := fun i : Fin (n + 2) ↦
      (K.barycentricDualBlock {p i.castSucc, p i.succ}).space
    let Jclose := (K.barycentricDualBlock {p (Fin.last (n + 2)), p 0}).space
    (∀ i, B i.castSucc ∩ B i.succ = J i) ∧
    B 0 ∩ B (Fin.last (n + 2)) = Jclose ∧
    (∀ i, J i ⊆ ((K.barycentricDualBlock {p i.castSucc}).link (p i.castSucc)).space ∧
      J i ⊆ ((K.barycentricDualBlock {p i.succ}).link (p i.succ)).space) ∧
    (Jclose ⊆ ((K.barycentricDualBlock {p (Fin.last (n + 2))}).link
      (p (Fin.last (n + 2)))).space ∧
      Jclose ⊆ ((K.barycentricDualBlock {p 0}).link (p 0)).space) ∧
    (∀ i j, i.val + 1 < j.val → ¬ (i = 0 ∧ j = Fin.last (n + 2)) →
      Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
    (∀ i, Disjoint (J i) Jclose) ∧
    (⋃ i, B i) = (K.barycentricNeighborhood A).space := by
  obtain ⟨hcontact, hlink, hfar, hjoints, hcover⟩ :=
    K.full_cyclic_dual_contacts A hAK hfull p hinj hverts hfaces
  have hsucc (i : Fin (n + 2)) : finRotate (n + 3) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have hclose : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcover⟩
  · intro i
    simpa only [hsucc] using hcontact i.castSucc
  · simpa only [hclose, inter_comm] using hcontact (Fin.last (n + 2))
  · intro i
    simpa only [hsucc] using hlink i.castSucc
  · simpa only [hclose] using hlink (Fin.last (n + 2))
  · intro i j hij hclosing
    apply hfar i j
    · intro h
      have := congrArg Fin.val h
      omega
    · intro h
      have hv := congrArg Fin.val h
      have := cyclic_rotate_values i
      omega
    · intro h
      have hv := congrArg Fin.val h
      rcases cyclic_rotate_values j with hs | ⟨hl, hz⟩
      · omega
      · apply hclosing
        exact ⟨Fin.ext (by simpa only [Fin.val_zero] using hv.trans hz), Fin.ext hl⟩
  · intro i j hij
    have hij' : i.castSucc ≠ j.castSucc := by
      intro h
      exact hij (Fin.castSucc_injective _ h)
    simpa only [hsucc] using hjoints i.castSucc j.castSucc hij'
  · intro i
    have hne : i.castSucc ≠ Fin.last (n + 2) := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    simpa only [hsucc, hclose] using hjoints i.castSucc (Fin.last (n + 2)) hne

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PrismEndFibers
section
set_option maxHeartbeats 1200000
/-!
# Exact fibers at a prescribed tube joint

Two embedded prism blocks whose whole intersection is the prescribed
joint have only the fibers specified by their two complete end maps.
This applies to both internal joints and the closing monodromy joint.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)

/-- The literal shared joint and whole end maps determine every mixed fiber. -/
theorem signed_prism_joint_fiber_iff
    {E : Type*} [TopologicalSpace E] {B C J : Set E}
    {α β γ δ : ℝ} (u : Icc α β) (v : Icc γ δ)
    (left : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ B)
    (right : ↥(signedTubeDiamond ×ˢ Icc γ δ) ≃ₜ C)
    (G : signedTubeDiamond ≃ₜ J) (closing : signedTubeDiamond ≃ₜ signedTubeDiamond)
    (hcontact : B ∩ C = J)
    (hl : ∀ x : signedTubeDiamond,
      (left ⟨(x, u), x.property, u.property⟩ : E) = G (closing x))
    (hr : ∀ x : signedTubeDiamond,
      (right ⟨(x, v), x.property, v.property⟩ : E) = G x)
    (x : ↥(signedTubeDiamond ×ˢ Icc α β)) (y : ↥(signedTubeDiamond ×ˢ Icc γ δ)) :
    (left x : E) = right y ↔
      (x : P2 × ℝ).2 = u ∧ (y : P2 × ℝ).2 = v ∧
      (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1 := by
  have hlJ : (left x : E) ∈ J ↔ (x : P2 × ℝ).2 = u :=
    signed_prism_end_preimage u.property left (closing.trans G) hl x
  have hrJ : (right y : E) ∈ J ↔ (y : P2 × ℝ).2 = v :=
    signed_prism_end_preimage v.property right G hr y
  have hxform (hx : (x : P2 × ℝ).2 = u) : x =
      ⟨((x : P2 × ℝ).1, u),
        x.property.1, u.property⟩ := Subtype.ext (Prod.ext rfl hx)
  have hyform (hy : (y : P2 × ℝ).2 = v) : y =
      ⟨((y : P2 × ℝ).1, v),
        y.property.1, v.property⟩ := Subtype.ext (Prod.ext rfl hy)
  constructor
  · intro hxy
    have hx : (x : P2 × ℝ).2 = u := hlJ.mp
      (hcontact ▸ ⟨(left x).property, hxy.symm ▸ (right y).property⟩)
    have hy : (y : P2 × ℝ).2 = v := hrJ.mp
      (hcontact ▸ ⟨hxy ▸ (left x).property, (right y).property⟩)
    refine ⟨hx, hy, ?_⟩
    have hleft := hl ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hright := hr ⟨(y : P2 × ℝ).1, y.property.1⟩
    rw [← hxform hx] at hleft
    rw [← hyform hy] at hright
    exact congrArg Subtype.val (G.injective (Subtype.ext
      (hleft.symm.trans (hxy.trans hright))))
  · rintro ⟨hx, hy, hcoord⟩
    have hleft := hl ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hright := hr ⟨(y : P2 × ℝ).1, y.property.1⟩
    rw [← hxform hx] at hleft
    rw [← hyform hy] at hright
    exact hleft.trans ((congrArg (fun p : signedTubeDiamond ↦ (G p : E))
      (Subtype.ext hcoord)).trans hright.symm)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PrismCycle
section
set_option maxHeartbeats 1200000
/-!
# Finite PL pasting along a cyclic tube cut

Consecutive blocks agree on their entire common end disks. Their finite
PL maps paste on the closed cut cylinder even when the first and last
target blocks meet. The exact closing fiber is handled separately from
the internal source identifications.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)

/-- Paste the actual finite block maps on the complete cut cylinder.
No disjointness of the first and last target blocks is required. -/
theorem exists_signed_prism_cut_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, signedTubeDiamond ≃ₜ J e)
    (map : ∀ i, ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).IsFinitePL)
    (hupper : ∀ (e : Fin (n + 1)) (x : signedTubeDiamond),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (hlower : ∀ (e : Fin (n + 1)) (x : signedTubeDiamond),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x) :
    ∃ τ : P2 × ℝ → E,
      FinitePiecewiseAffineOn τ (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ∧
      (∀ i (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ))), τ x = map i x) ∧
      τ '' (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) = ⋃ i, B i := by
  classical
  let S := fun i : Fin (n + 2) ↦ signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)
  have hagree (i j : Fin (n + 2)) (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j) :
      (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    suffices hordered : ∀ i j : Fin (n + 2), i < j → ∀ x : P2 × ℝ,
        ∀ hi : x ∈ S i, ∀ hj : x ∈ S j, (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hordered i j hij x hi hj
      · rfl
      · exact (hordered j i hji x hj hi).symm
    intro i j hij x hi hj
    have hnext : i.val + 1 = j.val := by
      by_contra hne
      have hlt : t i.succ < t j.castSucc := ht (by change i.val + 1 < j.val; omega)
      exact (not_lt_of_ge (hi.2.2.trans' hj.2.1)) hlt
    obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 1), e.castSucc = i ∧ e.succ = j := by
      exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
    subst i
    subst j
    have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
    have hx : x.2 = t e.castSucc.succ := le_antisymm hi.2.2 (htime ▸ hj.2.1)
    let y : signedTubeDiamond := ⟨x.1, hi.1⟩
    have hleft : (⟨x, hi⟩ : S e.castSucc) =
        ⟨(y, t e.castSucc.succ), y.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl hx)
    have hright : (⟨x, hj⟩ : S e.succ) =
        ⟨(y, t e.succ.castSucc), y.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ :=
      Subtype.ext (Prod.ext rfl (hx.trans (congrArg t htime)))
    rw [hleft, hright, hupper, hlower]
  let τ : P2 × ℝ → E := fun x ↦ if hx : x ∈ ⋃ i, S i then
    map (mem_iUnion.mp hx).choose ⟨x, (mem_iUnion.mp hx).choose_spec⟩ else 0
  have hval (i : Fin (n + 2)) (x : S i) : τ x = map i x := by
    have hx : (x : P2 × ℝ) ∈ ⋃ i, S i := mem_iUnion.mpr ⟨i, x.property⟩
    dsimp only [τ]
    rw [dif_pos hx]
    exact hagree _ i x _ x.property
  have hPL (i : Fin (n + 2)) : FinitePiecewiseAffineOn τ (S i) := by
    obtain ⟨g, hg, hgval⟩ := hmap i
    exact hg.congr (fun x hx ↦ (hgval ⟨x, hx⟩).symm.trans (hval i ⟨x, hx⟩).symm)
  have hsource : (⋃ i, S i) = signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hi.1, (ht.monotone (Fin.zero_le _)).trans hi.2.1,
        hi.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hx
      obtain ⟨i, hi⟩ := ht.monotone.exists_mem_consecutive_Icc hx.2
      exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  refine ⟨τ, hsource ▸ FinitePiecewiseAffineOn.iUnion hPL, hval, ?_⟩
  rw [← hsource]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hval i ⟨x, hi⟩]
    exact mem_iUnion.mpr ⟨i, (map i ⟨x, hi⟩).property⟩
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let x := (map i).symm ⟨y, hi⟩
    exact ⟨x, mem_iUnion.mpr ⟨i, x.property⟩,
      (hval i x).trans (congrArg Subtype.val ((map i).apply_symm_apply ⟨y, hi⟩))⟩

/-- Exact cyclic block contacts construct the whole periodic tube map.
Its only nontrivial fibers are the prescribed closing identification. -/
theorem exists_signed_prism_cycle_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, signedTubeDiamond ≃ₜ J e)
    (map : ∀ i, ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).IsFinitePL)
    (hcontact : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (hupper : ∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (hlower : ∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x)
    (Jclose : Set E) (Gclose : signedTubeDiamond ≃ₜ Jclose)
    (closing : signedTubeDiamond ≃ₜ signedTubeDiamond)
    (hclose : B 0 ∩ B (Fin.last (n + 2)) = Jclose)
    (hfirst : ∀ x : signedTubeDiamond,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩ : E) =
          Gclose (closing x))
    (hlast : ∀ x : signedTubeDiamond,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = Gclose x)
    (hfar : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ τ : P2 × ℝ → E,
      FinitePiecewiseAffineOn τ (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ))), τ x = map i x) ∧
      τ '' (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = t 0 ∧ (x : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            (closing ⟨(y : P2 × ℝ).1, y.property.1⟩ : P2) = (x : P2 × ℝ).1) := by
  obtain ⟨τ, hτ, hval, himage⟩ := exists_signed_prism_cut_map t ht B J G map hmap hupper hlower
  let S := fun i : Fin (n + 3) ↦ signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)
  have hordered (i j : Fin (n + 3)) (hij : i < j) (x : S i) (y : S j)
      (hxy : (map i x : E) = map j y) :
      (x : P2 × ℝ) = y ∨
        ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
          (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1) := by
    by_cases hnext : i.val + 1 = j.val
    · obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 2), e.castSucc = i ∧ e.succ = j := by
        exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
      subst i
      subst j
      have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have h := (signed_prism_joint_fiber_iff
        ⟨t e.castSucc.succ, (ht Fin.castSucc_lt_succ).le, le_rfl⟩
        ⟨t e.succ.castSucc, le_rfl, (ht Fin.castSucc_lt_succ).le⟩
        (map e.castSucc) (map e.succ) (G e) (Homeomorph.refl _)
        (hcontact e) (hupper e) (hlower e) x y).mp hxy
      exact Or.inl (Prod.ext h.2.2 (h.1.trans ((congrArg t htime).trans h.2.1.symm)))
    · by_cases hwrap : i = 0 ∧ j = Fin.last (n + 2)
      · obtain ⟨rfl, rfl⟩ := hwrap
        exact Or.inr ((signed_prism_joint_fiber_iff
          ⟨t 0, le_rfl, (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩
          ⟨t (Fin.last (n + 3)), (ht Fin.castSucc_lt_succ).le, le_rfl⟩
          (map 0) (map (Fin.last (n + 2))) Gclose closing hclose hfirst hlast x y).mp hxy)
      · have hgap : i.val + 1 < j.val := by omega
        exact (disjoint_left.mp (hfar i j hgap hwrap) (map i x).property
          (hxy.symm ▸ (map j y).property)).elim
  have hτfirst (x : signedTubeDiamond) : τ (x, t 0) = Gclose (closing x) :=
    (hval 0 ⟨(x, t 0), x.property, le_rfl,
      (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩).trans (hfirst x)
  have hτlast (x : signedTubeDiamond) : τ (x, t (Fin.last (n + 3))) = Gclose x :=
    (hval (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
      (ht Fin.castSucc_lt_succ).le, le_rfl⟩).trans (hlast x)
  have hclosing (x y : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))))
      (hx : (x : P2 × ℝ).2 = t 0) (hy : (y : P2 × ℝ).2 = t (Fin.last (n + 3)))
      (hcoord : (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1) :
      τ x = τ y := by
    have hleft := hτfirst ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hright := hτlast ⟨(y : P2 × ℝ).1, y.property.1⟩
    have hxform : (x : P2 × ℝ) = ((x : P2 × ℝ).1, t 0) := Prod.ext rfl hx
    have hyform : (y : P2 × ℝ) = ((y : P2 × ℝ).1, t (Fin.last (n + 3))) := Prod.ext rfl hy
    rw [← hxform] at hleft
    rw [← hyform] at hright
    exact hleft.trans ((congrArg (fun z : signedTubeDiamond ↦ (Gclose z : E))
      (Subtype.ext hcoord)).trans hright.symm)
  refine ⟨τ, hτ, hval, himage, ?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨i, hi⟩ := ht.monotone.exists_mem_consecutive_Icc x.property.2
    obtain ⟨j, hj⟩ := ht.monotone.exists_mem_consecutive_Icc y.property.2
    let xi : S i := ⟨x, x.property.1, hi⟩
    let yj : S j := ⟨y, y.property.1, hj⟩
    have heq : (map i xi : E) = map j yj :=
      (hval i xi).symm.trans (hxy.trans (hval j yj))
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases hordered i j hij xi yj heq with hsame | hwrap
      · exact Or.inl (Subtype.ext hsame)
      · exact Or.inr (Or.inl hwrap)
    · have hsame : xi = yj := (map i).injective (Subtype.ext heq)
      exact Or.inl (Subtype.ext (congrArg (fun z : S i ↦ (z : P2 × ℝ)) hsame))
    · rcases hordered j i hji yj xi heq.symm with hsame | hwrap
      · exact Or.inl (Subtype.ext hsame.symm)
      · exact Or.inr (Or.inr hwrap)
  · rintro (rfl | ⟨hx, hy, hcoord⟩ | ⟨hy, hx, hcoord⟩)
    · rfl
    · exact hclosing x y hx hy hcoord
    · exact (hclosing y x hy hx hcoord).symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.CyclicFrames
section
set_option maxHeartbeats 1200000
/-!
# Construct the closing signed frame of a cyclic tube

Propagating frames through the cut chain fixes every internal joint.
The two remaining incident frames determine an explicit coordinate
reflection at the closing joint; no closing compatibility is assumed.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

/-- The four incident frames determine the literal closing reflection. -/
def signedCycleClosingFrame (first last frameFirst frameLast : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i ↦ signedTubeReindex (frameLast i)
    (signedTubeReindex (last i) (signedTubeReindex (first i) (frameFirst i)))

theorem signedCycleClosingFrame_agreement
    (first last frameFirst frameLast : Fin 2 → Bool) (x : signedTubeDiamond) :
    signedTubeDiamondReflection last (signedTubeDiamondReflection frameLast
      (signedTubeDiamondReflection (signedCycleClosingFrame first last frameFirst frameLast) x)) =
      signedTubeDiamondReflection first (signedTubeDiamondReflection frameFirst x) := by
  simp only [signedTubeDiamondReflection_comp]
  congr 1
  apply congrArg signedTubeDiamondReflection
  funext i
  dsimp only [signedCycleClosingFrame]
  cases first i <;> cases last i <;> cases frameFirst i <;> cases frameLast i <;> rfl

/-- Construct every propagated frame and the actual closing identification. -/
theorem exists_signed_cycle_frames (n : ℕ)
    (left right : Fin (n + 2) → Fin 2 → Bool)
    (first last initial : Fin 2 → Bool) :
    ∃ (frame : Fin (n + 3) → Fin 2 → Bool) (closing : Fin 2 → Bool),
      frame 0 = initial ∧
      (∀ (e : Fin (n + 2)) (i : Fin 2),
        signedTubeReindex (left e i) (frame e.castSucc i) =
          signedTubeReindex (right e i) (frame e.succ i)) ∧
      closing = signedCycleClosingFrame first last (frame 0) (frame (Fin.last (n + 2))) ∧
      ∀ x : signedTubeDiamond,
        signedTubeDiamondReflection last (signedTubeDiamondReflection (frame (Fin.last (n + 2)))
          (signedTubeDiamondReflection closing x)) =
            signedTubeDiamondReflection first (signedTubeDiamondReflection (frame 0) x) := by
  obtain ⟨frame, h0, hframe⟩ := exists_signed_path_frames (n + 1) left right initial
  exact ⟨frame, signedCycleClosingFrame first last (frame 0) (frame (Fin.last (n + 2))),
    h0, hframe, rfl, signedCycleClosingFrame_agreement _ _ _ _⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.CyclicTubeMap
section
set_option maxHeartbeats 1200000
/-!
# Assemble a cyclic tube from its original incident frames

All internal joint maps are used unchanged. Propagated coordinate
reflections align the block ends, and the remaining incident frames
construct the closing reflection and the exact global fiber relation.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)

/-- The finite cyclic block family constructs its whole tube and monodromy;
neither the closing reflection nor a globally compatible framing is supplied. -/
theorem exists_signed_cyclic_tube_of_incident_frames
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, signedTubeDiamond ≃ₜ J e) (hG : ∀ e, (G e).IsFinitePL)
    (map : ∀ i, ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).IsFinitePL)
    (left right : Fin (n + 2) → Fin 2 → Bool) (first last initial : Fin 2 → Bool)
    (hcontact : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (hupper : ∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          G e (signedTubeDiamondReflection (left e) x))
    (hlower : ∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
          G e (signedTubeDiamondReflection (right e) x))
    (Jclose : Set E) (Gclose : signedTubeDiamond ≃ₜ Jclose)
    (hclose : B 0 ∩ B (Fin.last (n + 2)) = Jclose)
    (hfirst : ∀ x : signedTubeDiamond,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩ : E) =
          Gclose (signedTubeDiamondReflection first x))
    (hlast : ∀ x : signedTubeDiamond,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          Gclose (signedTubeDiamondReflection last x))
    (hfar : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ (frame : Fin (n + 3) → Fin 2 → Bool) (closing : Fin 2 → Bool) (τ : P2 × ℝ → E),
      frame 0 = initial ∧
      closing = signedCycleClosingFrame first last (frame 0) (frame (Fin.last (n + 2))) ∧
      FinitePiecewiseAffineOn τ (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ))),
        τ x = map i (signedTubePrismReparametrization
          (signedTubeDiamondReflection (frame i)) (t i.castSucc) (t i.succ) x)) ∧
      τ '' (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            signedTubeReflection closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = t 0 ∧ (x : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            signedTubeReflection closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1) := by
  obtain ⟨frame, closing, h0, hframe, hclosing, hclosingValue⟩ :=
    exists_signed_cycle_frames n left right first last initial
  let maps := fun i ↦ (signedTubePrismReparametrization
    (signedTubeDiamondReflection (frame i)) (t i.castSucc) (t i.succ)).trans (map i)
  have hmaps (i) : (maps i).IsFinitePL :=
    (signedTubePrismReparametrization_isFinitePL
      (signedTubeDiamondReflection_isFinitePL (hG 0) (frame i)) (ht Fin.castSucc_lt_succ)).trans
        (hmap i)
  let joint := fun e ↦ ((signedTubeDiamondReflection (frame e.castSucc)).trans
    (signedTubeDiamondReflection (left e))).trans (G e)
  have hu (e) (x : signedTubeDiamond) :
      (maps e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = joint e x :=
    hupper e (signedTubeDiamondReflection (frame e.castSucc) x)
  have hl (e) (x : signedTubeDiamond) :
      (maps e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = joint e x := by
    exact (hlower e (signedTubeDiamondReflection (frame e.succ) x)).trans
      (congrArg Subtype.val (signedTubeDiamondReflection_incident_agreement
        (G e) (left e) (right e) (frame e.castSucc) (frame e.succ) (hframe e) x)).symm
  let closeJoint := ((signedTubeDiamondReflection (frame (Fin.last (n + 2)))).trans
    (signedTubeDiamondReflection last)).trans Gclose
  have hfirst' (x : signedTubeDiamond) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩ : E) =
          closeJoint (signedTubeDiamondReflection closing x) := by
    exact (hfirst (signedTubeDiamondReflection (frame 0) x)).trans
      (congrArg (fun z : signedTubeDiamond ↦ (Gclose z : E)) (hclosingValue x)).symm
  have hlast' (x : signedTubeDiamond) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = closeJoint x :=
    hlast (signedTubeDiamondReflection (frame (Fin.last (n + 2))) x)
  obtain ⟨τ, hτ, hval, himage, hfib⟩ := exists_signed_prism_cycle_map t ht B J joint maps
    hmaps hcontact hu hl Jclose closeJoint (signedTubeDiamondReflection closing)
      hclose hfirst' hlast' hfar
  exact ⟨frame, closing, τ, h0, hclosing, hτ, hval, himage, hfib⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PairedTube
section
set_option maxHeartbeats 1200000
/-!
# The actual paired-circle dual tube

The selected model supplies the cyclic order, shared edge diamonds and
incident vertex charts. Interior containment identifies the region mark
with the whole model complex before the blocks are assembled.
-/

set_option autoImplicit false
open Set Metric Geometry Geometry.SimplicialComplex Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

private theorem dualBlock_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : SimplicialComplex ℝ E) [hK : Fintype K.faces] [hL : Fintype L.faces]
    (h : K = L) (s : Finset E) : K.barycentricDualBlock s = L.barycentricDualBlock s := by
  subst L
  have hi : hK = hL := Subsingleton.elim _ _
  cases hi
  rfl

/-- Translate the height of an actual unit diamond block without changing any
transverse parameter. -/
theorem exists_translated_unit_diamond_block
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (map : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) ≃ₜ B)
    (hmap : map.IsFinitePL) (a : ℝ) :
    ∃ shifted : ↥(signedTubeDiamond ×ˢ Icc a (a + 1)) ≃ₜ B,
      shifted.IsFinitePL ∧ ∀ x,
        (shifted x : E) = map ⟨((x : P2 × ℝ).1, (x : P2 × ℝ).2 - a),
          x.property.1, by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩ := by
  let shift : (P2 × ℝ) →ᴬ[ℝ] (P2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.prod
      ((ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (P2 × ℝ) a)
  have hval (x : P2 × ℝ) : shift x = (x.1, x.2 + a) := rfl
  have hinj : Function.Injective shift := by
    intro x y h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    exact Prod.ext h0 (add_right_cancel h1)
  have himage : shift '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) =
      signedTubeDiamond ×ˢ Icc a (a + 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, by change a ≤ y.2 + a; linarith [hy.2.1],
        by change y.2 + a ≤ a + 1; linarith [hy.2.2]⟩
    · intro hx
      refine ⟨(x.1, x.2 - a), ⟨hx.1, ?_, ?_⟩, ?_⟩
      · linarith [hx.2.1]
      · linarith [hx.2.2]
      · simp [hval]
  have hmap' := hmap
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hmap'
  have hshift : FinitePiecewiseAffineOn shift (signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.affineOnFaces_affine shift⟩
  have he := hshift.exists_homeomorph_image hinj.injOn
  rw [himage] at he
  obtain ⟨e, he, heval⟩ := he
  refine ⟨e.symm.trans map, he.symm.trans hmap, ?_⟩
  intro x
  apply congrArg (fun z ↦ (map z : E))
  apply Subtype.ext
  have hv := heval (e.symm x)
  rw [e.apply_symm_apply] at hv
  have hv0 := congrArg Prod.fst hv
  have hv1 := congrArg Prod.snd hv
  exact Prod.ext hv0.symm (by change (e.symm x : P2 × ℝ).2 = x.val.2 - a; change x.val.2 = (e.symm x : P2 × ℝ).2 + a at hv1; linarith)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- For an interior paired model the full region mark is literally the whole
complex, including all faces and hence all of its dual blocks. -/
theorem OrdinaryIntervalMarkedModel.region_eq_complex_of_core_interior
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R) :
    D.marks (.inl false) = D.complex := by
  classical
  apply le_antisymm (D.marks_full (.inl false)).1
  intro s hs
  apply (D.marks_full (.inl false)).2.2 s hs
  intro v hv
  have hvK : v ∈ D.complex.vertices :=
    D.complex.down_closed hs (by simpa using hv) (Finset.singleton_nonempty _)
  have hvR : v ∈ (D.marks (.inl false)).space :=
    (D.mem_mark_image D.region_image v (D.complex.vertices_subset_space hvK)).mpr
      (interior_subset (hcore (D.inverse v).property))
  obtain ⟨t, ht, hvt⟩ := mem_space_iff.mp hvR
  have hvt' : v ∈ t := (D.complex.vertex_mem_convexHull_iff hvK
    ((D.marks_full (.inl false)).1 ht)).mp hvt
  exact (D.marks (.inl false)).down_closed ht
    (by simpa using hvt') (Finset.singleton_nonempty _)

/-- Actual selected charts and one common diamond for every original selected
edge, with both incident coordinate sign correspondences retained. -/
theorem OrdinaryIntervalMarkedModel.exists_circle_joint_family
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    let Edge := {s : Finset (D.sample → ℝ × V3) //
      s ∈ (D.marks (.inr 2)).faces ∧ s.card = 2}
    ∃ (B : (D.marks (.inr 2)).vertices → OpenPartialHomeomorph X V3)
      (G : ∀ s : Edge, signedTubeDiamond ≃ₜ (D.complex.barycentricDualBlock s).space)
      (eta : ∀ (s : Edge) (v : (D.marks (.inr 2)).vertices),
        (v : D.sample → ℝ × V3) ∈ (s : Finset (D.sample → ℝ × V3)) → Fin 2 → Bool),
      (∀ p : (D.marks (.inr 2)).vertices,
        MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space (B p).source ∧
        (D.complex.closedStar p).AffineOnFaces (fun z ↦ B p (D.inverse z)) ∧
        (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
          y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
        ∀ j : Fin 2, ∀ y ∈ (B p).source,
          y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0) ∧
      (∀ p, (B p).source ⊆ interior R ∨
        (∀ y ∈ (B p).source, y ∈ R ↔ 0 ≤ B p y 2) ∧
        ∀ y ∈ (B p).source, y ∈ frontier R ↔ B p y 2 = 0) ∧
      (∀ s, (G s).IsFinitePL) ∧
      (∀ s, (G s ⟨(0, 0), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
          (s : Finset (D.sample → ℝ × V3)).centroid ℝ id) ∧
      ∀ (s : Edge) (v : (D.marks (.inr 2)).vertices) (hv : (v : D.sample → ℝ × V3) ∈
        (s : Finset (D.sample → ℝ × V3))) eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔
          (G s x : D.sample → ℝ × V3) ∈ signedCoordinateSector
            (D.complex.barycentricDualBlock s).space
            (fun j z ↦ B v (D.inverse z) j.castSucc) (eta s v hv) eps delta := by
  classical
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.marks_full j).2.1.fintype
  have hAR : f '' old.pieces i ⊆ R :=
    fun y hy ↦ interior_subset (hcore (interior_subset (D.core_neighborhood hy)))
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    have hzero : (f '' old.pieces i) ∩ frontier R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (disjoint_interior_frontier.notMem_of_mem_left
        (hcore (interior_subset (D.core_neighborhood hy.1)))) hy.2
    rw [hzero]
    exact finite_empty
  have harc (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    simpa only [D.selected_source] using D.mem_mark_image (D.marks_image 2) z hz
  choose point hmap hface using fun p : (D.marks (.inr 2)).vertices ↦
    D.selected_stars p p.property
  let B (p : (D.marks (.inr 2)).vertices) := D.charts (point p)
  have hB (p : (D.marks (.inr 2)).vertices) :
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space (B p).source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ B p (D.inverse z)) ∧
      (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
        y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ j : Fin 2, ∀ y ∈ (B p).source,
        y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0 := by
    refine ⟨hmap p, hface p, D.chart_axis (point p), ?_⟩
    intro j y hy
    fin_cases j
    · exact (D.chart_left (point p) y hy).trans and_comm
    · exact (D.chart_right (point p) y hy).trans and_comm
  obtain ⟨G, eta, hG, hcenter, heta⟩ := exists_original_signed_tube_joint_family
    D.core_neighborhood hAR hAF (fun j : Fin 2 ↦ f '' (D.source j.castSucc).space)
    D.complex D.graph D.graph_continuous D.homeomorph D.homeomorph_value
    D.inverse D.inverse_value D.inverse_PL D.marks
    (fun j ↦ (D.marks_full j).1) (fun j ↦ (D.marks_full j).2.2)
    (.inl false) (.inl true) (.inr 2) (fun j : Fin 2 ↦ .inr j.castSucc)
    (D.mem_mark_image D.region_image) (D.mem_mark_image D.frontier_image) harc
    (fun j ↦ D.mem_mark_image (D.marks_image j.castSucc)) B (by
      convert hB using 1
      have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
          Classical.decEq _ := Subsingleton.elim _ _
      rw [hdec])
  exact ⟨B, G, eta, hB, fun p ↦ D.chart_region (point p), hG, hcenter, heta⟩

/-- Constructed unit blocks with the same actual diamond at every shared edge. -/
structure PairedCircleBlockData (D : OrdinaryIntervalMarkedModel old i)
    [Fintype D.complex.faces] {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3) where
  joint : ∀ j, signedTubeDiamond ≃ₜ
    (D.complex.barycentricDualBlock {p j, p (finRotate (n + 3) j)}).space
  jointPL : ∀ j, (joint j).IsFinitePL
  left : Fin (n + 3) → Fin 2 → Bool
  right : Fin (n + 3) → Fin 2 → Bool
  map : ∀ j, ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) ≃ₜ
    (D.complex.barycentricDualBlock {p j}).space
  mapPL : ∀ j, (map j).IsFinitePL
  lower : ∀ j (x : signedTubeDiamond),
    (map j ⟨(x, 0), x.property, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) =
      joint ((finRotate (n + 3)).symm j) (signedTubeDiamondReflection (left j) x)
  upper : ∀ j (x : signedTubeDiamond),
    (map j ⟨(x, 1), x.property, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) =
      joint j (signedTubeDiamondReflection (right j) x)
  sheets : ∀ j k (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
    (x : P2 × ℝ).1 ∈ signedTubeSheet k ↔
      (map j x : D.sample → ℝ × V3) ∈ (D.marks (.inr k.castSucc)).space
  axis : ∀ j (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
    (x : P2 × ℝ).1 = (0, 0) ↔
      (map j x : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space

/-- Construct all cyclic blocks from the original polygon component and the
actual shared joint maps. No local axis parameter or incident map is supplied. -/
theorem OrdinaryIntervalMarkedModel.exists_circle_block_data
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (n : ℕ) (p : Fin (n + 3) → D.sample → ℝ × V3),
      Function.Injective p ∧ range p = (D.marks (.inr 2)).vertices ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ (D.marks (.inr 2)).faces ↔
        s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      Nonempty (PairedCircleBlockData D p) := by
  classical
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.marks_full j).2.1.fintype
  obtain ⟨n, p, hpi, _, hpv, _, hpf, _⟩ := D.exists_exact_model_circle_order P hP hPi hPs
  obtain ⟨B, G, eta, hB, hregion, hG, hcenter, hquarter⟩ := D.exists_circle_joint_family hcore
  have hreg := D.region_eq_complex_of_core_interior hcore
  have hnext (j : Fin (n + 3)) : j ≠ finRotate (n + 3) j := by
    intro h
    have h' : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val h'
    norm_num at this
  let vertex (j : Fin (n + 3)) : (D.marks (.inr 2)).vertices :=
    ⟨p j, hpv ▸ mem_range_self j⟩
  let Edge := {s : Finset (D.sample → ℝ × V3) //
    s ∈ (D.marks (.inr 2)).faces ∧ s.card = 2}
  let edge (j : Fin (n + 3)) : Edge :=
    ⟨{p j, p (finRotate (n + 3) j)},
      (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
      Finset.card_pair (hpi.ne (hnext j))⟩
  have hAR : f '' old.pieces i ⊆ R :=
    fun y hy ↦ interior_subset (hcore (interior_subset (D.core_neighborhood hy)))
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    apply (finite_empty : (∅ : Set X).Finite).subset
    rintro y ⟨hy, hyf⟩
    exact False.elim ((disjoint_interior_frontier.notMem_of_mem_left
      (hcore (interior_subset (D.core_neighborhood hy)))) hyf)
  have harc (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    simpa only [D.selected_source] using D.mem_mark_image (D.marks_image 2) z hz
  have hjointDisj := (D.complex.full_cyclic_dual_contacts (D.marks (.inr 2))
    (D.marks_full (.inr 2)).1 (D.marks_full (.inr 2)).2.2 p hpi hpv hpf).2.2.2.1
  let incident (j : Fin (n + 3)) (side : Bool) :=
    if side then j else (finRotate (n + 3)).symm j
  have hincident (j : Fin (n + 3)) (side : Bool) :
      (vertex j : D.sample → ℝ × V3) ∈ (edge (incident j side) : Finset _) := by
    cases side <;> simp [vertex, edge, incident]
  let sign (j : Fin (n + 3)) (side : Bool) :=
    eta (edge (incident j side)) (vertex j) (hincident j side)
  have hblock (j : Fin (n + 3)) :
      ∃ map : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) ≃ₜ
        (D.complex.barycentricDualBlock {p j}).space,
        map.IsFinitePL ∧
        (∀ side (x : signedTubeDiamond),
          (map ⟨(x, if side then 1 else 0), x.property, by cases side <;> norm_num⟩ :
            D.sample → ℝ × V3) = G (edge (incident j side))
              (signedTubeDiamondReflection (sign j side) x)) ∧
        (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
          (x : P2 × ℝ).1 ∈ signedTubeSheet k ↔
            (map x : D.sample → ℝ × V3) ∈ (D.marks (.inr k.castSucc)).space) ∧
        ∀ x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1),
          (x : P2 × ℝ).1 = (0, 0) ↔
            (map x : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space := by
    have hne : (finRotate (n + 3)).symm j ≠ j := by
      intro h
      exact hnext j (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 3)) h)
    have hdisj := hjointDisj ((finRotate (n + 3)).symm j) j hne
    have hdisj' : Disjoint
        (D.complex.barycentricDualBlock (edge (incident j false))).space
        (D.complex.barycentricDualBlock (edge (incident j true))).space := by
      simpa only [edge, incident, Bool.false_eq_true, ↓reduceIte] using hdisj
    have hvfr : (D.inverse (vertex j) : X) ∉ frontier R :=
      disjoint_interior_frontier.notMem_of_mem_left (hcore (D.inverse (vertex j)).property)
    let s : Bool → Finset (D.sample → ℝ × V3) := fun side ↦ edge (incident j side)
    let Gj : ∀ side : Bool, signedTubeDiamond ≃ₜ
        (D.complex.barycentricDualBlock (s side)).space :=
      fun side ↦ G (edge (incident j side))
    obtain ⟨b, map, hb, hb0, hb1, hm, hend, haxis, hquarter', haxis', hsheet⟩ :=
      exists_original_local_interior_block_map D.core_neighborhood hAR hAF
        (fun k : Fin 2 ↦ f '' (D.source k.castSucc).space)
        D.complex D.graph D.graph_continuous D.homeomorph D.homeomorph_value
        D.inverse D.inverse_value D.inverse_PL D.marks
        (fun k ↦ (D.marks_full k).1) (fun k ↦ (D.marks_full k).2.2)
        (.inl false) (.inl true) (.inr 2) (fun k : Fin 2 ↦ .inr k.castSucc)
        (D.mem_mark_image D.region_image) (D.mem_mark_image D.frontier_image) harc
        (fun k ↦ D.mem_mark_image (D.marks_image k.castSucc)) B (by
          convert hB using 1
          have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
              Classical.decEq _ := Subsingleton.elim _ _
          rw [hdec])
        (vertex j) hvfr (hregion (vertex j))
        s
        (fun side ↦ (edge (incident j side)).property.1)
        (fun side ↦ (edge (incident j side)).property.2) (hincident j)
        (by exact hdisj') Gj
        (fun side ↦ hG (edge (incident j side))) (sign j)
        (fun side ↦ hquarter (edge (incident j side)) (vertex j) (hincident j side))
        (fun side ↦ hcenter (edge (incident j side)))
    have hcarrier := congrArg SimplicialComplex.space
      (dualBlock_congr _ _ hreg {(vertex j : D.sample → ℝ × V3)})
    let map' := (Homeomorph.setCongr rfl).trans (map.trans (Homeomorph.setCongr hcarrier))
    refine ⟨map', hm.setCongr rfl hcarrier, hend, hsheet, ?_⟩
    intro x
    exact (haxis' x).trans (and_iff_right (hcarrier ▸ (map x).property))
  choose map hmap hend hsheet haxis using hblock
  refine ⟨n, p, hpi, hpv, hpf, ⟨{
    joint := fun j ↦ G (edge j)
    jointPL := fun j ↦ hG (edge j)
    left := fun j ↦ sign j false
    right := fun j ↦ sign j true
    map := map
    mapPL := hmap
    lower := fun j x ↦ hend j false x
    upper := fun j x ↦ hend j true x
    sheets := hsheet
    axis := haxis }⟩⟩

end PoincareMT.M76.Dehn
end
