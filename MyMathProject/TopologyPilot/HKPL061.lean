-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL044
import MyMathProject.TopologyPilot.HKPL050
import MyMathProject.TopologyPilot.HKPL051
import MyMathProject.TopologyPilot.HKPL056
import MyMathProject.TopologyPilot.HKPL060

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentStripMonodromy
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Actual local branch inverses construct the two source cuts, whose
planar geometry forces the computed monodromy to be an exchange with
equal signs. No source strip or monodromy classification is supplied. -/
theorem ComponentBranchModel.exists_self_paired_source_strips
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hself : old.mate i = i) (hcore : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (L : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hL : ∀ k, (L k).faces.Finite) (hLK : ∀ k, (L k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → V2) (C : ∀ k, RawCrossingChart e f R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (L k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (hsigma : ∀ k : Fin (n + 2), FinitePiecewiseAffineOn sigma
      (signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ)) (L k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (hcoords : ∀ k j z, z ∈ signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ signedTubeSheet j))
    (closing : SignedAxisPermutation)
    (hfib : ∀ z w : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (haxis : ∀ z ∈ signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (haxisimage : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    closing.swap = true ∧ closing.sign 0 = closing.sign 1 ∧
    ∃ phi : Fin 2 → P2 → V2,
      (∀ j, FinitePiecewiseAffineOn (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ D2 ∧ f (phi j z) = (D.inverse (sigma (signedSheetStripMap j z)) : X) ∧
          D.graph (f (phi j z)) = sigma (signedSheetStripMap j z)) ∧
      (D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z ∈ old.pieces i ↔ z.1 = 0)) ∧
      (∀ j u, u ∈ Icc (-1 : ℝ) 1 →
        phi j (u, t 0) = phi (closing.index j)
          ((if closing.sign j.rev then u else -u), t (Fin.last (n + 2)))) ∧
      (∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
          (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2)) ∧ k = closing.index j ∧
            w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
          (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)) ∧ j = closing.index k ∧
            z.1 = (if closing.sign k.rev then w.1 else -w.1)))) ∧
      ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
        doubleLocusOn f D2) = old.pieces i := by
  obtain ⟨phi, hPL, hvalue, _hbranch, hsep, hwhole, hunique⟩ :=
    D.exists_cut_source_strips hcore t ht L hL hLK x y C hLC sigma hsigma himage label hcoords
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have hclosing (z : P2) (hz : z ∈ signedTubeDiamond) :
      sigma (z, t 0) = sigma (closing.linear z, t (Fin.last (n + 2))) :=
    (hfib ⟨(z, t 0), hz, le_rfl, hab.le⟩
      ⟨(closing.linear z, t (Fin.last (n + 2))), (closing.mem_diamond z).mp hz, hab.le, le_rfl⟩).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hclose := source_strip_closing_of_physical_closing f
    (fun z => (D.inverse z : X)) sigma hab closing hclosing phi hPL
      (fun j z hz => (hvalue j z hz).1) (fun j z hz => (hvalue j z hz).2.1) hunique
  have hselected := D.source_strip_selected_iff hself sigma haxis phi hvalue
  have hcover := D.source_strip_axis_cover hself sigma haxis haxisimage phi hvalue hwhole
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have haxisfib := source_axis_fibers_of_signed_tube sigma hab closing hfib phi (D.graph ∘ f)
    (fun j s hs => by simpa [signedSheetStripMap_apply] using (hvalue j (0, s) ⟨hzero, hs⟩).2.2)
    (fun j s hs => hsep j (0, s) ⟨hzero, hs⟩)
    (fun j => by simpa using hclose j 0 hzero)
  have hswap : closing.swap = true := signed_axis_closing_swaps_of_connected_source closing hab
    (fun j s => phi j (0, s))
    (fun j => (hPL j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hzero, hs⟩))
    (old.pieces i) (old.connected i).isPreconnected
    (by simpa [Set.iUnion_fin_add_one_eq_iUnion_succ] using hcover.symm)
    (fun j k s hs v hv => by simpa only [Subtype.mk.injEq] using haxisfib j k ⟨s, hs⟩ ⟨v, hv⟩)
  have hinj := source_strip_injOn_open_of_signed_tube sigma closing hfib phi (D.graph ∘ f)
    (fun j z hz => (hvalue j z hz).2.2)
  have hsign : closing.sign 0 = closing.sign 1 := by
    rcases signed_axis_closing_classification_from_source_strips P hP hinjP (by norm_num) hab
      phi hPL hinj (by simpa only [hPs] using hselected) closing hclose with h | h
    · have hh := congrArg SignedAxisPermutation.swap h
      rw [hswap] at hh
      cases hh
    · exact h.2
  have htrace : ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
      doubleLocusOn f D2) = old.pieces i := by
    ext w
    constructor
    · rintro ⟨hw, hwdouble⟩
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
      by_cases hzero : z.1 = 0
      · exact (hselected j z hz).mpr hzero
      · obtain ⟨_, v, hv, hfv, hne⟩ := hwdouble
        have heq := hunique j z hz hzero v hv (hfv.symm.trans (hvalue j z hz).2.1)
        exact (hne heq.symm).elim
    · intro hw
      obtain ⟨j, s, hs, hsw⟩ := mem_iUnion.mp (hcover.symm.subset hw)
      exact ⟨mem_iUnion.mpr ⟨j, (0, s), ⟨hzero, hs⟩, hsw⟩, old.piece_subset_double i hw⟩
  exact ⟨hswap, hsign, phi, hPL, hvalue, hwhole, hselected, hclose,
    source_strip_fibers_of_signed_tube sigma closing hfib phi (D.graph ∘ f)
      (fun j z hz => (hvalue j z hz).2.2) hsep hclose, htrace⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.DoubledSourceStrip
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

noncomputable def doubledSourceStrip {E : Type*} (sign : Bool) (a b : ℝ)
    (phi : Fin 2 → P2 → E) (z : P2) : E :=
  if z.2 ≤ b then phi 0 ((if sign then z.1 else -z.1), z.2)
  else phi 1 (z.1, z.2 - (b - a))

private theorem transverse_sign_mem (sign : Bool) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (if sign then u else -u) ∈ Icc (-1 : ℝ) 1 := by
  cases sign
  · change -u ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith [hu.1, hu.2]
  · exact hu

theorem doubledSourceStrip_first {E : Type*} (sign : Bool) (a b : ℝ)
    (phi : Fin 2 → P2 → E) {z : P2} (hz : z.2 ≤ b) :
    doubledSourceStrip sign a b phi z = phi 0 ((if sign then z.1 else -z.1), z.2) :=
  if_pos hz

theorem doubledSourceStrip_second {E : Type*} (sign : Bool) {a b : ℝ}
    (phi : Fin 2 → P2 → E)
    (hclose : ∀ u ∈ Icc (-1 : ℝ) 1, phi 1 (u, a) = phi 0 ((if sign then u else -u), b))
    {z : P2} (hu : z.1 ∈ Icc (-1 : ℝ) 1) (hz : b ≤ z.2) :
    doubledSourceStrip sign a b phi z = phi 1 (z.1, z.2 - (b - a)) := by
  by_cases h : z.2 ≤ b
  · have hzb : z.2 = b := le_antisymm h hz
    rw [doubledSourceStrip_first sign a b phi h, hzb]
    simpa using (hclose z.1 hu).symm
  · exact if_neg h

private theorem rectangle_affine_finitePL {a b : ℝ} (hab : a < b)
    (A : P2 →ᴬ[ℝ] P2) : FinitePiecewiseAffineOn A (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    HeightBox.rectangle_ballPair (show (0 : ℝ) < 1 by norm_num) hab
  exact ⟨K, hK, hKs, K.affineOnFaces_affine A⟩

/-- The two actual source strips paste over their complete shared end
to form one finite PL strip of twice the physical period. -/
theorem doubledSourceStrip_finitePL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sign : Bool) {a b : ℝ} (hab : a < b) (phi : Fin 2 → P2 → E)
    (hPL : ∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hclose : ∀ u ∈ Icc (-1 : ℝ) 1, phi 1 (u, a) = phi 0 ((if sign then u else -u), b)) :
    FinitePiecewiseAffineOn (doubledSourceStrip sign a b phi)
      (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) := by
  let A : P2 →ᴬ[ℝ] P2 :=
    (((if sign then (1 : ℝ) else -1) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hA (z : P2) : A z = ((if sign then z.1 else -z.1), z.2) := by
    cases sign <;> simp [A]
  let B : P2 →ᴬ[ℝ] P2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ P2 (b - a))
  have hB (z : P2) : B z = (z.1, z.2 - (b - a)) := rfl
  have hfirst : FinitePiecewiseAffineOn (doubledSourceStrip sign a b phi)
      (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    have hmap : MapsTo A (Icc (-1 : ℝ) 1 ×ˢ Icc a b) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
      intro z hz
      rw [hA]
      exact ⟨transverse_sign_mem sign hz.1, hz.2⟩
    exact ((hPL 0).comp (rectangle_affine_finitePL hab A) hmap).congr
      (fun z hz => by rw [Function.comp_apply, hA, doubledSourceStrip_first sign a b phi hz.2.2])
  have hsecond : FinitePiecewiseAffineOn (doubledSourceStrip sign a b phi)
      (Icc (-1 : ℝ) 1 ×ˢ Icc b (2 * b - a)) := by
    have hmap : MapsTo B (Icc (-1 : ℝ) 1 ×ˢ Icc b (2 * b - a))
        (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
      intro z hz
      rw [hB]
      exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    exact ((hPL 1).comp (rectangle_affine_finitePL (by linarith) B) hmap).congr
      (fun z hz => by rw [Function.comp_apply, hB,
        doubledSourceStrip_second sign phi hclose hz.1 hz.2.1])
  let S (j : Bool) := Icc (-1 : ℝ) 1 ×ˢ (if j then Icc a b else Icc b (2 * b - a))
  have hlocal (j : Bool) : FinitePiecewiseAffineOn (doubledSourceStrip sign a b phi) (S j) := by
    cases j
    · exact hsecond
    · exact hfirst
  have hS : (⋃ j, S j) = Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a) := by
    ext z
    simp only [S, mem_iUnion, Bool.exists_bool, Bool.false_eq_true, if_false, if_true,
      mem_prod, mem_Icc]
    constructor
    · rintro (⟨hu, ht⟩ | ⟨hu, ht⟩) <;> exact ⟨hu, by constructor <;> linarith [ht.1, ht.2]⟩
    · rintro ⟨hu, ht⟩
      by_cases h : z.2 ≤ b
      · exact Or.inr ⟨hu, ht.1, h⟩
      · exact Or.inl ⟨hu, le_of_not_ge h, ht.2⟩
  exact hS ▸ FinitePiecewiseAffineOn.iUnion hlocal

set_option maxHeartbeats 800000 in
/-- Exchanged closing fibers of the two cuts become the ordinary
endpoint identification after two physical periods. -/
theorem doubledSourceStrip_fibers {E : Type*}
    (sign : Bool) {a b : ℝ} (hab : a < b) (phi : Fin 2 → P2 → E)
    (hfib : ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = j.rev ∧ w.1 = (if sign then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = k.rev ∧ z.1 = (if sign then w.1 else -w.1)))) :
    ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a),
      ∀ w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a),
      doubledSourceStrip sign a b phi z = doubledSourceStrip sign a b phi w ↔
        z.1 = w.1 ∧ (z.2 = w.2 ∨ (z.2 = a ∧ w.2 = 2 * b - a) ∨
          (w.2 = a ∧ z.2 = 2 * b - a)) := by
  intro z hz w hw
  have hfirst (v : P2) (hv : v ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) (hvB : v.2 ≤ b) :
      ((if sign then v.1 else -v.1), v.2) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨transverse_sign_mem sign hv.1, hv.2.1, hvB⟩
  have hsecond (v : P2) (hv : v ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) (hvB : ¬v.2 ≤ b) :
      (v.1, v.2 - (b - a)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨hv.1, by constructor <;> linarith [hv.2.1, hv.2.2]⟩
  by_cases hzB : z.2 ≤ b <;> by_cases hwB : w.2 ≤ b
  · simp only [doubledSourceStrip, if_pos hzB, if_pos hwB]
    rw [hfib 0 0 _ (hfirst z hz hzB) _ (hfirst w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
  · simp only [doubledSourceStrip, if_pos hzB, if_neg hwB]
    rw [hfib 0 1 _ (hfirst z hz hzB) _ (hsecond w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
  · simp only [doubledSourceStrip, if_neg hzB, if_pos hwB]
    rw [hfib 1 0 _ (hsecond z hz hzB) _ (hfirst w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
  · simp only [doubledSourceStrip, if_neg hzB, if_neg hwB]
    rw [hfib 1 1 _ (hsecond z hz hzB) _ (hsecond w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind

/-- The doubled strip retains both entire original source-cut images. -/
theorem doubledSourceStrip_image {E : Type*}
    (sign : Bool) {a b : ℝ} (hab : a < b) (phi : Fin 2 → P2 → E)
    (hclose : ∀ u ∈ Icc (-1 : ℝ) 1, phi 1 (u, a) = phi 0 ((if sign then u else -u), b)) :
    doubledSourceStrip sign a b phi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) =
      (phi 0 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∪
        (phi 1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h : z.2 ≤ b
    · exact Or.inl ⟨((if sign then z.1 else -z.1), z.2),
        ⟨transverse_sign_mem sign hz.1, hz.2.1, h⟩,
        (doubledSourceStrip_first sign a b phi h).symm⟩
    · exact Or.inr ⟨(z.1, z.2 - (b - a)),
        ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩, (if_neg h).symm⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨((if sign then z.1 else -z.1), z.2),
        ⟨transverse_sign_mem sign hz.1, hz.2.1, by linarith [hz.2.2]⟩, ?_⟩
      rw [doubledSourceStrip_first sign a b phi
        (z := ((if sign then z.1 else -z.1), z.2)) hz.2.2]
      cases sign <;> simp
    · refine ⟨(z.1, z.2 + (b - a)),
        ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩, ?_⟩
      rw [doubledSourceStrip_second sign phi hclose
        (z := (z.1, z.2 + (b - a))) hz.1 (by dsimp; linarith [hz.2.1])]
      simp

/-- The doubled source strip has the same literal middle-curve test. -/
theorem doubledSourceStrip_axis {E : Type*}
    (sign : Bool) {a b : ℝ} (phi : Fin 2 → P2 → E) (A : Set E)
    (haxis : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → (phi j z ∈ A ↔ z.1 = 0))
    (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) :
    doubledSourceStrip sign a b phi z ∈ A ↔ z.1 = 0 := by
  by_cases h : z.2 ≤ b
  · rw [doubledSourceStrip_first sign a b phi h,
      haxis 0 ((if sign then z.1 else -z.1), z.2) ⟨transverse_sign_mem sign hz.1, hz.2.1, h⟩]
    cases sign <;> simp
  · rw [show doubledSourceStrip sign a b phi z = phi 1 (z.1, z.2 - (b - a)) from if_neg h]
    exact haxis 1 _ ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.ReflectionAnnulus
section
set_option maxHeartbeats 1200000
/-!
# An embedded resolving annulus in a reflection-periodic tube

Use the upper polygonal arc on the double-period tube. The exact tube
fiber equations identify time modulo the double period and interchange
the two arcs after a half period. Positive resolution height excludes
the reflected fiber branch on the upper arc. The resulting embedded
circle band is realized as a PL map of the literal square annulus.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The actual double-period closed transverse tube. -/
def reflectionTube (L d : ℝ) : Set C3 :=
  (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc 0 (4 * L)

/-- Its lateral boundary, without artificial period-end faces. -/
def reflectionTubeSide (L d : ℝ) : Set C3 :=
  {z | z ∈ reflectionTube L d ∧ (|z.1.1| = d ∨ |z.1.2| = d)}

private theorem finitePL_upper_strip {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (b : ℝ) :
    FinitePiecewiseAffineOn (strip b true) (rectangle (4 * L) d) := by
  have hrect := (isFinitePLBallPair_Icc (show (0 : ℝ) < 4 * L by linarith)).prod
    (isFinitePLBallPair_Icc (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, e, he, _⟩ := hrect
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
  have ht := (K.affineOnFaces_affine
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hu := (K.affineOnFaces_affine
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hn := (K.affineOnFaces_affine
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have habs : FinitePiecewiseAffineOn (fun p : P2 => |p.2|) K.space :=
    (hu.max hn).congr (fun p _ => (abs_eq_max_neg (a := p.2)).symm)
  have hb := (K.affineOnFaces_affine
    (ContinuousAffineMap.const ℝ P2 b)).finitePiecewiseAffineOn hK
  have hh : FinitePiecewiseAffineOn (fun p : P2 => max |p.2| b) K.space := habs.max hb
  have h := (hu.prod_mk hh).prod_mk ht
  change FinitePiecewiseAffineOn (strip b true) K.space at h
  simpa only [hKs, rectangle] using h

/-- The actual resolving annulus is constructed from the reflection
tube's complete fiber law. Both whole boundary curves retain the tube
corner values, and the only contacts with the tube's lateral boundary
are these two annulus boundaries. The final map is PL on a literal
planar square annulus, not merely on an abstract quotient source. -/
theorem exists_reflection_resolving_annulus
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : C3 → X) (hτ : PolyhedralPLInCharts e τ (reflectionTube L d))
    (hfib : ∀ z ∈ reflectionTube L d, ∀ w ∈ reflectionTube L d,
      τ z = τ w ↔
        (z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          (z.2 : AddCircle (4 * L)) = ((w.2 + 2 * L : ℝ) : AddCircle (4 * L)))) :
    ∃ (a : AddCircle (4 * L) × Icc (-d) d → X)
      (E : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ squareAnnulus L d)
      (g : P2 → X),
      Topology.IsEmbedding a ∧
      Topology.IsEmbedding (fun x : squareAnnulus L d => g x) ∧
      PolyhedralPLInCharts e g (squareAnnulus L d) ∧
      (∀ p, (E p : P2) = annulusMap L (by linarith) (p.1, p.2)) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a ((s : AddCircle (4 * L)), u) = τ ((u, max |(u : ℝ)| b), s)) ∧
      g '' squareAnnulus L d = τ '' (strip b true '' rectangle (4 * L) d) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) = τ ((-d, d), s) ∧
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), d)) = τ ((d, d), s)) ∧
      (∀ p : AddCircle (4 * L) × Icc (-d) d,
        a p ∈ τ '' reflectionTubeSide L d ↔ |(p.2 : ℝ)| = d) ∧
      (∀ x ∈ squareAnnulus L d, g x ∈ τ '' reflectionTubeSide L d ↔ |depth L x| = d) ∧
      squareAnnulus L d ∩ g ⁻¹' (τ '' reflectionTubeSide L d) =
        frontier (squareAnnulus L d) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hmap : MapsTo (strip b true) (rectangle (4 * L) d) (reflectionTube L d) := by
    intro p hp
    change ((p.2 ∈ Icc (-d) d) ∧ max |p.2| b ∈ Icc (-d) d) ∧ p.1 ∈ Icc 0 (4 * L)
    exact ⟨⟨hp.2, ⟨by linarith [le_max_right |p.2| b],
      max_le (abs_le.mpr hp.2) hbd.le⟩⟩, hp.1⟩
  have hstrip := finitePL_upper_strip hL hd b
  have hstripcopy := hstrip
  obtain ⟨K, hK, hKs, _⟩ := hstripcopy
  have hstripK : FinitePiecewiseAffineOn (strip b true) K.space := by
    simpa only [hKs] using hstrip
  have hφ : PolyhedralPLInCharts e (τ ∘ strip b true) (rectangle (4 * L) d) := by
    have h := hτ.comp_finitePiecewiseAffineOn K hK hstripK (fun _ hx => hmap (hKs.subset hx))
    simpa only [hKs] using h
  have hend (u : Icc (-d) d) : τ (strip b true (0, u)) = τ (strip b true (4 * L, u)) := by
    apply (hfib _ (hmap ⟨⟨le_rfl, by positivity⟩, u.property⟩)
      _ (hmap ⟨⟨by positivity, le_rfl⟩, u.property⟩)).mpr
    exact Or.inl ⟨rfl, by simp only [strip, AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : AddCircle (4 * L) × Icc (-d) d → X := fun p =>
    AddCircle.liftIco (4 * L) 0 (fun s => τ (strip b true (s, p.2))) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : AddCircle (4 * L)), u) = τ (strip b true (s, u)) :=
    AddCircle.liftIco_zero_coe_apply_Icc (hend u) hs
  have hac : Continuous a := by
    apply AddCircle.continuous_parametric_liftIco
      (fun p : ℝ × Icc (-d) d => τ (strip b true (p.1, p.2)))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩), hend]
  have hrep (z : AddCircle (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : AddCircle (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ heq
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at heq
    rcases (hfib _ (hmap ⟨hs, u.property⟩) _ (hmap ⟨ht, v.property⟩)).mp heq with h | h
    · exact Prod.ext h.2 (Subtype.ext (congrArg Prod.fst h.1))
    · have he := congrArg Prod.snd h.1
      change max |(u : ℝ)| b = -max |(v : ℝ)| b at he
      linarith [le_max_right |(u : ℝ)| b, le_max_right |(v : ℝ)| b]
  have haem : Topology.IsEmbedding a := hac.isClosedEmbedding hai |>.isEmbedding
  obtain ⟨E, g, hE, hg, hgE, hgperiod, hgemb⟩ :=
    exists_square_annulus_map_of_period hcompat hd hwidth (τ ∘ strip b true) hφ a ha
  have hside (p : AddCircle (4 * L) × Icc (-d) d) :
      a p ∈ τ '' reflectionTubeSide L d ↔ |(p.2 : ℝ)| = d := by
    obtain ⟨s, hs, hz⟩ := hrep p.1
    obtain ⟨z, u⟩ := p
    dsimp at hz ⊢
    subst z
    rw [ha s hs u]
    constructor
    · rintro ⟨w, ⟨hw, hwside⟩, heq⟩
      have hcoords : |(u : ℝ)| = |w.1.1| ∧ max |(u : ℝ)| b = |w.1.2| := by
        rcases (hfib _ (hmap ⟨hs, u.property⟩) w hw).mp heq.symm with h | h
        · have hx := congrArg Prod.fst h.1
          have hy := congrArg Prod.snd h.1
          change (u : ℝ) = w.1.1 at hx
          change max |(u : ℝ)| b = w.1.2 at hy
          exact ⟨congrArg abs hx, by rw [← hy, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]⟩
        · have hx := congrArg Prod.fst h.1
          have hy := congrArg Prod.snd h.1
          change (u : ℝ) = w.1.1 at hx
          change max |(u : ℝ)| b = -w.1.2 at hy
          exact ⟨congrArg abs hx, by
            have h := congrArg abs hy
            simpa only [abs_neg, abs_of_nonneg (le_max_of_le_left (abs_nonneg (u : ℝ)))] using h⟩
      rcases hwside with hx | hy
      · exact hcoords.1.trans hx
      · have hh := hcoords.2.trans hy
        rcases max_cases |(u : ℝ)| b with h | h
        · exact h.1.symm.trans hh
        · exact (ne_of_lt hbd (h.1.symm.trans hh)).elim
    · intro hu
      exact ⟨strip b true (s, u), ⟨hmap ⟨hs, u.property⟩, Or.inl hu⟩, rfl⟩
  have hgside (x : P2) (hx : x ∈ squareAnnulus L d) :
      g x ∈ τ '' reflectionTubeSide L d ↔ |depth L x| = d := by
    let p := E.symm ⟨x, hx⟩
    have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
    have hv := hgE p
    rw [hp] at hv
    have hdepth : depth L x = (p.2 : ℝ) := by
      have h := depth_annulusMap hL
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) hwidth) p.1
      rw [← hE p, hp] at h
      exact h
    rw [hv, hdepth]
    exact hside p
  refine ⟨a, E, g, haem, hgemb haem, hg, hE, hgE, ha, ?_, ?_, hside, hgside, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p := E.symm ⟨x, hx⟩
      obtain ⟨s, hs, hz⟩ := hrep p.1
      have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
      refine ⟨strip b true (s, p.2), ⟨(s, p.2), ⟨hs, p.2.property⟩, rfl⟩, ?_⟩
      have he := hgE p
      rw [hp] at he
      rw [he]
      exact (ha s hs p.2).symm.trans (congrArg a (Prod.ext hz rfl))
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : AddCircle (4 * L) × Icc (-d) d := ((p.1 : AddCircle (4 * L)), ⟨p.2, hp.2⟩)
      exact ⟨E q, (E q).property, (hgE q).trans (ha p.1 hp.1 q.2)⟩
  · intro s hs
    have hm := hgperiod s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
    have hp := hgperiod s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
    simpa only [Function.comp_apply, strip, signedHeight, Bool.true_eq, if_true, height,
      abs_neg, abs_of_pos hd, max_eq_left hbd.le] using And.intro hm hp
  · have hclosed : IsClosed (squareAnnulus L d) :=
      (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
    ext x
    constructor
    · rintro ⟨hx, ht⟩
      exact (mem_frontier_squareAnnulus_iff hd (by linarith) hx).mpr ((hgside x hx).mp ht)
    · intro hx
      have ha := hclosed.closure_eq ▸ frontier_subset_closure hx
      exact ⟨ha, (hgside x ha).mpr ((mem_frontier_squareAnnulus_iff hd (by linarith) ha).mp hx)⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.ReflectionTubeDoubling
section
set_option maxHeartbeats 1200000
/-!
# Doubling an actual reflection mapping-torus tube

The second closed half-period follows the original tube with reflected
transverse coordinate. The original paired-end fiber law proves both
agreement on the entire joining face and the complete doubled fiber
law. Finite closed-carrier pasting retains PL regularity at that face.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace Dehn

local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The closed single-period fundamental tube. -/
def singleReflectionTube (L d : ℝ) : Set C3 :=
  (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc 0 (2 * L)

/-- The actual lateral boundary in the single-period presentation. -/
def singleReflectionTubeSide (L d : ℝ) : Set C3 :=
  {z | z ∈ singleReflectionTube L d ∧ (|z.1.1| = d ∨ |z.1.2| = d)}

/-- Reflect the transverse square and return the second half-period
to the original fundamental interval. -/
def reflectionSecondHalf (L : ℝ) (z : C3) : C3 :=
  ((z.1.1, -z.1.2), z.2 - 2 * L)

/-- The actual doubled map, including the whole middle face. -/
noncomputable def doubledReflectionTubeMap {X : Type*} (L : ℝ) (τ : C3 → X) : C3 → X :=
  fun z => if z.2 ≤ 2 * L then τ z else τ (reflectionSecondHalf L z)

private theorem coe_eq_half_shift {L s t : ℝ} (hL : 0 < L)
    (hs : s ∈ Icc 0 (4 * L)) (ht : t ∈ Icc 0 (4 * L)) :
    (s : AddCircle (4 * L)) = ((t + 2 * L : ℝ) : AddCircle (4 * L)) ↔
      s = t + 2 * L ∨ s + 2 * L = t := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  by_cases h : t ≤ 2 * L
  · rw [AddCircle.coe_eq_coe_iff_eq_or_endpoints hs
      (show t + 2 * L ∈ Icc 0 (4 * L) from ⟨by linarith [ht.1], by linarith⟩)]
    constructor
    · rintro (he | ⟨he, he'⟩ | ⟨he, he'⟩)
      · exact Or.inl he
      · exact Or.inr (by linarith)
      · linarith [ht.1]
    · rintro (he | he)
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨by linarith [hs.1], by linarith [hs.1]⟩)
  · have hcoe : ((t + 2 * L : ℝ) : AddCircle (4 * L)) =
        ((t - 2 * L : ℝ) : AddCircle (4 * L)) := by
      convert AddCircle.coe_add_period (p := 4 * L) (t - 2 * L) using 1
      congr 1
      ring
    rw [hcoe, AddCircle.coe_eq_coe_iff_eq_or_endpoints hs
      (show t - 2 * L ∈ Icc 0 (4 * L) from ⟨by linarith, by linarith [ht.2]⟩)]
    constructor
    · rintro (he | ⟨he, he'⟩ | ⟨he, he'⟩)
      · exact Or.inr (by linarith)
      · linarith [ht.2]
      · linarith
    · rintro (he | he)
      · linarith [hs.2]
      · exact Or.inl (by linarith)

/-- The doubled map has precisely the ordinary period fibers and the
reflected half-period fibers, derived from the original end gluing. -/
theorem doubledReflectionTubeMap_fibers
    {X : Type*} {L d : ℝ} (hL : 0 < L) (τ : C3 → X)
    (hfib : ∀ z ∈ singleReflectionTube L d, ∀ w ∈ singleReflectionTube L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))))
    (z : C3) (hz : z ∈ reflectionTube L d)
    (w : C3) (hw : w ∈ reflectionTube L d) :
    doubledReflectionTubeMap L τ z = doubledReflectionTubeMap L τ w ↔
      (z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∨
      (z.1 = (w.1.1, -w.1.2) ∧
        (z.2 : AddCircle (4 * L)) = ((w.2 + 2 * L : ℝ) : AddCircle (4 * L))) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  rw [AddCircle.coe_eq_coe_iff_eq_or_endpoints hz.2 hw.2, coe_eq_half_shift hL hz.2 hw.2]
  have hfirst (v : C3) (hv : v ∈ reflectionTube L d) (hh : v.2 ≤ 2 * L) :
      v ∈ singleReflectionTube L d := ⟨hv.1, hv.2.1, hh⟩
  have hsecond (v : C3) (hv : v ∈ reflectionTube L d) (hh : ¬v.2 ≤ 2 * L) :
      reflectionSecondHalf L v ∈ singleReflectionTube L d := by
    change ((v.1.1 ∈ Icc (-d) d) ∧ -v.1.2 ∈ Icc (-d) d) ∧ v.2 - 2 * L ∈ Icc 0 (2 * L)
    exact ⟨⟨hv.1.1, ⟨by linarith [hv.1.2.2], by linarith [hv.1.2.1]⟩⟩,
      ⟨by linarith, by linarith [hv.2.2]⟩⟩
  have hz0 := hz.2.1
  have hz4 := hz.2.2
  have hw0 := hw.2.1
  have hw4 := hw.2.2
  by_cases hzhalf : z.2 ≤ 2 * L <;> by_cases hwhalf : w.2 ≤ 2 * L
  · simp only [doubledReflectionTubeMap, if_pos hzhalf, if_pos hwhalf]
    rw [hfib z (hfirst z hz hzhalf) w (hfirst w hw hwhalf)]
    clear hfib hfirst hsecond hz hw
    simp only [Prod.ext_iff]
    aesop (add safe (by linarith))
  · simp only [doubledReflectionTubeMap, if_pos hzhalf, if_neg hwhalf]
    rw [hfib z (hfirst z hz hzhalf) _ (hsecond w hw hwhalf)]
    clear hfib hfirst hsecond hz hw
    simp only [reflectionSecondHalf, Prod.ext_iff, neg_neg]
    aesop (add safe (by linarith))
  · simp only [doubledReflectionTubeMap, if_neg hzhalf, if_pos hwhalf]
    rw [hfib _ (hsecond z hz hzhalf) w (hfirst w hw hwhalf)]
    clear hfib hfirst hsecond hz hw
    simp only [reflectionSecondHalf, Prod.ext_iff, neg_neg, neg_eq_iff_eq_neg]
    aesop (add safe (by linarith))
  · simp only [doubledReflectionTubeMap, if_neg hzhalf, if_neg hwhalf]
    rw [hfib _ (hsecond z hz hzhalf) _ (hsecond w hw hwhalf)]
    clear hfib hfirst hsecond hz hw
    simp only [reflectionSecondHalf, Prod.ext_iff, neg_neg, neg_eq_iff_eq_neg]
    aesop (add safe (by linarith))

/-- The reflected formula agrees on the entire second closed half,
including the middle face. -/
theorem doubledReflectionTubeMap_second
    {X : Type*} {L d : ℝ} (τ : C3 → X)
    (hseam : ∀ v ∈ Icc (-d) d ×ˢ Icc (-d) d,
      τ (v, 2 * L) = τ ((v.1, -v.2), 0))
    {z : C3} (hz : z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (2 * L) (4 * L)) :
    doubledReflectionTubeMap L τ z = τ (reflectionSecondHalf L z) := by
  by_cases hh : z.2 ≤ 2 * L
  · have ht : z.2 = 2 * L := le_antisymm hh hz.2.1
    rw [doubledReflectionTubeMap, if_pos hh]
    have hzeta : z = (z.1, 2 * L) := Prod.ext rfl ht
    exact (congrArg τ hzeta).trans (by
      simpa only [reflectionSecondHalf, ht, sub_self] using hseam z.1 hz.1)
  · exact if_neg hh

private theorem reflection_box_triangulation {d a b : ℝ} (hd : 0 < d) (hab : a < b) :
    ∃ K : SimplicialComplex ℝ C3, K.faces.Finite ∧
      K.space = (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc a b := by
  have hI := isFinitePLBallPair_Icc (show -d < d by linarith)
  have hbox := (hI.prod hI).prod (isFinitePLBallPair_Icc hab)
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := hbox
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  exact ⟨K, hK, hKs⟩

private noncomputable def reflectionSecondHalfAffine (L : ℝ) : C3 →ᴬ[ℝ] C3 :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).prod
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ C3 (2 * L))

/-- The piecewise doubled formula is PL in the original atlas on the
whole closed tube; no relative seam is omitted. -/
theorem doubledReflectionTubeMap_polyhedralPL
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (τ : C3 → X) (hτ : PolyhedralPLInCharts e τ (singleReflectionTube L d))
    (hseam : ∀ v ∈ Icc (-d) d ×ˢ Icc (-d) d,
      τ (v, 2 * L) = τ ((v.1, -v.2), 0)) :
    PolyhedralPLInCharts e (doubledReflectionTubeMap L τ) (reflectionTube L d) := by
  obtain ⟨K₀, hK₀, hK₀s⟩ := reflection_box_triangulation hd (show (0 : ℝ) < 2 * L by linarith)
  obtain ⟨K₁, hK₁, hK₁s⟩ := reflection_box_triangulation hd (show 2 * L < 4 * L by linarith)
  have hzero : PolyhedralPLInCharts e (doubledReflectionTubeMap L τ) K₀.space := by
    rw [hK₀s]
    exact hτ.congr (fun z hz => (if_pos hz.2.2).symm)
  have hA : FinitePiecewiseAffineOn (reflectionSecondHalf L) K₁.space :=
    (K₁.affineOnFaces_affine (reflectionSecondHalfAffine L)).finitePiecewiseAffineOn hK₁
  have hmap : MapsTo (reflectionSecondHalf L) K₁.space (singleReflectionTube L d) := by
    intro z hz
    have hz := hK₁s.subset hz
    change ((z.1.1 ∈ Icc (-d) d) ∧ -z.1.2 ∈ Icc (-d) d) ∧ z.2 - 2 * L ∈ Icc 0 (2 * L)
    exact ⟨⟨hz.1.1, ⟨by linarith [hz.1.2.2], by linarith [hz.1.2.1]⟩⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hone : PolyhedralPLInCharts e (doubledReflectionTubeMap L τ) K₁.space :=
    (hτ.comp_finitePiecewiseAffineOn K₁ hK₁ hA hmap).congr
      (fun z hz => (doubledReflectionTubeMap_second τ hseam (hK₁s.subset hz)).symm)
  have hcover : K₀.space ∪ K₁.space = reflectionTube L d := by
    rw [hK₀s, hK₁s]
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    · intro hz
      by_cases hh : z.2 ≤ 2 * L
      · exact Or.inl ⟨hz.1, hz.2.1, hh⟩
      · exact Or.inr ⟨hz.1, le_of_not_ge hh, hz.2.2⟩
  rw [← hcover]
  exact PolyhedralPLInCharts.union_of_finite hcompat K₀ K₁ hK₀ hK₁ hzero hone

/-- A single-period mapping-torus tube constructs the doubled tube
required by the resolving-annulus producer. Every field concerns the
displayed piecewise map; its full image and lateral image are exactly
the original images. End agreement is derived from the fiber law. -/
theorem doubledReflectionTubeMap_spec
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (τ : C3 → X) (hτ : PolyhedralPLInCharts e τ (singleReflectionTube L d))
    (hfib : ∀ z ∈ singleReflectionTube L d, ∀ w ∈ singleReflectionTube L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))) :
    PolyhedralPLInCharts e (doubledReflectionTubeMap L τ) (reflectionTube L d) ∧
      EqOn (doubledReflectionTubeMap L τ) τ (singleReflectionTube L d) ∧
      (∀ z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (2 * L) (4 * L),
        doubledReflectionTubeMap L τ z = τ (reflectionSecondHalf L z)) ∧
      (∀ z ∈ reflectionTube L d, ∀ w ∈ reflectionTube L d,
        doubledReflectionTubeMap L τ z = doubledReflectionTubeMap L τ w ↔
          (z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∨
          (z.1 = (w.1.1, -w.1.2) ∧
            (z.2 : AddCircle (4 * L)) = ((w.2 + 2 * L : ℝ) : AddCircle (4 * L)))) ∧
      doubledReflectionTubeMap L τ '' reflectionTube L d = τ '' singleReflectionTube L d ∧
      doubledReflectionTubeMap L τ '' reflectionTubeSide L d =
        τ '' singleReflectionTubeSide L d := by
  have hseam (v : ℝ × ℝ) (hv : v ∈ Icc (-d) d ×ˢ Icc (-d) d) :
      τ (v, 2 * L) = τ ((v.1, -v.2), 0) := by
    apply (hfib (v, 2 * L) ⟨hv, by positivity, le_rfl⟩
      ((v.1, -v.2), 0) ⟨⟨hv.1, ⟨by linarith [hv.2.2], by linarith [hv.2.1]⟩⟩,
        le_rfl, by positivity⟩).mpr
    exact Or.inr ⟨by simp only [neg_neg, Prod.eta], Or.inr ⟨rfl, rfl⟩⟩
  have hfirst : EqOn (doubledReflectionTubeMap L τ) τ (singleReflectionTube L d) :=
    fun z hz => if_pos hz.2.2
  have hsubset : singleReflectionTube L d ⊆ reflectionTube L d :=
    fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hsecond (z : C3) (hz : z ∈ reflectionTube L d) (hh : ¬z.2 ≤ 2 * L) :
      reflectionSecondHalf L z ∈ singleReflectionTube L d := by
    change ((z.1.1 ∈ Icc (-d) d) ∧ -z.1.2 ∈ Icc (-d) d) ∧ z.2 - 2 * L ∈ Icc 0 (2 * L)
    exact ⟨⟨hz.1.1, ⟨by linarith [hz.1.2.2], by linarith [hz.1.2.1]⟩⟩,
      ⟨by linarith, by linarith [hz.2.2]⟩⟩
  refine ⟨doubledReflectionTubeMap_polyhedralPL hcompat hL hd τ hτ hseam,
    hfirst, fun _ hz => doubledReflectionTubeMap_second τ hseam hz,
    doubledReflectionTubeMap_fibers hL τ hfib, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hh : z.2 ≤ 2 * L
      · exact ⟨z, ⟨hz.1, hz.2.1, hh⟩, (if_pos hh).symm⟩
      · exact ⟨reflectionSecondHalf L z, hsecond z hz hh, (if_neg hh).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hsubset hz, hfirst hz⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, hside⟩, rfl⟩
      by_cases hh : z.2 ≤ 2 * L
      · exact ⟨z, ⟨⟨hz.1, hz.2.1, hh⟩, hside⟩, (if_pos hh).symm⟩
      · refine ⟨reflectionSecondHalf L z, ⟨hsecond z hz hh, ?_⟩, (if_neg hh).symm⟩
        simpa only [reflectionSecondHalf, abs_neg] using hside
    · rintro ⟨z, ⟨hz, hside⟩, rfl⟩
      exact ⟨z, ⟨hsubset hz, hside⟩, hfirst hz⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ReflectedTubeCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Literal square coordinates for the reflected cyclic tube

The computed signed axis monodromy is conjugated to the standard square
reflection. Transverse and longitudinal affine rescaling retain the
entire tube and its lateral boundary, as well as the exact closing fibers.
See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Geometry
open Dehn

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

noncomputable def reflectedTubeTransverse (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) : P2 ≃L[ℝ] P2 :=
  (LinearEquiv.smulOfNeZero ℝ P2 d⁻¹ (inv_ne_zero hd.ne')).toContinuousLinearEquiv.trans
    closing.reflectionCoordinates

theorem reflectedTubeTransverse_apply (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    reflectedTubeTransverse closing d hd x = closing.reflectionCoordinates (d⁻¹ • x) := rfl

theorem reflectedTubeTransverse_mem (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    reflectedTubeTransverse closing d hd x ∈ signedTubeDiamond ↔
      x ∈ Icc (-d) d ×ˢ Icc (-d) d := by
  rw [reflectedTubeTransverse_apply, closing.reflectionCoordinates_mem]
  change (d⁻¹ * x.1 ∈ Icc (-1 : ℝ) 1 ∧ d⁻¹ * x.2 ∈ Icc (-1 : ℝ) 1) ↔ _
  simp only [mem_prod, mem_Icc, inv_mul_eq_div, le_div_iff₀ hd, div_le_iff₀ hd,
    neg_one_mul, one_mul]

theorem reflectedTubeTransverse_conjugate (closing : SignedAxisPermutation)
    (hswap : closing.swap = true) (hsign : closing.sign 0 = closing.sign 1)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    closing.linear (reflectedTubeTransverse closing d hd x) =
      reflectedTubeTransverse closing d hd (x.1, -x.2) := by
  rw [reflectedTubeTransverse_apply, closing.reflectionCoordinates_conjugate hswap hsign,
    reflectedTubeTransverse_apply]
  congr 1
  ext <;> simp [smul_eq_mul]

noncomputable def reflectedTubeCoordinates (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) : C3 ≃ᴬ[ℝ] C3 :=
  let time : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ ((b - a) / (2 * L))
      (ne_of_gt (div_pos (sub_pos.mpr hab) (by positivity)))).toContinuousLinearEquiv
  (reflectedTubeTransverse closing d hd).toContinuousAffineEquiv.prodCongr
    (time.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ ℝ a))

theorem reflectedTubeCoordinates_apply (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    reflectedTubeCoordinates closing a b L d hab hL hd z =
      (reflectedTubeTransverse closing d hd z.1, a + (b - a) / (2 * L) * z.2) := rfl

private theorem reflected_time_end {a b L : ℝ} (hL : 0 < L) :
    a + (b - a) / (2 * L) * (2 * L) = b := by
  rw [div_mul_cancel₀ _ (by positivity : 2 * L ≠ 0)]
  ring

theorem reflectedTubeCoordinates_time_iff (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    (reflectedTubeCoordinates closing a b L d hab hL hd z).2 ∈ Icc a b ↔
      z.2 ∈ Icc 0 (2 * L) := by
  rw [reflectedTubeCoordinates_apply]
  have hk : 0 < (b - a) / (2 * L) := div_pos (sub_pos.mpr hab) (by positivity)
  have hend := reflected_time_end (a := a) (b := b) hL
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> nlinarith

theorem reflectedTubeCoordinates_mem (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    reflectedTubeCoordinates closing a b L d hab hL hd z ∈ signedTubeDiamond ×ˢ Icc a b ↔
      z ∈ singleReflectionTube L d := by
  change (_ ∈ signedTubeDiamond ∧ _ ∈ Icc a b) ↔ _
  rw [reflectedTubeCoordinates_time_iff]
  change (reflectedTubeTransverse closing d hd z.1 ∈ signedTubeDiamond ∧ _) ↔ _
  rw [reflectedTubeTransverse_mem]
  rfl

theorem reflectedTubeCoordinates_image (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) :
    reflectedTubeCoordinates closing a b L d hab hL hd '' singleReflectionTube L d =
      signedTubeDiamond ×ˢ Icc a b := by
  let e := reflectedTubeCoordinates closing a b L d hab hL hd
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (reflectedTubeCoordinates_mem closing a b L d hab hL hd x).mpr hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (reflectedTubeCoordinates_mem closing a b L d hab hL hd (e.symm y)).mp
    change e (e.symm y) ∈ signedTubeDiamond ×ˢ Icc a b
    simpa only [e.apply_symm_apply] using hy

theorem reflectedTubeTransverse_image (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) :
    reflectedTubeTransverse closing d hd '' (Icc (-d) d ×ˢ Icc (-d) d) =
      signedTubeDiamond := by
  let e := reflectedTubeTransverse closing d hd
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (reflectedTubeTransverse_mem closing d hd x).mpr hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (reflectedTubeTransverse_mem closing d hd (e.symm y)).mp
    change e (e.symm y) ∈ signedTubeDiamond
    simpa only [e.apply_symm_apply] using hy

theorem reflectedTubeTransverse_frontier (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    reflectedTubeTransverse closing d hd x ∈ frontier signedTubeDiamond ↔
      x ∈ frontier (Icc (-d) d ×ˢ Icc (-d) d) := by
  let e := reflectedTubeTransverse closing d hd
  have h := e.toHomeomorph.image_frontier (Icc (-d) d ×ˢ Icc (-d) d)
  change e '' frontier _ = frontier (e '' _) at h
  dsimp only [e] at h
  rw [reflectedTubeTransverse_image closing d hd] at h
  rw [← h]
  exact e.injective.mem_set_image

private theorem mem_square_frontier {d : ℝ} (hd : 0 < d) (x : P2) :
    x ∈ frontier (Icc (-d) d ×ˢ Icc (-d) d) ↔
      x ∈ Icc (-d) d ×ˢ Icc (-d) d ∧ (|x.1| = d ∨ |x.2| = d) := by
  rw [frontier_prod_eq, closure_Icc,
    frontier_Icc (by linarith : -d ≤ d)]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc, abs_eq hd.le]
  constructor
  · rintro (⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩) <;> subst_vars <;>
      constructor <;> simp_all <;> linarith
  · rintro ⟨⟨hx, hy⟩, h | h⟩
    · exact Or.inr ⟨h.symm, hy⟩
    · exact Or.inl ⟨hx, h.symm⟩

theorem reflectedTubeCoordinates_side_mem (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    reflectedTubeCoordinates closing a b L d hab hL hd z ∈
        frontier signedTubeDiamond ×ˢ Icc a b ↔ z ∈ singleReflectionTubeSide L d := by
  change (_ ∈ frontier signedTubeDiamond ∧ _ ∈ Icc a b) ↔ _
  rw [reflectedTubeCoordinates_time_iff]
  change (reflectedTubeTransverse closing d hd z.1 ∈ frontier signedTubeDiamond ∧ _) ↔ _
  rw [reflectedTubeTransverse_frontier, mem_square_frontier hd]
  change ((_) ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
  tauto

theorem reflectedTubeCoordinates_side_image (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) :
    reflectedTubeCoordinates closing a b L d hab hL hd '' singleReflectionTubeSide L d =
      frontier signedTubeDiamond ×ˢ Icc a b := by
  let e := reflectedTubeCoordinates closing a b L d hab hL hd
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (reflectedTubeCoordinates_side_mem closing a b L d hab hL hd x).mpr hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (reflectedTubeCoordinates_side_mem closing a b L d hab hL hd (e.symm y)).mp
    change e (e.symm y) ∈ frontier signedTubeDiamond ×ˢ Icc a b
    simpa only [e.apply_symm_apply] using hy

theorem reflectedTubeCoordinates_endpoint_iff (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    ((reflectedTubeCoordinates closing a b L d hab hL hd z).2 = a ↔ z.2 = 0) ∧
      ((reflectedTubeCoordinates closing a b L d hab hL hd z).2 = b ↔ z.2 = 2 * L) := by
  rw [reflectedTubeCoordinates_apply]
  have hk : 0 < (b - a) / (2 * L) := div_pos (sub_pos.mpr hab) (by positivity)
  have hend := reflected_time_end (a := a) (b := b) hL
  constructor <;> constructor <;> intro h <;> nlinarith

theorem reflectedTubeTransverse_closing_iff (closing : SignedAxisPermutation)
    (hswap : closing.swap = true) (hsign : closing.sign 0 = closing.sign 1)
    (d : ℝ) (hd : 0 < d) (x y : P2) :
    closing.linear (reflectedTubeTransverse closing d hd x) =
        reflectedTubeTransverse closing d hd y ↔ x = (y.1, -y.2) := by
  rw [reflectedTubeTransverse_conjugate closing hswap hsign,
    (reflectedTubeTransverse closing d hd).injective.eq_iff]
  simp only [Prod.ext_iff, neg_eq_iff_eq_neg]

/-- Normalize the actual cut tube by a single affine change of coordinates. -/
noncomputable def normalizedReflectedTube {E : Type*} (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E) : C3 → E :=
  sigma ∘ reflectedTubeCoordinates closing a b L d hab hL hd

set_option maxHeartbeats 800000 in
theorem normalizedReflectedTube_fibers {E : Type*} (closing : SignedAxisPermutation)
    (hswap : closing.swap = true) (hsign : closing.sign 0 = closing.sign 1)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E)
    (hfib : ∀ z ∈ signedTubeDiamond ×ˢ Icc a b,
      ∀ w ∈ signedTubeDiamond ×ˢ Icc a b,
        sigma z = sigma w ↔ z = w ∨
          (z.2 = a ∧ w.2 = b ∧ closing.linear z.1 = w.1) ∨
          (w.2 = a ∧ z.2 = b ∧ closing.linear w.1 = z.1))
    (z : C3) (hz : z ∈ singleReflectionTube L d)
    (w : C3) (hw : w ∈ singleReflectionTube L d) :
    normalizedReflectedTube closing a b L d hab hL hd sigma z =
        normalizedReflectedTube closing a b L d hab hL hd sigma w ↔
      z = w ∨ (z.1 = (w.1.1, -w.1.2) ∧
        ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))) := by
  let e := reflectedTubeCoordinates closing a b L d hab hL hd
  change sigma (e z) = sigma (e w) ↔ _
  rw [hfib _ ((reflectedTubeCoordinates_mem closing a b L d hab hL hd z).mpr hz)
    _ ((reflectedTubeCoordinates_mem closing a b L d hab hL hd w).mpr hw),
    e.injective.eq_iff]
  have hzends := reflectedTubeCoordinates_endpoint_iff closing a b L d hab hL hd z
  have hwends := reflectedTubeCoordinates_endpoint_iff closing a b L d hab hL hd w
  have hzw := reflectedTubeTransverse_closing_iff closing hswap hsign d hd z.1 w.1
  have hwz := reflectedTubeTransverse_closing_iff closing hswap hsign d hd w.1 z.1
  change (closing.linear (e z).1 = (e w).1 ↔ _) at hzw
  change (closing.linear (e w).1 = (e z).1 ↔ _) at hwz
  rw [hzends.1, hzends.2, hwends.1, hwends.2, hzw, hwz]
  have hrev : w.1 = (z.1.1, -z.1.2) ↔ z.1 = (w.1.1, -w.1.2) := by
    simp only [Prod.ext_iff]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor
    · exact h₀.symm
    · linarith
    · exact h₀.symm
    · linarith
  rw [hrev]
  tauto

theorem normalizedReflectedTube_image {E : Type*} (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E) :
    normalizedReflectedTube closing a b L d hab hL hd sigma '' singleReflectionTube L d =
      sigma '' (signedTubeDiamond ×ˢ Icc a b) := by
  rw [normalizedReflectedTube, Function.comp_def,
    ← image_image sigma (reflectedTubeCoordinates closing a b L d hab hL hd),
    reflectedTubeCoordinates_image]

theorem normalizedReflectedTube_side_image {E : Type*} (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E) :
    normalizedReflectedTube closing a b L d hab hL hd sigma ''
        singleReflectionTubeSide L d = sigma '' (frontier signedTubeDiamond ×ˢ Icc a b) := by
  rw [normalizedReflectedTube, Function.comp_def,
    ← image_image sigma (reflectedTubeCoordinates closing a b L d hab hL hd),
    reflectedTubeCoordinates_side_image]

theorem normalizedReflectedTube_finitePL {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E)
    (hPL : FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc a b)) :
    FinitePiecewiseAffineOn (normalizedReflectedTube closing a b L d hab hL hd sigma)
      (singleReflectionTube L d) := by
  let e := reflectedTubeCoordinates closing a b L d hab hL hd
  have h := hPL.precomp_affineEquiv e
  have hsource : e.symm '' (signedTubeDiamond ×ˢ Icc a b) = singleReflectionTube L d := by
    rw [← reflectedTubeCoordinates_image closing a b L d hab hL hd]
    exact e.toEquiv.symm_image_image _
  rw [hsource] at h
  exact h

theorem reflectedTubeTransverse_axis (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    reflectedTubeTransverse closing d hd x = (0, 0) ↔ x = (0, 0) :=
  (reflectedTubeTransverse closing d hd).map_eq_zero_iff

theorem normalizedReflectedTube_polyhedralPL
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    (atlas : ι → OpenPartialHomeomorph X F) (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → X)
    (hPL : PolyhedralPLInCharts atlas sigma (signedTubeDiamond ×ˢ Icc a b)) :
    PolyhedralPLInCharts atlas (normalizedReflectedTube closing a b L d hab hL hd sigma)
      (singleReflectionTube L d) := by
  have hI := isFinitePLBallPair_Icc (show -d < d by linarith)
  have hbox := (hI.prod hI).prod (isFinitePLBallPair_Icc (show 0 < 2 * L by linarith))
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := hbox
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  change K.space = singleReflectionTube L d at hKs
  let e := reflectedTubeCoordinates closing a b L d hab hL hd
  have he : FinitePiecewiseAffineOn e K.space :=
    (K.affineOnFaces_affine e.toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hm : MapsTo e K.space (signedTubeDiamond ×ˢ Icc a b) := by
    intro z hz
    exact (reflectedTubeCoordinates_mem closing a b L d hab hL hd z).mpr (hKs.subset hz)
  have hh := hPL.comp_finitePiecewiseAffineOn K hK he hm
  rw [hKs] at hh
  exact hh

theorem reflectedTubeTransverse_sheet (closing : SignedAxisPermutation)
    (d : ℝ) (hd : 0 < d) (x : P2) (hx : x ∈ Icc (-d) d ×ˢ Icc (-d) d)
    (i : Fin 2) :
    reflectedTubeTransverse closing d hd x ∈ signedTubeSheet i ↔
      x.2 = if i = 0 then x.1 else -x.1 := by
  rw [signedTubeSheet_coordinate_iff _
    ((reflectedTubeTransverse_mem closing d hd x).mpr hx)]
  fin_cases i <;> cases hs : closing.sign 0 <;>
    simp [reflectedTubeTransverse_apply, SignedAxisPermutation.reflectionCoordinates,
      SignedAxisPermutation.reflectionFrame, SignedAxisPermutation.linear_apply,
      signedSquareToDiamond_apply, hs, smul_eq_mul, hd.ne'] <;> constructor <;>
    intro h <;> nlinarith

/-- The old crossed sheets become the two literal diagonals of the transverse square. -/
theorem normalizedReflectedTube_old_sheets {E : Type*} (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E)
    (K : Set E)
    (hK : ∀ z ∈ signedTubeDiamond ×ˢ Icc a b,
      sigma z ∈ K ↔ z.1 ∈ signedTubeSheet 0 ∪ signedTubeSheet 1)
    (z : C3) (hz : z ∈ singleReflectionTube L d) :
    normalizedReflectedTube closing a b L d hab hL hd sigma z ∈ K ↔
      z.1.2 = z.1.1 ∨ z.1.2 = -z.1.1 := by
  rw [normalizedReflectedTube, Function.comp_apply,
    hK _ ((reflectedTubeCoordinates_mem closing a b L d hab hL hd z).mpr hz)]
  change reflectedTubeTransverse closing d hd z.1 ∈ signedTubeSheet 0 ∪ signedTubeSheet 1 ↔ _
  rw [mem_union, reflectedTubeTransverse_sheet closing d hd z.1 hz.1,
    reflectedTubeTransverse_sheet closing d hd z.1 hz.1]
  norm_num

theorem normalizedReflectedTube_old_axis {E : Type*} (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E)
    (K : Set E)
    (hK : ∀ z ∈ signedTubeDiamond ×ˢ Icc a b, sigma z ∈ K ↔ z.1 = (0, 0))
    (z : C3) (hz : z ∈ singleReflectionTube L d) :
    normalizedReflectedTube closing a b L d hab hL hd sigma z ∈ K ↔ z.1 = (0, 0) := by
  rw [normalizedReflectedTube, Function.comp_apply,
    hK _ ((reflectedTubeCoordinates_mem closing a b L d hab hL hd z).mpr hz)]
  exact reflectedTubeTransverse_axis closing d hd z.1

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusFrontier
section
set_option maxHeartbeats 1200000
/-!
# Ambient frontier correspondence for the actual source annulus

Finite PL openness in equal dimensions, applied to the map and its
constructed inverse, identifies the entire ambient frontier. Thus the
source annulus chart supplies its seam correspondence without a new
boundary hypothesis. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Geometry

namespace Homeomorph.IsFinitePL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {S : Set E} {T : Set F} {c : S ≃ₜ T}

private theorem maps_interior (hc : c.IsFinitePL)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (p : S) (hp : (p : E) ∈ interior S) : (c p : F) ∈ interior T := by
  obtain ⟨f, hf, hfval⟩ := hc
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((hfval ⟨x, hx⟩).trans (hxy.trans (hfval ⟨y, hy⟩).symm))))
  have hsub : f '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfval ⟨x, hx⟩]
    exact (c ⟨x, hx⟩).property
  rw [hfval]
  exact interior_mono hsub (hf.mem_interior_image hdim hinj hp)

theorem mem_interior_iff_of_finrank_eq (hc : c.IsFinitePL)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (p : S) :
    (c p : F) ∈ interior T ↔ (p : E) ∈ interior S := by
  constructor
  · intro hp
    simpa only [c.symm_apply_apply] using maps_interior hc.symm hdim.symm (c p) hp
  · exact maps_interior hc hdim p

theorem mem_frontier_iff_of_finrank_eq (hc : c.IsFinitePL)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (p : S) :
    (c p : F) ∈ frontier T ↔ (p : E) ∈ frontier S := by
  have hmem := hc.mem_interior_iff_of_finrank_eq hdim p
  obtain ⟨_, hg, _⟩ := hc.symm
  obtain ⟨_, hf, _⟩ := hc
  rw [frontier, frontier, hf.isCompact.isClosed.closure_eq,
    hg.isCompact.isClosed.closure_eq, mem_sdiff, mem_sdiff,
    and_iff_right (c p).property, and_iff_right p.property]
  exact not_congr hmem

end Homeomorph.IsFinitePL
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ReflectedSourceAnnulus
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology PLAnnularStrip Dehn

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)

theorem reflectedTubeCoordinates_diagonal (closing : SignedAxisPermutation)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d)
    (j : Fin 2) (u s : ℝ) :
    reflectedTubeCoordinates closing a b L d hab hL hd
        ((u, if j = 0 then u else -u), s) =
      signedSheetStripMap j
        ((if j = 0 then (if closing.sign 0 then u / d else -(u / d)) else u / d),
          a + (b - a) / (2 * L) * s) := by
  fin_cases j <;> cases hs : closing.sign 0 <;>
    ext <;> simp [reflectedTubeCoordinates_apply, reflectedTubeTransverse_apply,
      SignedAxisPermutation.reflectionCoordinates, SignedAxisPermutation.reflectionFrame,
      SignedAxisPermutation.linear_apply, signedSquareToDiamond_apply,
      signedSheetStripMap_apply, hs, smul_eq_mul, div_eq_inv_mul] <;> ring

/-- The two actual cuts with exchanged equal-sign monodromy construct a
finite PL source annulus. Every parameter agrees with the two literal
diagonals of the normalized reflection tube, including both seam times. -/
theorem exists_reflected_source_annulus_of_cut_strips
    {X E : Type*} (f : V2 → X) (inverse : E → X) (sigma : P2 × ℝ → E)
    (closing : SignedAxisPermutation) (hswap : closing.swap = true)
    (hsign : closing.sign 0 = closing.sign 1)
    {a b L d : ℝ} (hab : a < b) (hd : 0 < d) (hwidth : 4 * d < L)
    (phi : Fin 2 → P2 → V2)
    (hPL : ∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hvalue : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      f (phi j z) = inverse (sigma (signedSheetStripMap j z)))
    (hclose : ∀ j u, u ∈ Icc (-1 : ℝ) 1 → phi j (u, a) = phi (closing.index j)
      ((if closing.sign j.rev then u else -u), b))
    (hfib : ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = closing.index j ∧
          w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = closing.index k ∧
          z.1 = (if closing.sign k.rev then w.1 else -w.1))))
    (A : Set V2)
    (haxis : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → (phi j z ∈ A ↔ z.1 = 0)) :
    ∃ c : squareAnnulus L d ≃ₜ (⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)),
      c.IsFinitePL ∧ c.symm.IsFinitePL ∧
      (∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
        f (c ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩) =
        if s ≤ 2 * L then
          normalizedReflectedTube closing a b L d hab (by linarith) hd (inverse ∘ sigma) ((u, u), s)
        else
          normalizedReflectedTube closing a b L d hab (by linarith) hd (inverse ∘ sigma)
            ((u, -u), s - 2 * L)) ∧
      ∀ p : squareAnnulus L d, (c p : V2) ∈ A ↔ depth L p = 0 := by
  have hL : 0 < L := by linarith
  have hab2 : a < 2 * b - a := by linarith
  have hsigns (j : Fin 2) : closing.sign j = closing.sign 0 := by
    fin_cases j
    · rfl
    · exact hsign.symm
  have hclose1 : ∀ u ∈ Icc (-1 : ℝ) 1,
      phi 1 (u, a) = phi 0 ((if closing.sign 0 then u else -u), b) := by
    intro u hu
    simpa [SignedAxisPermutation.index, jointSheetIndex, hswap, Fin.rev] using hclose 1 u hu
  have hfib' := hfib
  simp only [SignedAxisPermutation.index, jointSheetIndex, hswap, if_true, hsigns] at hfib'
  let psi := doubledSourceStrip (closing.sign 0) a b phi
  have hpsi : FinitePiecewiseAffineOn psi (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) :=
    doubledSourceStrip_finitePL (closing.sign 0) hab phi hPL hclose1
  obtain ⟨c, hc, _hci, hcvalue⟩ := exists_source_annulus_of_endpoint_strip hd hwidth hab2 psi hpsi
    (doubledSourceStrip_fibers (closing.sign 0) hab phi hfib')
  have himage : psi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) =
      ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    rw [doubledSourceStrip_image (closing.sign 0) hab phi hclose1]
    simp [Set.iUnion_fin_add_one_eq_iUnion_succ]
  let c' := c.trans (Homeomorph.setCongr himage)
  have hc' : c'.IsFinitePL := hc.setCongr rfl himage
  have hratio : (2 * b - a - a) / (4 * L) = (b - a) / (2 * L) := by
    field_simp
    ring
  have hval (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      (c' ⟨annulusMap L hL ((s : AddCircle (4 * L)), u),
        _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩ : V2) =
      psi (u / d, a + (b - a) / (2 * L) * s) := by
    change (c ⟨annulusMap L hL ((s : AddCircle (4 * L)), u),
      _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩ : V2) = _
    simpa only [hratio] using hcvalue s hs u
  have hz (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      (u / d, a + (b - a) / (2 * L) * s) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a) := by
    simpa only [sourceStripPeriodCoordinates_apply, hratio] using
      sourceStripPeriodCoordinates_mapsTo hL hd hab2 (show (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
  have htime (s : ℝ) : a + (b - a) / (2 * L) * s ≤ b ↔ s ≤ 2 * L := by
    have hp : 0 < (b - a) / (2 * L) := div_pos (sub_pos.mpr hab) (by positivity)
    have hend : (b - a) / (2 * L) * (2 * L) = b - a := div_mul_cancel₀ _ (by positivity)
    constructor <;> intro h <;> nlinarith
  refine ⟨c', hc', hc'.symm, ?_, ?_⟩
  · intro s hs u
    rw [hval s hs u]
    dsimp only [psi, doubledSourceStrip]
    simp only [htime]
    by_cases h : s ≤ 2 * L
    · simp only [if_pos h]
      rw [hvalue 0 ((if closing.sign 0 then u / d else -(u / d)),
        a + (b - a) / (2 * L) * s) ⟨?_, (hz s hs u).2.1, (htime s).mpr h⟩]
      · change _ = inverse (sigma (reflectedTubeCoordinates closing a b L d hab hL hd ((u, u), s)))
        have he := reflectedTubeCoordinates_diagonal closing a b L d hab hL hd 0 u s
        simp only [ite_true] at he
        rw [he]
      · have hu := (hz s hs u).1
        cases hh : closing.sign 0
        · change -(u / d) ∈ Icc (-1 : ℝ) 1
          constructor <;> linarith [hu.1, hu.2]
        · exact hu
    · simp only [if_neg h]
      rw [hvalue 1 (u / d, a + (b - a) / (2 * L) * s - (b - a)) ⟨(hz s hs u).1, ?_⟩]
      · change _ = inverse (sigma (reflectedTubeCoordinates closing a b L d hab hL hd ((u, -u), s - 2 * L)))
        have he := reflectedTubeCoordinates_diagonal closing a b L d hab hL hd 1 u (s - 2 * L)
        simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)] at he
        rw [he]
        have hend : (b - a) / (2 * L) * (2 * L) = b - a := div_mul_cancel₀ _ (by positivity)
        have ht : a + (b - a) / (2 * L) * s - (b - a) =
            a + (b - a) / (2 * L) * (s - 2 * L) := by nlinarith
        rw [ht]
      · have ht := (hz s hs u).2
        have hs' := mt (htime s).mp h
        constructor <;> linarith [ht.1, ht.2]
  · intro p
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    let u : Icc (-d) d := ⟨depth L p, mem_squareAnnulus_iff_depth.mp p.property⟩
    have hform : (⟨annulusMap L hL ((s : AddCircle (4 * L)), u),
        _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩ : squareAnnulus L d) = p :=
      Subtype.ext hsp.symm
    have hcval := hval s hs u
    rw [hform] at hcval
    rw [hcval, doubledSourceStrip_axis (closing.sign 0) phi A haxis _ (hz s hs u)]
    simp [u, hd.ne']

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentReflectedAnnulus
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology PLAnnularStrip Dehn

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Constructed physical reflection tube and its entire original source
annulus, with the literal parameter equations needed for insertion. -/
structure ComponentReflectionAnnulusData
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (i : old.Index) (L d : ℝ) where
  depth_pos : 0 < d
  width_small : 4 * d < L
  tube : P2 × ℝ → X
  source : Set V2
  chart : squareAnnulus L d ≃ₜ source
  tube_PL : PolyhedralPLInCharts e tube (singleReflectionTube L d)
  tube_fibers : ∀ z ∈ singleReflectionTube L d, ∀ w ∈ singleReflectionTube L d,
    tube z = tube w ↔ z = w ∨
      (z.1 = (w.1.1, -w.1.2) ∧ ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))
  tube_interior : tube '' singleReflectionTube L d ⊆ interior R
  source_interior : source ⊆ interior D2
  chart_PL : chart.IsFinitePL
  chart_inverse_PL : chart.symm.IsFinitePL
  period_value : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
    f (chart ⟨annulusMap L (by linarith [depth_pos, width_small]) ((s : AddCircle (4 * L)), u),
      _root_.Dehn.annulus_period_point_mem depth_pos width_small _ u⟩) =
      if s ≤ 2 * L then tube ((u, u), s) else tube ((u, -u), s - 2 * L)
  full_preimage : D2 ∩ f ⁻¹' (tube '' singleReflectionTube L d) = source
  double_trace : source ∩ doubleLocusOn f D2 = old.pieces i
  middle : ∀ p : squareAnnulus L d, (chart p : V2) ∈ old.pieces i ↔ depth L p = 0

/-- The actual cyclic model map and its local chart equations construct
the reflection tube and its whole finite PL source annulus. -/
theorem ComponentBranchModel.nonempty_reflected_annulus_of_cyclic_map
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hself : old.mate i = i) (hcore : D.core ⊆ interior R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (K : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hK : ∀ k, (K k).faces.Finite) (hKK : ∀ k, (K k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → V2) (C : ∀ k, RawCrossingChart e f R (x k) (y k))
    (hKC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (K k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (hsigma : ∀ k : Fin (n + 2), FinitePiecewiseAffineOn sigma
      (signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ)) (K k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (hcoords : ∀ k j z, z ∈ signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ signedTubeSheet j))
    (closing : SignedAxisPermutation)
    (hfib : ∀ z w : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (haxis : ∀ z ∈ signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (haxisimage : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) :
    Nonempty (ComponentReflectionAnnulusData old i L d) := by
  obtain ⟨hswap, hsign, phi, hPL, hvalue, hwhole, hselected, hclose, hphifib, htrace⟩ :=
    D.exists_self_paired_source_strips hself hcore t ht K hK hKK x y C hKC sigma hsigma himage
      label hcoords closing hfib haxis haxisimage P hP hinjP hPs
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have hL : 0 < L := by linarith
  let physical : P2 × ℝ → X := fun z => (D.inverse (sigma z) : X)
  let tau := normalizedReflectedTube closing (t 0) (t (Fin.last (n + 2))) L d hab hL hd physical
  obtain ⟨c, hc, hci, hperiod, hmiddle⟩ := exists_reflected_source_annulus_of_cut_strips f
    (fun z => (D.inverse z : X)) sigma closing hswap hsign hab hd hwidth phi hPL
      (fun j z hz => (hvalue j z hz).2.1) hclose hphifib (old.pieces i) hselected
  have hmaps : MapsTo sigma (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))))
      D.complex.space := by
    intro z hz
    obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
    exact hKK k (himage k ⟨hz.1, hk⟩)
  have hsource : (⋃ k : Fin (n + 2), signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ)) =
      signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have hsigmaPL : FinitePiecewiseAffineOn sigma
      (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) :=
    hsource ▸ FinitePiecewiseAffineOn.iUnion hsigma
  have hphysical : PolyhedralPLInCharts e physical
      (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
    obtain ⟨J, hJ, hJs, hface⟩ := hsigmaPL
    have h := D.inverse_PL.comp_finitePiecewiseAffineOn J hJ ⟨J, hJ, rfl, hface⟩
      (fun z hz => hmaps (hJs.subset hz))
    rwa [hJs] at h
  have hphysicalFib : ∀ z ∈ signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      ∀ w ∈ signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      physical z = physical w ↔ z = w ∨
        (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2)) ∧ closing.linear z.1 = w.1) ∨
        (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)) ∧ closing.linear w.1 = z.1) := by
    intro z hz w hw
    have heq : physical z = physical w ↔ sigma z = sigma w := by
      constructor
      · intro h
        exact (D.graph_inverse _ (hmaps hz)).symm.trans
          ((congrArg D.graph h).trans (D.graph_inverse _ (hmaps hw)))
      · exact congrArg (fun q => (D.inverse q : X))
    rw [heq]
    simpa only [Subtype.mk.injEq] using hfib ⟨z, hz⟩ ⟨w, hw⟩
  refine ⟨{
    depth_pos := hd, width_small := hwidth, tube := tau,
    source := ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))), chart := c,
    tube_PL := normalizedReflectedTube_polyhedralPL e closing (t 0) (t (Fin.last (n + 2)))
      L d hab hL hd physical hphysical,
    tube_fibers := normalizedReflectedTube_fibers closing hswap hsign (t 0)
      (t (Fin.last (n + 2))) L d hab hL hd physical hphysicalFib,
    tube_interior := ?_, source_interior := ?_, chart_PL := hc, chart_inverse_PL := hci,
    period_value := hperiod, full_preimage := ?_, double_trace := htrace, middle := hmiddle }⟩
  · rintro q ⟨z, _hz, rfl⟩
    exact hcore (D.inverse _).property
  · intro w hw
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
    have hv := hvalue j z hz
    have hint : f (phi j z) ∈ interior R := hv.2.1.symm ▸ hcore (D.inverse _).property
    have hnot : phi j z ∉ Q2 := fun h =>
      disjoint_interior_frontier.notMem_of_mem_left hint ((hfront _ hv.1).mpr h)
    rw [interior_closedBall _ one_ne_zero, mem_ball]
    exact lt_of_le_of_ne (mem_closedBall.mp hv.1) (fun h => hnot (mem_sphere.mpr h))
  · change D2 ∩ f ⁻¹' (normalizedReflectedTube closing (t 0) (t (Fin.last (n + 2)))
      L d hab hL hd physical '' singleReflectionTube L d) = _
    rw [normalizedReflectedTube_image]
    exact hwhole

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.JointSignTransport
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn.SignedJointCross

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (J : SignedJointCross E)

/-- Whole signed half-disks transport across an incident chart. The two
strict centroid signs determine the sign everywhere on the disk. -/
theorem side_iff_of_zero_and_endpoint_signs
    (mu : Fin 2 → E → ℝ) (hcont : ∀ j, ContinuousOn (mu j) J.disk)
    (hzero : ∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔ mu j z = 0))
    (eta : Fin 2 → Bool)
    (heta : ∀ j, if eta j then
      mu j (J.endpoint j.rev false) < 0 ∧ 0 < mu j (J.endpoint j.rev true)
      else 0 < mu j (J.endpoint j.rev false) ∧ mu j (J.endpoint j.rev true) < 0)
    (j : Fin 2) (b : Bool) (z : E) (hz : z ∈ J.disk) :
    side b (J.coordinate j z) ↔ side (if eta j then b else !b) (mu j z) := by
  have hhalf (j : Fin 2) (b : Bool) :
      MapsTo (mu j) (J.disk ∩ {z | side b (J.coordinate j z)})
        {y | side (if eta j then b else !b) y} := by
    have hd := J.half_ball j b
    have hboundary : (J.disk ∩ {z | side b (J.coordinate j z)}) ∩ {z | mu j z = 0} ⊆
        (J.rim ∩ {z | side b (J.coordinate j z)}) ∪ J.axis j :=
      fun z hz => Or.inr ⟨hz.1.1, (hzero j z hz.1.1).mpr hz.2⟩
    have hw : J.endpoint j.rev b ∈ J.disk ∩ {z | side b (J.coordinate j z)} := by
      refine ⟨J.disk_ball.1 (J.endpoint_mem_rim j.rev b), ?_⟩
      change side b (J.coordinate j (J.endpoint j.rev b))
      simpa only [Fin.rev_rev] using
        J.radius_side j.rev b _ (right_mem_segment ℝ _ _)
    have hi := heta j
    cases he : eta j <;> cases b
    · change MapsTo (mu j) _ (Ici 0)
      exact hd.mapsTo_nonneg_of_zeros_in_boundary (mu j) ((hcont j).mono inter_subset_left)
        hboundary ⟨J.endpoint j.rev false, hw, (show 0 < mu j (J.endpoint j.rev false) ∧
          mu j (J.endpoint j.rev true) < 0 from by simpa [he] using hi).1⟩
    · change MapsTo (mu j) _ (Iic 0)
      exact hd.mapsTo_nonpos_of_zeros_in_boundary (mu j) ((hcont j).mono inter_subset_left)
        hboundary ⟨J.endpoint j.rev true, hw, (show 0 < mu j (J.endpoint j.rev false) ∧
          mu j (J.endpoint j.rev true) < 0 from by simpa [he] using hi).2⟩
    · change MapsTo (mu j) _ (Iic 0)
      exact hd.mapsTo_nonpos_of_zeros_in_boundary (mu j) ((hcont j).mono inter_subset_left)
        hboundary ⟨J.endpoint j.rev false, hw, (show mu j (J.endpoint j.rev false) < 0 ∧
          0 < mu j (J.endpoint j.rev true) from by simpa [he] using hi).1⟩
    · change MapsTo (mu j) _ (Ici 0)
      exact hd.mapsTo_nonneg_of_zeros_in_boundary (mu j) ((hcont j).mono inter_subset_left)
        hboundary ⟨J.endpoint j.rev true, hw, (show mu j (J.endpoint j.rev false) < 0 ∧
          0 < mu j (J.endpoint j.rev true) from by simpa [he] using hi).2⟩
  refine ⟨fun h => hhalf j b ⟨hz, h⟩, ?_⟩
  intro h
  by_cases hs : side b (J.coordinate j z)
  · exact hs
  have ho : side (!b) (J.coordinate j z) := by
    cases b <;> exact le_of_lt (lt_of_not_ge hs)
  have hw := hhalf j (!b) ⟨hz, ho⟩
  have hnot : (if eta j then !b else !(!b)) = !(if eta j then b else !b) := by
    cases eta j <;> rfl
  change side (if eta j then !b else !(!b)) (mu j z) at hw
  rw [hnot] at hw
  have hboth (c : Bool) (x : ℝ) (ha : side c x) (hb : side (!c) x) : x = 0 := by
    cases c
    · exact le_antisymm ha hb
    · exact le_antisymm hb ha
  have hm := hboth (if eta j then b else !b) (mu j z) h hw
  have hc := (hzero j z hz).mpr hm
  cases b <;> simp [side, hc]

end PoincareMT.M76.Dehn.SignedJointCross
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.IncidentJointTransport
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- Connected source lifts construct the sheet swap, actual coface
centroids construct its signs, and these determine every closed half-disk. -/
theorem ComponentBranchModel.exists_incident_joint_transport
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p v : D.sample → ℝ × V3) (hps : p ∈ s) (hvs : v ∈ s)
    {x y x' y' : V2} (C : RawCrossingChart e f R x y) (C' : RawCrossingChart e f R x' y')
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source)
    (hC' : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C'.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C'.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C'.chart (D.inverse z) 0 = 0 ∧ C'.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C'.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C'.chart (D.inverse z) j.castSucc = 0})
    (J : SignedJointCross (D.sample → ℝ × V3))
    (hJ : J.disk = (D.complex.barycentricDualBlock s).space)
    (hcoord : J.coordinate = fun j z => C.chart (D.inverse z) j.castSucc)
    (hcoface : ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id) :
    ∃ (swap : Bool) (eta : Fin 2 → Bool),
      (∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
        C'.chart (D.inverse z) (jointSheetIndex swap j).castSucc = 0)) ∧
      (∀ j : Fin 2, if eta j then
        C'.chart (D.inverse (J.endpoint j.rev false)) (jointSheetIndex swap j).castSucc < 0 ∧
          0 < C'.chart (D.inverse (J.endpoint j.rev true)) (jointSheetIndex swap j).castSucc
        else
          0 < C'.chart (D.inverse (J.endpoint j.rev false)) (jointSheetIndex swap j).castSucc ∧
          C'.chart (D.inverse (J.endpoint j.rev true)) (jointSheetIndex swap j).castSucc < 0) ∧
      ∀ j b z, z ∈ J.disk →
        (SignedJointCross.side b (J.coordinate j z) ↔
          SignedJointCross.side (if eta j then b else !b)
            (C'.chart (D.inverse z) (jointSheetIndex swap j).castSucc)) := by
  classical
  let L := D.complex.barycentricDualBlock s
  have hLK : L.space ⊆ D.complex.space := (D.joint_subset_star hs hps).trans
    (SimplicialComplex.space_subset_of_le
      (show D.complex.closedStar p ≤ D.complex from fun _ ht => ht.1))
  have hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source :=
    fun _ hz => hC (D.joint_subset_star hs hps hz)
  have hLC' : MapsTo (fun z ↦ (D.inverse z : X)) L.space C'.chart.source :=
    fun _ hz => hC' (D.joint_subset_star hs hvs hz)
  obtain ⟨swap, hswap⟩ := D.exists_joint_sheet_swap hcore L
    (D.complex.barycentricDualBlock_finite s) hLK C C' hLC hLC' J hJ hcoord
  have hzero (j : Fin 2) (z : D.sample → ℝ × V3) (hz : z ∈ J.disk) :
      J.coordinate j z = 0 ↔ C'.chart (D.inverse z) (jointSheetIndex swap j).castSucc = 0 := by
    rw [hcoord]
    have hzL := hJ.subset hz
    fin_cases j
    · cases swap <;> simpa [jointSheetIndex] using hswap false z hzL
    · cases swap <;> simpa [jointSheetIndex] using hswap true z hzL
  obtain ⟨eta, heta⟩ := D.exists_incident_joint_signs hcore s hs hcard v hvs
    C' hC' hface haxis hsheet J hJ hcoface swap hzero
  have hcont (j : Fin 2) : ContinuousOn
      (fun z => C'.chart (D.inverse z) (jointSheetIndex swap j).castSucc) J.disk :=
    (continuous_apply _).comp_continuousOn
      (C'.chart.continuousOn.comp (D.inverse_PL.continuousOn.mono (hJ.subset.trans hLK))
        (fun _ hz => hLC' (hJ.subset hz)))
  exact ⟨swap, eta, hzero, heta, J.side_iff_of_zero_and_endpoint_signs
    (fun j z => C'.chart (D.inverse z) (jointSheetIndex swap j).castSucc)
    hcont hzero eta heta⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.OriginalIncidentJoints
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- Choose one raw chart at each actual axis vertex, then construct every
transverse joint with its incident sheet swaps and signs. No global sheet
ordering or joint maps are assumed. -/
theorem ComponentBranchModel.exists_incident_joints
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (x y : D.axis.vertices → V2) (C : ∀ v, RawCrossingChart e f R (x v) (y v)),
      (∀ v : D.axis.vertices, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space
        (C v).chart.source) ∧
      (∀ v : D.axis.vertices,
        (D.complex.closedStar v).AffineOnFaces (fun z ↦ (C v).chart (D.inverse z))) ∧
      (∀ (v : D.axis.vertices) z, z ∈ (D.complex.closedStar v).space →
        (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          (C v).chart (D.inverse z) 0 = 0 ∧ (C v).chart (D.inverse z) 1 = 0)) ∧
      (∀ (v : D.axis.vertices) (j : Fin 2),
        ((D.complex.closedStar v).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.closedStar v).space ∩
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ s ∈ D.axis.faces, s.card = 2 →
        ∃ (J : SignedJointCross (D.sample → ℝ × V3)),
          J.disk = (D.complex.barycentricDualBlock s).space ∧
          J.rim = ((D.complex.barycentricDualBlock s).link (s.centroid ℝ id)).space ∧
          J.center = s.centroid ℝ id ∧
          (∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
            t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id) ∧
          ∀ v : D.axis.vertices, (v : D.sample → ℝ × V3) ∈ s →
            ∃ (swap : Bool) (eta : Fin 2 → Bool),
              (∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
                (C v).chart (D.inverse z) (jointSheetIndex swap j).castSucc = 0)) ∧
              ∀ j b z, z ∈ J.disk →
                (SignedJointCross.side b (J.coordinate j z) ↔
                  SignedJointCross.side (if eta j then b else !b)
                    ((C v).chart (D.inverse z) (jointSheetIndex swap j).castSucc)) := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  choose x y C hC hface haxis hsheet using
    fun v : D.axis.vertices => D.exists_marked_raw_star v v.property
  refine ⟨x, y, C, hC, hface, haxis, hsheet, ?_⟩
  intro s hs hcard
  obtain ⟨p, hp⟩ := D.axis.nonempty_of_mem_faces hs
  obtain ⟨x0, y0, C0, J, hC0, _, _, hJ, hrim, hcoord, hcenter, hcoface⟩ :=
    D.exists_signed_joint_cross hcore s hs hcard p hp
  have hcoface' (j : Fin 2) (b : Bool) : ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
    obtain ⟨t, ht, hst, htc, he⟩ := hcoface j b
    exact ⟨t, ht.1.1, hst, htc, he⟩
  refine ⟨J, hJ, hrim, hcenter, hcoface', ?_⟩
  intro v hv
  obtain ⟨swap, eta, hzero, _, hside⟩ := D.exists_incident_joint_transport hcore s hs hcard
    p v hp hv C0 (C v) hC0 (hC v) (hface v) (haxis v) (hsheet v) J hJ hcoord hcoface'
  exact ⟨swap, eta, hzero, hside⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.JointQuarterMaps
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn.SignedJointCross

local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (J : SignedJointCross E)

/-- Extend prescribed radius maps across a literal quarter-disk. -/
theorem exists_quarter_extension (b c : Bool)
    (e : ∀ j d, signedTubeRadius j d ≃ₜ J.radius j d)
    (he : ∀ j d, (e j d).IsFinitePL)
    (heCenter : ∀ j d (x : signedTubeRadius j d),
      (e j d x : E) = J.center ↔ (x : P2) = (0, 0))
    (heEnd : ∀ j d (x : signedTubeRadius j d),
      (e j d x : E) = J.endpoint j d ↔ (x : P2) = signedTubeCorner j d) :
    ∃ f : signedTubeQuarter b c ≃ₜ J.quarter b c, f.IsFinitePL ∧
      (∀ x : signedTubeRadius 0 c,
        (f ⟨x, (signedTube_quarter_ball b c).1 (Or.inr (Or.inl x.property))⟩ : E) = e 0 c x) ∧
      ∀ x : signedTubeRadius 1 b,
        (f ⟨x, (signedTube_quarter_ball b c).1 (Or.inr (Or.inr x.property))⟩ : E) = e 1 b x := by
  have hSource := signedTube_cross_radius_inter b c
  have hCross := J.cross_radii b c
  have hoverlap (x : signedTubeRadius 0 c) :
      (x : P2) ∈ signedTubeRadius 1 b ↔ (e 0 c x : E) ∈ J.radius 1 b := by
    have hs : (x : P2) ∈ signedTubeRadius 1 b ↔ (x : P2) = (0, 0) := by
      constructor
      · intro hx
        exact hSource.subset ⟨x.property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    have ht : (e 0 c x : E) ∈ J.radius 1 b ↔ (e 0 c x : E) = J.center := by
      constructor
      · intro hx
        exact hCross.subset ⟨(e 0 c x).property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    exact hs.trans ((heCenter 0 c x).symm.trans ht.symm)
  have hagree (x : P2) (hx : x ∈ signedTubeRadius 0 c) (hy : x ∈ signedTubeRadius 1 b) :
      (e 0 c ⟨x, hx⟩ : E) = e 1 b ⟨x, hy⟩ := by
    have hz : x = (0, 0) := hSource.subset ⟨hx, hy⟩
    exact ((heCenter 0 c ⟨x, hx⟩).mpr hz).trans ((heCenter 1 b ⟨x, hy⟩).mpr hz).symm
  obtain ⟨r, hr, hr0, hr1⟩ := Homeomorph.exists_union_finitePL
    (e 0 c) (e 1 b) (he 0 c) (he 1 b) hoverlap hagree
  have hEnd0 : signedTubeCorner 0 c ∈ signedTubeRadialRim b c :=
    Or.inl (right_mem_segment ℝ _ _)
  have hEnd1 : signedTubeCorner 1 b ∈ signedTubeRadialRim b c :=
    Or.inr (right_mem_segment ℝ _ _)
  have hrEnd0 : (r ⟨signedTubeCorner 0 c, hEnd0⟩ : E) = J.endpoint 0 c :=
    (hr0 ⟨signedTubeCorner 0 c, right_mem_segment ℝ _ _⟩).trans
      ((heEnd 0 c ⟨signedTubeCorner 0 c, right_mem_segment ℝ _ _⟩).mpr rfl)
  have hrEnd1 : (r ⟨signedTubeCorner 1 b, hEnd1⟩ : E) = J.endpoint 1 b :=
    (hr1 ⟨signedTubeCorner 1 b, right_mem_segment ℝ _ _⟩).trans
      ((heEnd 1 b ⟨signedTubeCorner 1 b, right_mem_segment ℝ _ _⟩).mpr rfl)
  have hrBoundary (x : signedTubeRadialRim b c) :
      (x : P2) ∈ ({signedTubeCorner 0 c, signedTubeCorner 1 b} : Set P2) ↔
        (r x : E) ∈ ({J.endpoint 0 c, J.endpoint 1 b} : Set E) := by
    have h0 : (r x : E) = J.endpoint 0 c ↔ (x : P2) = signedTubeCorner 0 c := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans hrEnd0.symm)))
      · intro h
        exact (congrArg (fun y : signedTubeRadialRim b c => (r y : E))
          (show x = ⟨signedTubeCorner 0 c, hEnd0⟩ from Subtype.ext h)).trans hrEnd0
    have h1 : (r x : E) = J.endpoint 1 b ↔ (x : P2) = signedTubeCorner 1 b := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans hrEnd1.symm)))
      · intro h
        exact (congrArg (fun y : signedTubeRadialRim b c => (r y : E))
          (show x = ⟨signedTubeCorner 1 b, hEnd1⟩ from Subtype.ext h)).trans hrEnd1
    simp only [mem_insert_iff, mem_singleton_iff, h0, h1]
  have hOuter : IsFinitePLBallPair ℝ (signedTubeOuterArc b c)
      {signedTubeCorner 0 c, signedTubeCorner 1 b} := by
    simpa only [signedTubeOuterArc, pair_comm] using signedTube_segment_ball
      (signedTubeCorner 1 b) (signedTubeCorner 0 c)
      (signedTube_corner_ne_corner 1 b 0 c (by simp))
  obtain ⟨f, hf, hfR, _, _⟩ := (signedTube_quarter_ball b c).exists_extension_of_boundary_piece
    (J.quarter_ball b c) hOuter (J.quarter_boundary_arcs b c).2.1
    (signedTube_outer_inter_rim b c)
    (by simpa only [inter_comm] using (J.quarter_boundary_arcs b c).2.2) r hr hrBoundary
  refine ⟨f, hf, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inl x.property⟩)).trans (hr0 x)
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inr x.property⟩)).trans (hr1 x)

/-- Construct all four radius maps once and retain them across all four
quarter extensions. -/
theorem exists_quarter_maps :
    ∃ (r : ∀ j b, signedTubeRadius j b ≃ₜ J.radius j b)
      (q : ∀ b c, signedTubeQuarter b c ≃ₜ J.quarter b c),
      (∀ j b, (r j b).IsFinitePL) ∧ (∀ b c, (q b c).IsFinitePL) ∧
      (∀ j b (x : signedTubeRadius j b), (r j b x : E) = J.center ↔ (x : P2) = (0, 0)) ∧
      (∀ j b (x : signedTubeRadius j b),
        (r j b x : E) = J.endpoint j b ↔ (x : P2) = signedTubeCorner j b) ∧
      (∀ b c (x : signedTubeRadius 0 c),
        (q b c ⟨x, (signedTube_quarter_ball b c).1 (Or.inr (Or.inl x.property))⟩ : E) = r 0 c x) ∧
      ∀ b c (x : signedTubeRadius 1 b),
        (q b c ⟨x, (signedTube_quarter_ball b c).1 (Or.inr (Or.inr x.property))⟩ : E) = r 1 b x := by
  choose r hr hc he using fun (j : Fin 2) (b : Bool) =>
    (signedTube_radius_ball j b).exists_marked_interval_homeomorph
      (J.radius_ball j b) (signedTube_corner_ne_center j b).symm (J.endpoint_ne_center j b).symm
  choose q hq hq0 hq1 using fun b c => J.exists_quarter_extension b c r hr hc he
  exact ⟨r, q, hr, hq, hc, he, hq0, hq1⟩

end PoincareMT.M76.Dehn.SignedJointCross
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.JointDiamondMap
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn.SignedJointCross

local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (J : SignedJointCross E)

/-- Paste the four constructed extensions into one finite PL joint map,
with exact whole-quarter and whole-sheet preimages and prescribed corners. -/
theorem exists_diamond_map :
    ∃ H : signedTubeDiamond ≃ₜ J.disk, H.IsFinitePL ∧
      (∀ b c (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter b c ↔ (H x : E) ∈ J.quarter b c) ∧
      (∀ j (x : signedTubeDiamond), (x : P2) ∈ signedTubeSheet j ↔ (H x : E) ∈ J.axis j) ∧
      (H ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, signedTube_center_mem⟩⟩⟩ : E) =
        J.center ∧
      ∀ j b, (H ⟨signedTubeCorner j b,
        signedTubeRadius_subset_diamond j b (right_mem_segment ℝ _ _)⟩ : E) = J.endpoint j b := by
  classical
  obtain ⟨er, f, her, hf, herCenter, herEnd, hkeep0, hkeep1⟩ := J.exists_quarter_maps
  have hSrc0 (b c : Bool) : signedTubeRadius 0 c ⊆ signedTubeQuarter b c :=
    fun _ hx => (signedTube_quarter_ball b c).1 (Or.inr (Or.inl hx))
  have hSrc1 (b c : Bool) : signedTubeRadius 1 b ⊆ signedTubeQuarter b c :=
    fun _ hx => (signedTube_quarter_ball b c).1 (Or.inr (Or.inr hx))
  have hTgt0 (b c : Bool) : J.radius 0 c ⊆ J.quarter b c :=
    fun _ hx => (J.quarter_ball b c).1 (Or.inr (Or.inl hx))
  have hTgt1 (b c : Bool) : J.radius 1 b ⊆ J.quarter b c :=
    fun _ hx => (J.quarter_ball b c).1 (Or.inr (Or.inr hx))
  have hRad0 (b c : Bool) (x : signedTubeQuarter b c) :
      (x : P2) ∈ signedTubeRadius 0 c ↔ (f b c x : E) ∈ J.radius 0 c :=
    (f b c).mem_subset_iff_of_extension (er 0 c) (hSrc0 b c) (hTgt0 b c)
      (fun z => Subtype.ext (hkeep0 b c z)) x
  have hRad1 (b c : Bool) (x : signedTubeQuarter b c) :
      (x : P2) ∈ signedTubeRadius 1 b ↔ (f b c x : E) ∈ J.radius 1 b :=
    (f b c).mem_subset_iff_of_extension (er 1 b) (hSrc1 b c) (hTgt1 b c)
      (fun z => Subtype.ext (hkeep1 b c z)) x
  have hZero (b c : Bool) : (0, 0) ∈ signedTubeQuarter b c :=
    hSrc0 b c (left_mem_segment ℝ _ _)
  have hCenter (b c : Bool) : (f b c ⟨(0, 0), hZero b c⟩ : E) = J.center :=
    (hkeep0 b c ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((herCenter 0 c ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)
  have hCenterIff (b c : Bool) (x : signedTubeQuarter b c) :
      (x : P2) = (0, 0) ↔ (f b c x : E) = J.center := by
    constructor
    · intro hx
      exact (congrArg (fun z : signedTubeQuarter b c => (f b c z : E))
        (show x = ⟨(0, 0), hZero b c⟩ from Subtype.ext hx)).trans (hCenter b c)
    · intro hx
      exact congrArg Subtype.val ((f b c).injective (Subtype.ext (hx.trans (hCenter b c).symm)))
  have hoverlap (u v : Bool × Bool) (x : signedTubeQuarter u.1 u.2) :
      (x : P2) ∈ signedTubeQuarter v.1 v.2 ↔ (f u.1 u.2 x : E) ∈ J.quarter v.1 v.2 := by
    rcases u with ⟨b, c⟩
    rcases v with ⟨b', c'⟩
    dsimp only at x ⊢
    by_cases hb : b = b'
    · subst b'
      by_cases hc : c = c'
      · subst c'
        exact iff_of_true x.property (f b c x).property
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hs : (x : P2) ∈ signedTubeQuarter b (!c) ↔ (x : P2) ∈ signedTubeRadius 1 b := by
          rw [← signedTube_quarter_inter_delta b c]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f b c x : E) ∈ J.quarter b (!c) ↔ (f b c x : E) ∈ J.radius 1 b := by
          rw [← (J.quarter_intersections b c).1]
          simp only [mem_inter_iff, (f b c x).property, true_and]
        exact hs.trans ((hRad1 b c x).trans ht.symm)
    · have hn : b' = !b := Bool.eq_not_of_ne (Ne.symm hb)
      subst b'
      by_cases hc : c = c'
      · subst c'
        have hs : (x : P2) ∈ signedTubeQuarter (!b) c ↔ (x : P2) ∈ signedTubeRadius 0 c := by
          rw [← signedTube_quarter_inter_eps b c]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f b c x : E) ∈ J.quarter (!b) c ↔ (f b c x : E) ∈ J.radius 0 c := by
          rw [← (J.quarter_intersections b c).2.1]
          simp only [mem_inter_iff, (f b c x).property, true_and]
        exact hs.trans ((hRad0 b c x).trans ht.symm)
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hs : (x : P2) ∈ signedTubeQuarter (!b) (!c) ↔ (x : P2) = (0, 0) := by
          rw [← mem_singleton_iff, ← signedTube_quarter_inter_opposite b c]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f b c x : E) ∈ J.quarter (!b) (!c) ↔ (f b c x : E) = J.center := by
          rw [← mem_singleton_iff, ← (J.quarter_intersections b c).2.2]
          simp only [mem_inter_iff, (f b c x).property, true_and]
        exact hs.trans ((hCenterIff b c x).trans ht.symm)
  have hagree (u v : Bool × Bool) (x : P2)
      (hx : x ∈ signedTubeQuarter u.1 u.2) (hy : x ∈ signedTubeQuarter v.1 v.2) :
      (f u.1 u.2 ⟨x, hx⟩ : E) = f v.1 v.2 ⟨x, hy⟩ := by
    rcases u with ⟨b, c⟩
    rcases v with ⟨b', c'⟩
    dsimp only at hx hy ⊢
    by_cases hb : b = b'
    · subst b'
      by_cases hc : c = c'
      · subst c'
        rfl
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hr : x ∈ signedTubeRadius 1 b := (signedTube_quarter_inter_delta b c).subset ⟨hx, hy⟩
        exact (hkeep1 b c ⟨x, hr⟩).trans (hkeep1 b (!c) ⟨x, hr⟩).symm
    · have hn : b' = !b := Bool.eq_not_of_ne (Ne.symm hb)
      subst b'
      by_cases hc : c = c'
      · subst c'
        have hr : x ∈ signedTubeRadius 0 c := (signedTube_quarter_inter_eps b c).subset ⟨hx, hy⟩
        exact (hkeep0 b c ⟨x, hr⟩).trans (hkeep0 (!b) c ⟨x, hr⟩).symm
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hz : x = (0, 0) := (signedTube_quarter_inter_opposite b c).subset ⟨hx, hy⟩
        exact ((hCenterIff b c ⟨x, hx⟩).mp hz).trans
          ((hCenterIff (!b) (!c) ⟨x, hy⟩).mp hz).symm
  obtain ⟨G, hG, hGkeep⟩ := Homeomorph.exists_iUnion_finitePL
    (fun u : Bool × Bool => signedTubeQuarter u.1 u.2)
    (fun u : Bool × Bool => J.quarter u.1 u.2)
    (fun u => f u.1 u.2) (fun u => hf u.1 u.2) hoverlap hagree
  have hSource : (⋃ u : Bool × Bool, signedTubeQuarter u.1 u.2) = signedTubeDiamond := by
    ext x
    simp only [signedTubeDiamond, mem_iUnion, Prod.exists]
  have hTarget : (⋃ u : Bool × Bool, J.quarter u.1 u.2) = J.disk := by
    calc
      (⋃ u : Bool × Bool, J.quarter u.1 u.2) = ⋃ b, ⋃ c, J.quarter b c := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = J.disk := J.quarter_union
  let H : signedTubeDiamond ≃ₜ J.disk :=
    (Homeomorph.setCongr hSource.symm).trans (G.trans (Homeomorph.setCongr hTarget))
  have hH : H.IsFinitePL := hG.setCongr hSource hTarget
  have hKeep (b c : Bool) (x : signedTubeQuarter b c) :
      (H ⟨x, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, x.property⟩⟩⟩ : E) = f b c x := hGkeep (b, c) x
  have hRadius (j : Fin 2) (b : Bool) (x : signedTubeRadius j b) :
      (H ⟨x, signedTubeRadius_subset_diamond j b x.property⟩ : E) = er j b x := by
    fin_cases j
    · exact (hKeep false b ⟨x, hSrc0 false b x.property⟩).trans (hkeep0 false b x)
    · exact (hKeep b false ⟨x, hSrc1 b false x.property⟩).trans (hkeep1 b false x)
  have hRadIff (j : Fin 2) (b : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeRadius j b ↔ (H x : E) ∈ J.radius j b :=
    H.mem_subset_iff_of_extension (er j b) (signedTubeRadius_subset_diamond j b)
      (fun _ hz => (J.radius_subset_axis j b hz).1) (fun z => Subtype.ext (hRadius j b z)) x
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro b c x
    exact H.mem_subset_iff_of_extension (f b c)
      (fun _ hz => mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, hz⟩⟩)
      (fun _ hz => hz.1) (fun z => Subtype.ext (hKeep b c z)) x
  · intro j x
    change (x : P2) ∈ signedTubeRadius j false ∪ signedTubeRadius j true ↔ (H x : E) ∈ J.axis j
    rw [show J.axis j = J.radius j false ∪ J.radius j true from J.axis_radii j]
    exact or_congr (hRadIff j false x) (hRadIff j true x)
  · exact (hKeep false false ⟨(0, 0), signedTube_center_mem⟩).trans (hCenter false false)
  · intro j b
    exact (hRadius j b ⟨signedTubeCorner j b, right_mem_segment ℝ _ _⟩).trans
      ((herEnd j b ⟨signedTubeCorner j b, right_mem_segment ℝ _ _⟩).mpr rfl)

end PoincareMT.M76.Dehn.SignedJointCross
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.IncidentQuarterGeometry
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn.SignedJointCross

local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (J : SignedJointCross E)

/-- Every quarter in an incident chart is a literal constructed quarter
of the same joint, even when the sheet labels exchange. -/
theorem incident_quarter_geometry
    (mu : Fin 2 → E → ℝ) (swap : Bool) (eta signs : Fin 2 → Bool)
    (hzero : ∀ j z, z ∈ J.disk →
      (J.coordinate j z = 0 ↔ mu (jointSheetIndex swap j) z = 0))
    (hside : ∀ j b z, z ∈ J.disk →
      (side b (J.coordinate j z) ↔
        side (if eta j then b else !b) (mu (jointSheetIndex swap j) z))) :
    let Q := {z | z ∈ J.disk ∧ ∀ j, side (signs j) (mu j z)}
    let U := (Q ∩ {z | mu 0 z = 0}) ∪ (Q ∩ {z | mu 1 z = 0})
    let O := Q ∩ J.rim
    ∃ a b : E, a ≠ b ∧ IsFinitePLBallPair P2 Q (O ∪ U) ∧
      IsFinitePLBallPair ℝ U {a, b} ∧ IsFinitePLBallPair ℝ O {a, b} ∧ U ∩ O = {a, b} := by
  let Q := {z | z ∈ J.disk ∧ ∀ j, side (signs j) (mu j z)}
  let U := (Q ∩ {z | mu 0 z = 0}) ∪ (Q ∩ {z | mu 1 z = 0})
  let O := Q ∩ J.rim
  let ss (j : Fin 2) := if eta j then signs (jointSheetIndex swap j) else
    !(signs (jointSheetIndex swap j))
  have hidx (j : Fin 2) : jointSheetIndex swap (jointSheetIndex swap j) = j := by
    cases swap <;> simp [jointSheetIndex]
  have hsign (j : Fin 2) (z : E) (hz : z ∈ J.disk) :
      side (ss j) (J.coordinate j z) ↔ side (signs (jointSheetIndex swap j))
        (mu (jointSheetIndex swap j) z) := by
    have h := hside j (ss j) z hz
    cases he : eta j <;> simpa only [ss, he, Bool.false_eq_true, if_false, if_true,
      Bool.not_not] using h
  have hQ : Q = J.quarter (ss 0) (ss 1) := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, (hsign 0 z hz).mpr (h _), (hsign 1 z hz).mpr (h _)⟩
    · rintro ⟨hz, h0, h1⟩
      refine ⟨hz, ?_⟩
      intro k
      have hj : ∀ j, side (ss j) (J.coordinate j z) := by
        intro j
        fin_cases j
        · exact h0
        · exact h1
      simpa only [hidx] using (hsign (jointSheetIndex swap k) z hz).mp (hj _)
  have hzeros (z : E) (hz : z ∈ J.disk) :
      (mu 0 z = 0 ∨ mu 1 z = 0) ↔ (J.coordinate 0 z = 0 ∨ J.coordinate 1 z = 0) := by
    have h0 := hzero 0 z hz
    have h1 := hzero 1 z hz
    cases swap
    · exact (or_congr h0 h1).symm
    · exact or_comm.trans (or_congr h0 h1).symm
  have hU : U = J.radius 0 (ss 1) ∪ J.radius 1 (ss 0) := by
    rw [← J.quarter_axis_zero (ss 0) (ss 1), ← J.quarter_axis_one (ss 0) (ss 1)]
    ext z
    change ((z ∈ Q ∧ mu 0 z = 0) ∨ (z ∈ Q ∧ mu 1 z = 0)) ↔ _
    constructor
    · intro hz
      have hzQ : z ∈ Q := hz.elim And.left And.left
      have hz0 := (hzeros z hzQ.1).mp (hz.elim (Or.inl ∘ And.right) (Or.inr ∘ And.right))
      exact hz0.elim (fun h => Or.inl ⟨hQ.subset hzQ, hzQ.1, h⟩)
        (fun h => Or.inr ⟨hQ.subset hzQ, hzQ.1, h⟩)
    · intro hz
      have hzQ : z ∈ Q := hQ.symm.subset (hz.elim And.left And.left)
      have hz0 := (hzeros z hzQ.1).mpr
        (hz.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2))
      exact hz0.elim (fun h => Or.inl ⟨hzQ, h⟩) (fun h => Or.inr ⟨hzQ, h⟩)
  have hO : O = J.quarter (ss 0) (ss 1) ∩ J.rim := congrArg (fun A => A ∩ J.rim) hQ
  have hab : J.endpoint 0 (ss 1) ≠ J.endpoint 1 (ss 0) := by
    intro he
    exact J.endpoint_ne_center 0 (ss 1) ((J.cross_radii (ss 0) (ss 1)).subset
      ⟨right_mem_segment ℝ _ _, he ▸ right_mem_segment ℝ _ _⟩)
  have hg := J.quarter_boundary_arcs (ss 0) (ss 1)
  change ∃ a b : E, a ≠ b ∧ IsFinitePLBallPair P2 Q (O ∪ U) ∧
    IsFinitePLBallPair ℝ U {a, b} ∧ IsFinitePLBallPair ℝ O {a, b} ∧ U ∩ O = {a, b}
  refine ⟨J.endpoint 0 (ss 1), J.endpoint 1 (ss 0), hab, ?_, ?_, ?_, ?_⟩
  · simpa only [hQ, hU, hO] using J.quarter_ball (ss 0) (ss 1)
  · simpa only [hU] using hg.1
  · simpa only [hO] using hg.2.1
  · simpa only [hU, hO] using hg.2.2

end PoincareMT.M76.Dehn.SignedJointCross
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ConvexCoordinateSection
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- A split affine section of a compact convex polytope, cut by finitely
many strict-feasible linear halfspaces, is a finite PL ball with its full rim. -/
theorem isFinitePLBallPair_convex_coordinate_section
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {α β : Type} [Fintype α] [Fintype β]
    (C0 : Set V3) (hC : IsCompact C0) (hcv : Convex ℝ C0)
    (hC0 : (0 : V3) ∈ interior C0) (L : β → V3 →ₗ[ℝ] ℝ)
    (hrep : C0 = {x | ∀ j, L j x ≤ 1})
    (a : Y →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] Y) (hleft : Function.LeftInverse r a)
    (ha0 : a 0 = 0) (cuts : α → Y →ₗ[ℝ] ℝ)
    (hpos : ∃ v : Y, ∀ i, 0 < cuts i v) :
    IsFinitePLBallPair Y {w | a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w}
      {w | (a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w) ∧
        (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
  classical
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

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.VertexCoordinateModel
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- Rectify an actual interior vertex block while preserving every
centered coordinate zero, sign, and the whole original link. -/
theorem exists_original_vertex_coordinate_model
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {C : Set X}
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (v : E) (hvK : v ∈ K.vertices) (hvC : (g v : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z))) :
    let V := K.barycentricDualBlock {v}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.IsFinitePL ∧ theta.symm.IsFinitePL ∧
      (∀ z : V.space, (z : E) ∈ (V.link v).space ↔ (theta z : V3) ∈ frontier C0) ∧
      ∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g v)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g v)) j) := by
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

  have hVfin : V.faces.Finite := K.barycentricDualBlock_finite {v}
  let I := hf.embeddedImage hfi
  have hI : I.faces.Finite := hf.embeddedImage_finite hfi hVfin
  have hIs : I.space = f '' V.space := hf.embeddedImage_space hfi
  have hIstar : (I.closedStar 0).space = f '' V.space := by
    simpa only [hfp, hVself] using hf.embeddedImage_closedStar_space hfi hvV
  have hIlink : (I.link 0).space = f '' (V.link v).space := by
    simpa only [hfp] using hf.embeddedImage_link_space hfi hvV
  have hzI : (0 : V3) ∈ I.vertices := by
    rw [hf.embeddedImage_vertices hfi]
    exact ⟨v, hvV, hfp⟩
  obtain ⟨C0, L, T, hC, hcv, hC0, hL, hrep, hT, hTlink, hcuts⟩ :=
    I.exists_finitePL_closedStar_chart_preserving_cut_family hI hzI
      (hIs.symm ▸ hfint) (ContinuousLinearEquiv.refl ℝ V3)
      (fun j : Fin 3 => LinearMap.proj j)
  let u : V.space ≃ₜ (I.closedStar 0).space :=
    (hf.homeomorphImage hVfin hfi).trans (Homeomorph.setCongr hIstar.symm)
  have hu : u.IsFinitePL := ⟨f, hf.finitePiecewiseAffineOn hVfin, fun _ => rfl⟩
  let theta : V.space ≃ₜ C0 := u.trans T
  have htheta : theta.IsFinitePL := hu.trans hT
  have hlinksub : (V.link v).space ⊆ V.space :=
    space_subset_of_le (show V.link v ≤ V from fun _ hs => hs.1)
  have hlink (z : V.space) : (z : E) ∈ (V.link v).space ↔ (theta z : V3) ∈ frontier C0 := by
    have hfz : f z ∈ (I.link 0).space ↔ (z : E) ∈ (V.link v).space := by
      rw [hIlink]
      exact ⟨fun ⟨w, hw, he⟩ => hfi (hlinksub hw) z.property he ▸ hw,
        fun hz => mem_image_of_mem f hz⟩
    exact hfz.symm.trans (hTlink (u z))
  have hmarks (j : Fin 3) (z : V.space) :
      ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j) := hcuts j (u z)

  exact ⟨C0, L, theta, hC, hcv, hC0, hL, hrep, htheta, htheta.symm, hlink, hmarks⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.CoordinateModelPlanes
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

/-- The two coordinates remaining in each coordinate plane. -/
def coordinatePlaneIndex : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

open Classical in
/-- All coordinate plane sectors in one actual finite PL coordinate
model are disks with the full link and active coordinate axes as boundary. -/
theorem finitePL_coordinate_model_planes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W rim : Set E) (f : E → V3)
    (C0 : Set V3) (hC : IsCompact C0) (hcv : Convex ℝ C0)
    (hC0 : (0 : V3) ∈ interior C0) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
    (hrep : C0 = {x | ∀ j, L j x ≤ 1})
    (theta : W ≃ₜ C0) (htheta : theta.IsFinitePL)
    (hlink : ∀ z : W, (z : E) ∈ rim ↔ (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ j (z : W), ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j)) :
    ∀ (j : Fin 3) (active signs : Fin 2 → Bool),
      IsFinitePLBallPair P2
        {z | z ∈ W ∧ f z j = 0 ∧ ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ f z (coordinatePlaneIndex j k)
          else f z (coordinatePlaneIndex j k) ≤ 0}
        {z | z ∈ W ∧ f z j = 0 ∧
          (∀ k : Fin 2, active k = true →
            if signs k then 0 ≤ f z (coordinatePlaneIndex j k)
            else f z (coordinatePlaneIndex j k) ≤ 0) ∧
          (z ∈ rim ∨ ∃ k : Fin 2, active k = true ∧ f z (coordinatePlaneIndex j k) = 0)} := by
  classical
  obtain ⟨q, hq, hqval⟩ := htheta.symm
  have hqin (x : V3) (hx : x ∈ C0) : q x ∈ W := by
    rw [← hqval ⟨x, hx⟩]
    exact (theta.symm ⟨x, hx⟩).property
  have hforward (x : V3) (hx : x ∈ C0) : (theta ⟨q x, hqin x hx⟩ : V3) = x := by
    have he : (⟨q x, hqin x hx⟩ : W) = theta.symm ⟨x, hx⟩ :=
      Subtype.ext (hqval ⟨x, hx⟩).symm
    rw [he, theta.apply_symm_apply]
  have hback (z : W) : q (theta z) = z := by
    rw [← hqval (theta z), theta.symm_apply_apply]
  have hqi : InjOn q C0 := by
    intro x hx y hy he
    have he' : (⟨q x, hqin x hx⟩ : W) = ⟨q y, hqin y hy⟩ := Subtype.ext he
    have ht := congrArg (fun z : W => (theta z : V3)) he'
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
  have hqfront (x : V3) (hx : x ∈ C0) : x ∈ frontier C0 ↔ q x ∈ rim := by
    rw [hlink ⟨q x, hqin x hx⟩, hforward x hx]
  have himage (P : V3 → Prop) (Q : E → Prop)
      (hPQ : ∀ x ∈ C0, P x ↔ Q (q x)) :
      q '' {x | x ∈ C0 ∧ P x} = {z | z ∈ W ∧ Q z} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hqin x hx.1, (hPQ x hx.1).mp hx.2⟩
    · rintro ⟨hz, hQ⟩
      refine ⟨theta ⟨z, hz⟩, ⟨(theta ⟨z, hz⟩).property, ?_⟩, hback ⟨z, hz⟩⟩
      apply (hPQ _ (theta ⟨z, hz⟩).property).mpr
      simpa only [hback] using hQ
  have hsection {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y] {α : Type} [Fintype α]
      (a : Y →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] Y) (hleft : Function.LeftInverse r a)
      (ha0 : a 0 = 0) (cuts : α → Y →ₗ[ℝ] ℝ)
      (hpos : ∃ v : Y, ∀ i, 0 < cuts i v) :
      IsFinitePLBallPair Y {w | a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w}
        {w | (a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w) ∧
          (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} :=
    isFinitePLBallPair_convex_coordinate_section C0 hC hcv hC0 L hrep a r hleft ha0 cuts hpos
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
        {z | z ∈ W ∧ f z j = 0 ∧ ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0}
        {z | z ∈ W ∧ f z j = 0 ∧
          (∀ k : Fin 2, active k = true →
            if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
          (z ∈ rim ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0)} := by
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
        (z ∈ rim ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0))
      (fun x hx => (hqzero x hx j).and
        ((forall_congr' fun k => forall_congr' fun (_ : active k = true) =>
          hqside x hx (idx j k) (signs k)).and
          ((hqfront x hx).or (exists_congr fun k =>
            and_congr_right' (hqzero x hx (idx j k))))))
    simpa only [hbdy, hrim] using hb

  exact hplane

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallPreimages
section
set_option maxHeartbeats 1200000
/-!
# Pulling back a finite PL ball pair through a carrier chart

The inverse PL map transports a ball lying in the target to
its exact source preimage, including the entire specified rim.
See Hudson 1969, pp. 15--19 and M76 derivation 165.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A finite PL carrier chart pulls a target ball pair back to
the exact source preimages under any ambient representative.
The intersections with the source exclude arbitrary values of
that representative outside its carrier. See Hudson pp. 15--19
and M76 derivation 165. -/
theorem IsFinitePL.preimage_ballPair {s : Set E} {t a b : Set F}
    {e : s ≃ₜ t} (he : e.IsFinitePL) (ha : IsFinitePLBallPair V a b)
    (hat : a ⊆ t) {f : E → F} (hf : ∀ x : s, (e x : F) = f x) :
    IsFinitePLBallPair V (s ∩ f ⁻¹' a) (s ∩ f ⁻¹' b) := by
  obtain ⟨g, hg, hge⟩ := he.symm
  have hginj : InjOn g t := by
    intro x hx y hy hxy
    have h : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hge] using hxy
    exact congrArg Subtype.val (e.symm.injective h)
  have himage (c : Set F) (hc : c ⊆ t) : g '' c = s ∩ f ⁻¹' c := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : g y ∈ s := hge ⟨y, hc hy⟩ ▸ (e.symm ⟨y, hc hy⟩).property
      refine ⟨hmem, ?_⟩
      have heq : e.symm ⟨y, hc hy⟩ = ⟨g y, hmem⟩ := Subtype.ext (hge _)
      have hyf : f (g y) = y := by
        rw [← hf ⟨g y, hmem⟩, ← heq, e.apply_symm_apply]
      change f (g y) ∈ c
      rw [hyf]
      exact hy
    · rintro ⟨hxs, hfx⟩
      refine ⟨f x, hfx, ?_⟩
      have hfxmem : f x ∈ t := hc hfx
      rw [← hge ⟨f x, hfxmem⟩]
      have heq : (⟨f x, hfxmem⟩ : t) = e ⟨x, hxs⟩ :=
        Subtype.ext (hf ⟨x, hxs⟩).symm
      rw [heq, e.symm_apply_apply]
  have h := ha.image_of_subset hg hat hginj
  rw [himage a hat, himage b (ha.1.trans hat)] at h
  exact h

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.CoordinateModelAxis
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

/-- The whole common axis in the same coordinate model is a finite PL
interval whose two endpoints are exactly its intersection with the link. -/
theorem finitePL_coordinate_model_axis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W rim : Set E) (f : E → V3)
    (C0 : Set V3) (hC : IsCompact C0) (hcv : Convex ℝ C0)
    (hC0 : (0 : V3) ∈ interior C0) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
    (hrep : C0 = {x | ∀ j, L j x ≤ 1})
    (theta : W ≃ₜ C0) (htheta : theta.IsFinitePL)
    (hlink : ∀ z : W, (z : E) ∈ rim ↔ (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ j (z : W), ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j)) :
    IsFinitePLBallPair ℝ {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0}
      {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0 ∧ z ∈ rim} := by
  classical
  let ax : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
    if j = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  let az : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
  have hleft : Function.LeftInverse az ax := by intro t; simp [ax, az]
  have ha0 : ax 0 = 0 := by ext j; fin_cases j <;> simp [ax]
  have hax (x : V3) : ax (az x) = x ↔ x 0 = 0 ∧ x 1 = 0 := by
    simp [ax, az, funext_iff, Fin.forall_fin_succ, eq_comm]
  have hsection := isFinitePLBallPair_convex_coordinate_section C0 hC hcv hC0 L hrep
    ax az hleft ha0 (fun e : Empty => nomatch e) ⟨0, fun e => nomatch e⟩
  have hb : IsFinitePLBallPair ℝ {t | ax t ∈ C0} {t | ax t ∈ C0 ∧ ax t ∈ frontier C0} := by
    simpa using hsection
  have himage (A : Set V3) : ax '' {t | ax t ∈ A} = {x | x ∈ A ∧ x 0 = 0 ∧ x 1 = 0} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, (hax _).mp (by rw [hleft])⟩
    · rintro ⟨hx, h0, h1⟩
      exact ⟨az x, by change ax (az x) ∈ A; rwa [(hax x).mpr ⟨h0, h1⟩],
        (hax x).mpr ⟨h0, h1⟩⟩
  have hrimimage : ax '' {t | ax t ∈ C0 ∧ ax t ∈ frontier C0} =
      {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x ∈ frontier C0} := by
    have h := himage (C0 ∩ frontier C0)
    convert h using 1 <;> ext x <;> simp only [mem_ofPred_eq, mem_inter_iff] <;> tauto
  have haxis : IsFinitePLBallPair ℝ {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0}
      {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x ∈ frontier C0} := by
    simpa only [himage, hrimimage] using hb.affine_image ax hleft.injective.injOn
  obtain ⟨t, ht, htval⟩ := htheta
  have hpre := (show theta.IsFinitePL from ⟨t, ht, htval⟩).preimage_ballPair haxis
    (fun _ hz => hz.1) htval
  have hbody : W ∩ t ⁻¹' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0} =
      {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0} := by
    ext z
    by_cases hz : z ∈ W
    · have htz : t z ∈ C0 := htval ⟨z, hz⟩ ▸ (theta ⟨z, hz⟩).property
      have h0 := (hmarks 0 ⟨z, hz⟩).1
      have h1 := (hmarks 1 ⟨z, hz⟩).1
      simp only [htval] at h0 h1
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hz, htz, true_and, h0, h1]
    · simp [hz]
  have hrim : W ∩ t ⁻¹' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x ∈ frontier C0} =
      {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0 ∧ z ∈ rim} := by
    ext z
    by_cases hz : z ∈ W
    · have htz : t z ∈ C0 := htval ⟨z, hz⟩ ▸ (theta ⟨z, hz⟩).property
      have h0 := (hmarks 0 ⟨z, hz⟩).1
      have h1 := (hmarks 1 ⟨z, hz⟩).1
      have hl := hlink ⟨z, hz⟩
      simp only [htval] at h0 h1 hl
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hz, htz, true_and, h0, h1, ← hl]
    · simp [hz]
  simpa only [hbody, hrim] using hpre

end PoincareMT.M76.Dehn
end
