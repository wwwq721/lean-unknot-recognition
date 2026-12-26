-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL017
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL050
import MyMathProject.TopologyPilot.HKPL054
import MyMathProject.TopologyPilot.HKPL056
import MyMathProject.TopologyPilot.HKPL057
import MyMathProject.TopologyPilot.HKPL059

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalSourceStrips
section
set_option maxHeartbeats 1200000
/-!
# Source lifts of local tube sheets

The actual finite source inverses construct planar sheet parameters.
Uniqueness away from the crossing axis and continuity at the axis give
agreement of incident source lifts on complete joints.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}

/-- Every point of the closed diamond sheet has its literal transverse
and time parameters in the closed strip. -/
theorem signedSheetStripMap_surjective_on_sheet {a b : ℝ} (j : Fin 2)
    {z : P2 × ℝ} (hz : z ∈ signedTubeDiamond ×ˢ Icc a b)
    (hj : z.1 ∈ signedTubeSheet j) :
    ∃ u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, signedSheetStripMap j u = z := by
  have hbound := (signedTubeDiamond_coordinate_iff z.1).mp hz.1
  have hzero := (signedTubeSheet_coordinate_iff z.1 hz.1 j).mp hj
  fin_cases j
  · change z.1.1 = 0 at hzero
    refine ⟨(z.1.2, z.2), ⟨abs_le.mp ?_, hz.2⟩, ?_⟩
    · simpa [hzero] using hbound
    · exact Prod.ext (Prod.ext hzero.symm rfl) rfl
  · change z.1.2 = 0 at hzero
    refine ⟨(z.1.1, z.2), ⟨abs_le.mp ?_, hz.2⟩, ?_⟩
    · simpa [hzero] using hbound
    · exact Prod.ext (Prod.ext rfl hzero.symm) rfl

/-- Agreement away from the middle point extends over the whole closed
transverse interval. -/
theorem eqOn_transverse_interval_of_eq_ne_zero
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {r : ℝ} (hr : 0 < r)
    {g h : ℝ → Y} (hg : ContinuousOn g (Icc (-r) r))
    (hh : ContinuousOn h (Icc (-r) r))
    (heq : ∀ u ∈ Icc (-r) r, u ≠ 0 → g u = h u) :
    EqOn g h (Icc (-r) r) := by
  intro u hu
  by_cases h0 : u = 0
  · subst u
    have hclosed : IsClosed {u ∈ Icc (-r) r | g u = h u} :=
      isClosed_Icc.isClosed_eq hg hh
    have hsub : Ioo (0 : ℝ) r ⊆ {u ∈ Icc (-r) r | g u = h u} := by
      intro u hu
      have hui : u ∈ Icc (-r) r := ⟨by linarith [hu.1], hu.2.le⟩
      exact ⟨hui, heq u hui hu.1.ne'⟩
    apply (closure_minimal hsub hclosed _).2
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩
  · exact heq u hu h0

/-- Off either coordinate plane, the other branch is the entire source
fiber in the original disk. -/
theorem RawCrossingChart.eq_of_coordinate_ne
    {x y : V2} (C : RawCrossingChart e f R x y)
    {a b : V2} (ha : a ∈ D2) (hb : b ∈ D2)
    (hpoint : f a ∈ C.chart.source) (hab : f a = f b)
    (hne : C.chart (f a) 0 ≠ 0 ∨ C.chart (f a) 1 ≠ 0) : a = b := by
  have hA := C.whole_preimage.subset ⟨ha, hpoint⟩
  have hB := C.whole_preimage.subset ⟨hb, show f b ∈ C.chart.source from hab ▸ hpoint⟩
  have hinjL : InjOn f C.left := by
    intro u hu v hv huv
    exact congrArg Subtype.val (C.left_embedding.injective
      (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  have hinjR : InjOn f C.right := by
    intro u hu v hv huv
    exact congrArg Subtype.val (C.right_embedding.injective
      (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  rcases hne with hn | hn
  · have hAL : a ∉ C.left := fun h => hn ((C.left_image _ hpoint).mp ⟨a, h, rfl⟩).1
    have hBL : b ∉ C.left := fun h => hn ((C.left_image _ hpoint).mp ⟨b, h, hab.symm⟩).1
    exact hinjR (hA.resolve_left hAL) (hB.resolve_left hBL) hab
  · have hAR : a ∉ C.right := fun h => hn ((C.right_image _ hpoint).mp ⟨a, h, rfl⟩).1
    have hBR : b ∉ C.right := fun h => hn ((C.right_image _ hpoint).mp ⟨b, h, hab.symm⟩).1
    exact hinjL (hA.resolve_right hAR) (hB.resolve_right hBR) hab

/-- A complete local sheet acquires its finite PL source lift from the
actual finite inverse of the raw branch. -/
theorem ComponentBranchModel.exists_local_source_strip
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source)
    {a b : ℝ} (hab : a < b)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (hsigma : FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc a b))
    (himage : MapsTo sigma (signedTubeDiamond ×ˢ Icc a b) L.space)
    (j k : Fin 2)
    (hsheet : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      C.chart (D.inverse (sigma (signedSheetStripMap j z))) k.castSucc = 0) :
    ∃ phi : P2 → V2,
      FinitePiecewiseAffineOn phi (Icc (-1 : ℝ) 1 ×ˢ Icc a b) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi z ∈ D2 ∧ phi z ∈ (if k = 0 then C.left else C.right) ∧
        f (phi z) = (D.inverse (sigma (signedSheetStripMap j z)) : X) ∧
        D.graph (f (phi z)) = sigma (signedSheetStripMap j z) ∧
        ∀ w ∈ (if k = 0 then C.left else C.right),
          f w = (D.inverse (sigma (signedSheetStripMap j z)) : X) → w = phi z := by
  classical
  obtain ⟨P, u, _hP, hPs, huPL, hu, _huinv, _hcover⟩ :=
    D.exists_local_branch_inverses L hL hLK C hLC
  let q : Bool := decide (k = 1)
  have hq : (if q then (1 : Fin 3) else 0) = k.castSucc := by
    fin_cases k <;> rfl
  have hbranch : (if q then C.right else C.left) =
      (if k = 0 then C.left else C.right) := by
    fin_cases k <;> rfl
  obtain ⟨v, hv, hvvalue⟩ := (huPL q).1
  let phi := v ∘ sigma ∘ signedSheetStripMap j
  have hsheet' (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      sigma (signedSheetStripMap j z) ∈ L.space ∩
        {w | (D.inverse w : X) ∈ R ∧ C.chart (D.inverse w) (if q then 1 else 0) = 0} := by
    refine ⟨himage (signedSheetStripMap_mem j hz), interior_subset (hcore (D.inverse _).property), ?_⟩
    rw [hq]
    exact hsheet z hz
  have hphi (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      phi z = (u q ⟨sigma (signedSheetStripMap j z), hsheet' z hz⟩ : V2) :=
    (hvvalue ⟨sigma (signedSheetStripMap j z), hsheet' z hz⟩).symm
  refine ⟨phi, hv.comp (hsigma.comp (signedSheetStripMap_finitePL hab j)
    (fun _ hz => signedSheetStripMap_mem j hz)) hsheet', ?_⟩
  intro z hz
  have hmem := (hPs q).subset (u q ⟨_, hsheet' z hz⟩).property
  dsimp only at hmem
  rw [← hphi z hz, hbranch] at hmem
  have hvalue := hu q ⟨_, hsheet' z hz⟩
  rw [← hphi z hz] at hvalue
  refine ⟨hmem.1.1, hmem.2, hvalue.1, hvalue.2, ?_⟩
  intro w hw hwf
  have heq : f w = f (phi z) := hwf.trans hvalue.1.symm
  fin_cases k
  · exact congrArg Subtype.val (C.left_embedding.injective
      (a₁ := ⟨w, hw⟩) (a₂ := ⟨phi z, hmem.2⟩) heq)
  · exact congrArg Subtype.val (C.right_embedding.injective
      (a₁ := ⟨w, hw⟩) (a₂ := ⟨phi z, hmem.2⟩) heq)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SourceStripGluing
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Local source lifts paste on the whole cut strip. Agreement on each
joint is proved from their common physical value and unique nonaxis
fibers, then extended over its central point by continuity. -/
theorem exists_source_strip_gluing
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (f : E → X) (physical : P2 → X)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (localMap : Fin (n + 2) → P2 → E)
    (hPL : ∀ k, FinitePiecewiseAffineOn (localMap k)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)))
    (hD : ∀ k, MapsTo (localMap k)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)) U)
    (hvalue : ∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
      f (localMap k z) = physical z)
    (hunique : ∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
      z.1 ≠ 0 → ∀ w ∈ U, f w = physical z → w = localMap k z) :
    ∃ phi : P2 → E,
      FinitePiecewiseAffineOn phi (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ∧
      (∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
        phi z = localMap k z) ∧
      MapsTo phi (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) U ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
        f (phi z) = physical z := by
  classical
  let S (k : Fin (n + 2)) := Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)
  have hagree (k l : Fin (n + 2)) (z : P2) (hk : z ∈ S k) (hl : z ∈ S l) :
      localMap k z = localMap l z := by
    have hc (v : Fin (n + 2)) (hv : z.2 ∈ Icc (t v.castSucc) (t v.succ)) :
        ContinuousOn (fun u : ℝ => localMap v (u, z.2)) (Icc (-1 : ℝ) 1) :=
      (hPL v).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => ⟨hu, hv⟩)
    have heq := eqOn_transverse_interval_of_eq_ne_zero (by norm_num : (0 : ℝ) < 1)
      (hc k hk.2) (hc l hl.2) (fun u hu hne =>
        hunique l (u, z.2) ⟨hu, hl.2⟩ hne (localMap k (u, z.2))
          (hD k ⟨hu, hk.2⟩) (hvalue k _ ⟨hu, hk.2⟩))
    exact heq hk.1
  let phi : P2 → E := fun z => if hz : z ∈ ⋃ k, S k then
    localMap (mem_iUnion.mp hz).choose z else 0
  have hval (k : Fin (n + 2)) (z : P2) (hz : z ∈ S k) : phi z = localMap k z := by
    have hz' : z ∈ ⋃ k, S k := mem_iUnion.mpr ⟨k, hz⟩
    dsimp only [phi]
    rw [dif_pos hz']
    exact hagree _ k z (mem_iUnion.mp hz').choose_spec hz
  have hsource : (⋃ k, S k) = Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have hphiPL : FinitePiecewiseAffineOn phi (⋃ k, S k) :=
    FinitePiecewiseAffineOn.iUnion (fun k => (hPL k).congr
      (fun z hz => (hval k z hz).symm))
  refine ⟨phi, hsource ▸ hphiPL, hval, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsource.symm.subset hz)
    rw [hval k z hk]
    exact hD k hk
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsource.symm.subset hz)
    rw [hval k z hk]
    exact hvalue k z hk

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentSourceStrips
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- The actual finite local branch inverses paste into both complete cut
source strips. The local chart labels may exchange from block to block;
the whole joint agreement is derived from the physical sheet parameters. -/
theorem ComponentBranchModel.exists_cut_source_strips
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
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
        z.1 ∈ signedTubeSheet j)) :
    ∃ phi : Fin 2 → P2 → V2,
      (∀ j, FinitePiecewiseAffineOn (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ D2 ∧
        f (phi j z) = (D.inverse (sigma (signedSheetStripMap j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (signedSheetStripMap j z)) ∧
      (∀ k j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
        phi j z ∈ (if label k j = 0 then (C k).left else (C k).right)) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ≠ phi j.rev z) ∧
      D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        (⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        z.1 ≠ 0 → ∀ w ∈ D2,
          f w = (D.inverse (sigma (signedSheetStripMap j z)) : X) → w = phi j z := by
  classical
  have hex (j : Fin 2) (k : Fin (n + 2)) := D.exists_local_source_strip hcore
    (L k) (hL k) (hLK k) (C k) (hLC k) (ht Fin.castSucc_lt_succ)
      sigma (hsigma k) (himage k) j (label k j)
      (fun z hz => (hcoords k j _ (signedSheetStripMap_mem j hz)).mpr
        (signedSheetStripMap_sheet j hz))
  choose localMap hPL hlocal using hex
  have hunique (j : Fin 2) (k : Fin (n + 2)) (z : P2)
      (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)) (hne : z.1 ≠ 0)
      (w : V2) (hw : w ∈ D2)
      (hwf : f w = (D.inverse (sigma (signedSheetStripMap j z)) : X)) :
      w = localMap j k z := by
    have hval := hlocal j k z hz
    have hpoint : f (localMap j k z) ∈ (C k).chart.source := by
      rw [hval.2.2.1]
      exact hLC k (himage k (signedSheetStripMap_mem j hz))
    have hnot : (signedSheetStripMap j z).1 ∉ signedTubeSheet j.rev := by
      rw [signedTubeSheet_coordinate_iff _ (signedSheetStripMap_mem j hz).1]
      fin_cases j <;> simpa [signedSheetStripMap_apply, Fin.rev] using hne
    have hc : (C k).chart (f (localMap j k z)) (label k j.rev).castSucc ≠ 0 := by
      rw [hval.2.2.1]
      exact fun h => hnot ((hcoords k j.rev _ (signedSheetStripMap_mem j hz)).mp h)
    have hc' : (C k).chart (f (localMap j k z)) 0 ≠ 0 ∨
        (C k).chart (f (localMap j k z)) 1 ≠ 0 := by
      by_cases h : label k j.rev = 0
      · left
        simpa [h] using hc
      · right
        have h' : label k j.rev = 1 := by omega
        simpa [h'] using hc
    exact ((C k).eq_of_coordinate_ne hval.1 hw hpoint
      (hval.2.2.1.trans hwf.symm) hc').symm
  have hglue (j : Fin 2) := exists_source_strip_gluing f
    (fun z => (D.inverse (sigma (signedSheetStripMap j z)) : X)) t ht (localMap j)
      (hPL j) (fun k z hz => (hlocal j k z hz).1)
      (fun k z hz => (hlocal j k z hz).2.2.1) (hunique j)
  choose phi hphiPL hphiLocal hphiD hphiValue using hglue
  refine ⟨phi, hphiPL, ?_, ?_, ?_, ?_, ?_⟩
  · intro j z hz
    obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    refine ⟨hphiD j hz, hphiValue j z hz, ?_⟩
    rw [hphiLocal j k z hz']
    exact (hlocal j k z hz').2.2.2.1
  · intro k j z hz
    rw [hphiLocal j k z hz]
    exact (hlocal j k z hz).2.1
  · intro j z hz heq
    obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    have hmem := (hlocal j k z hz').2.1
    have hmem' := (hlocal j.rev k z hz').2.1
    rw [← hphiLocal j k z hz'] at hmem
    rw [← hphiLocal j.rev k z hz'] at hmem'
    have hlabels : label k j ≠ label k j.rev := by
      intro h
      have hh := (label k).injective h
      fin_cases j <;> simp [Fin.rev] at hh
    by_cases h : label k j = 0
    · have h' : label k j.rev ≠ 0 := fun h' => hlabels (h.trans h'.symm)
      simp only [h, h', if_pos, if_false] at hmem hmem'
      exact (C k).disjoint.notMem_of_mem_left hmem (heq ▸ hmem')
    · have h' : label k j.rev = 0 := by omega
      simp only [h, h', if_pos, if_false] at hmem hmem'
      exact (C k).disjoint.notMem_of_mem_left hmem' (heq ▸ hmem)
  · ext w
    constructor
    · rintro ⟨hw, z, hz, hzf⟩
      obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
      have hz' : z ∈ signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
      have hpoint : (D.inverse (sigma z) : X) ∈ (C k).chart.source :=
        hLC k (himage k hz')
      have hbranches := (C k).whole_preimage.subset
        ⟨hw, show f w ∈ (C k).chart.source from hzf ▸ hpoint⟩
      have hcase (ell : Fin 2)
          (hwbranch : w ∈ (if ell = 0 then (C k).left else (C k).right)) :
          w ∈ ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
        let j := (label k).symm ell
        have hj : label k j = ell := (label k).apply_symm_apply ell
        have hcoord : (C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 := by
          rw [hj]
          fin_cases ell
          · exact ((C k).left_image _ hpoint).mp ⟨w, hwbranch, hzf.symm⟩ |>.1
          · exact ((C k).right_image _ hpoint).mp ⟨w, hwbranch, hzf.symm⟩ |>.1
        obtain ⟨u, hu, huz⟩ := signedSheetStripMap_surjective_on_sheet j hz'
          ((hcoords k j z hz').mp hcoord)
        have hu' : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) :=
          ⟨hu.1, (ht.monotone (Fin.zero_le _)).trans hu.2.1,
            hu.2.2.trans (ht.monotone (Fin.le_last _))⟩
        have hwf : f w = (D.inverse (sigma (signedSheetStripMap j u)) : X) := by
          rw [huz]
          exact hzf.symm
        have hwu := (hlocal j k u hu).2.2.2.2 w (by simpa only [hj] using hwbranch) hwf
        exact mem_iUnion.mpr ⟨j, u, hu', (hphiLocal j k u hu).trans hwu.symm⟩
      exact hbranches.elim (hcase 0) (hcase 1)
    · intro hw
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp hw
      exact ⟨hphiD j hu, signedSheetStripMap j u, signedSheetStripMap_mem j hu,
        (hphiValue j u hu).symm⟩
  · intro j z hz hne w hw hwf
    obtain ⟨k, hk⟩ := ht.monotone.exists_mem_consecutive_Icc hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    exact (hunique j k z hz' hne w hw hwf).trans (hphiLocal j k z hz').symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalBranchTransition
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {x y : V2}

/-- A connected source lift through a crossing chart has one whole local
branch label. It cannot change that label along a shared joint. -/
theorem RawCrossingChart.connected_lift_in_one_branch
    (C : RawCrossingChart e f R x y) {A : Set V2}
    (hA : IsPreconnected A) (hAD : A ⊆ D2) (hAC : MapsTo f A C.chart.source) :
    A ⊆ C.left ∨ A ⊆ C.right := by
  have himage : (Subtype.val : D2 → V2) '' (Subtype.val ⁻¹' A) = A := by
    ext z
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨⟨z, hAD hz⟩, hz, rfl⟩⟩
  have hconn : IsPreconnected ((Subtype.val : D2 → V2) ⁻¹' A) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [himage]
  have hcover : (Subtype.val : D2 → V2) ⁻¹' A ⊆
      Subtype.val ⁻¹' C.left ∪ Subtype.val ⁻¹' C.right := by
    intro z hz
    exact C.whole_preimage.subset ⟨z.property, hAC hz⟩
  rcases hconn.subset_or_subset C.left_open C.right_open
      (C.disjoint.preimage Subtype.val) hcover with hL | hR
  · exact Or.inl (fun z hz => hL (a := ⟨z, hAD hz⟩) hz)
  · exact Or.inr (fun z hz => hR (a := ⟨z, hAD hz⟩) hz)

/-- Two connected lifts of a shared crossing point acquire opposite local
branch labels. The Boolean is constructed from the actual raw branches,
and records a possible interchange between incident charts. -/
theorem RawCrossingChart.exists_connected_lift_swap
    (C : RawCrossingChart e f R x y) {A B : Set V2}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAD : A ⊆ D2) (hBD : B ⊆ D2)
    (hAC : MapsTo f A C.chart.source) (hBC : MapsTo f B C.chart.source)
    (ha : ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ f a = f b) :
    ∃ swap : Bool,
      A ⊆ (if swap then C.right else C.left) ∧
      B ⊆ (if swap then C.left else C.right) := by
  obtain ⟨a, haA, b, hbB, hab, haf⟩ := ha
  have hnotL (hAL : A ⊆ C.left) (hBL : B ⊆ C.left) : False :=
    hab (congrArg Subtype.val (C.left_embedding.injective
      (a₁ := ⟨a, hAL haA⟩) (a₂ := ⟨b, hBL hbB⟩) haf))
  have hnotR (hAR : A ⊆ C.right) (hBR : B ⊆ C.right) : False :=
    hab (congrArg Subtype.val (C.right_embedding.injective
      (a₁ := ⟨a, hAR haA⟩) (a₂ := ⟨b, hBR hbB⟩) haf))
  rcases C.connected_lift_in_one_branch hA hAD hAC with hAL | hAR
  · exact ⟨false, hAL, (C.connected_lift_in_one_branch hB hBD hBC).resolve_left (hnotL hAL)⟩
  · exact ⟨true, hAR, (C.connected_lift_in_one_branch hB hBD hBC).resolve_right (hnotR hAR)⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.CommonSubcomplexUnion
section
set_option maxHeartbeats 1200000
/-!
# Exact unions along shared geometric subcomplexes

A shared subcomplex controls every cross-face intersection, even when
the common boundary has already been subdivided. The indexed union
retains the original faces and marked vertices without retriangulation.
See Wall005, construction step 2, and Hudson, pp. 15--19.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E]

/-- Carriers meeting inside a shared subcomplex have compatible cross
faces. The shared carrier need not lie in a single simplex. -/
theorem cross_inter_subset_of_common_subcomplex (C D J : SimplicialComplex K E)
    (hJC : J ≤ C) (hJD : J ≤ D) (hinter : C.space ∩ D.space ⊆ J.space)
    {s t : Finset E} (hs : s ∈ C.faces) (ht : t ∈ D.faces) :
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  obtain ⟨j, hj, hxj⟩ := mem_space_iff.mp
    (hinter ⟨C.convexHull_subset_space hs hxs, D.convexHull_subset_space ht hxt⟩)
  have hsj := C.inter_subset_convexHull hs (hJC hj) ⟨hxs, hxj⟩
  have htj := D.inter_subset_convexHull ht (hJD hj) ⟨hxt, hxj⟩
  have heq := (J.indep hj).convexHull_inter
    (t₁ := s ∩ j) (t₂ := t ∩ j) Finset.inter_subset_right Finset.inter_subset_right
  simp only [Finset.coe_inter] at heq
  have hx : x ∈ convexHull K (((s : Set E) ∩ j) ∩ ((t : Set E) ∩ j)) := by
    rw [heq]
    exact ⟨hsj, htj⟩
  have hsub : (((s : Set E) ∩ j) ∩ ((t : Set E) ∩ j)) ⊆ (s : Set E) ∩ t :=
    fun _ h => ⟨h.1.1, h.2.1⟩
  exact convexHull_mono hsub hx

omit [IsStrictOrderedRing K]

/-- Unite an actually compatible family without adding or subdividing
any face. The construction also permits an empty index type. -/
def iUnionOfCompatible (C : ι → SimplicialComplex K E)
    (hcross : ∀ i j, ∀ s ∈ (C i).faces, ∀ t ∈ (C j).faces,
      convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
        convexHull K ((s : Set E) ∩ t)) : SimplicialComplex K E where
  faces := ⋃ i, (C i).faces
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact ⟨(C i).nonempty_of_mem_faces hi,
      fun t hts ht => mem_iUnion.mpr ⟨i, (C i).down_closed hi hts ht⟩⟩
  indep := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact (C i).indep hi
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact hcross i j s hi t hj

variable (C : ι → SimplicialComplex K E)
  (hcross : ∀ i j, ∀ s ∈ (C i).faces, ∀ t ∈ (C j).faces,
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t))

/-- The indexed union retains exactly the given faces. -/
theorem faces_iUnionOfCompatible :
    (iUnionOfCompatible C hcross).faces = ⋃ i, (C i).faces := rfl

/-- Every original complex is a literal subcomplex of the union. -/
theorem le_iUnionOfCompatible (i : ι) : C i ≤ iUnionOfCompatible C hcross := by
  intro s hs
  exact mem_iUnion.mpr ⟨i, hs⟩

/-- The carrier of the exact union is the union of the original carriers. -/
theorem space_iUnionOfCompatible :
    (iUnionOfCompatible C hcross).space = ⋃ i, (C i).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i, mem_space_iff.mpr ⟨s, hi, hxs⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hi
    exact mem_space_iff.mpr ⟨s, mem_iUnion.mpr ⟨i, hs⟩, hxs⟩

/-- No new vertex is introduced by the compatible union. -/
theorem vertices_iUnionOfCompatible :
    (iUnionOfCompatible C hcross).vertices = ⋃ i, (C i).vertices := by
  ext x
  change ({x} ∈ ⋃ i, (C i).faces) ↔ x ∈ ⋃ i, (C i).vertices
  simp only [mem_iUnion]
  rfl

/-- Finitely many finite compatible complexes give a finite exact union. -/
theorem finite_faces_iUnionOfCompatible [Finite ι] (hC : ∀ i, (C i).faces.Finite) :
    (iUnionOfCompatible C hcross).faces.Finite := finite_iUnion hC

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SharedBoundaryConeUnion
section
set_option maxHeartbeats 1200000
/-!
# Exact cone compatibility from one shared boundary refinement

Subcomplexes of the same geometric boundary complex have a literal
intersection subcomplex. Cone carriers meeting only along their original
boundaries therefore glue without any additional subdivision.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

omit [IsStrictOrderedRing 𝕜] in
theorem space_inf_eq_inter_of_le (R L M : SimplicialComplex 𝕜 E)
    (hLR : L ≤ R) (hMR : M ≤ R) : (L ⊓ M).space = L.space ∩ M.space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨mem_space_iff.mpr ⟨s, hs.1, hxs⟩, mem_space_iff.mpr ⟨s, hs.2, hxs⟩⟩
  · rintro x ⟨hxL, hxM⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxL
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxM
    have hxi : x ∈ convexHull 𝕜 ((s ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using R.inter_subset_convexHull (hLR hs) (hMR ht) ⟨hxs, hxt⟩
    have hne : (s ∩ t).Nonempty := by
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxi⟩)
    exact mem_space_iff.mpr ⟨s ∩ t,
      ⟨L.down_closed hs Finset.inter_subset_left hne,
        M.down_closed ht Finset.inter_subset_right hne⟩, hxi⟩

theorem cross_inter_subset_of_shared_boundary (R L M C D : SimplicialComplex 𝕜 E)
    (hLR : L ≤ R) (hMR : M ≤ R) (hLC : L ≤ C) (hMD : M ≤ D)
    (hinter : C.space ∩ D.space ⊆ L.space ∩ M.space)
    {s t : Finset E} (hs : s ∈ C.faces) (ht : t ∈ D.faces) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s : Set E) ∩ t) := by
  apply C.cross_inter_subset_of_common_subcomplex D (L ⊓ M)
    (le_trans inf_le_left hLC) (le_trans inf_le_right hMD) ?_ hs ht
  rw [R.space_inf_eq_inter_of_le L M hLR hMR]
  exact hinter

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalBranchTargetComplex
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

/-- A convex subset of the coordinate crossing lies entirely in one plane. -/
theorem convex_subset_coordinate_cross {S : Set V3} (hS : Convex ℝ S)
    (hcross : ∀ z ∈ S, z 0 = 0 ∨ z 1 = 0) :
    (∀ z ∈ S, z 0 = 0) ∨ ∀ z ∈ S, z 1 = 0 := by
  classical
  by_cases h : ∀ z ∈ S, z 0 = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨a, ha, ha0⟩ := h
  have ha1 := (hcross a ha).resolve_left ha0
  right
  intro b hb
  by_contra hb1
  have hb0 := (hcross b hb).resolve_right hb1
  have hm := hcross _ (hS ha hb (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha1, hb0, mul_zero, add_zero,
    zero_add] at hm
  rcases hm with hm | hm
  · exact ha0 (by linarith)
  · exact hb1 (by linarith)

/-- Marking the whole crossing and its axis already marks each local
sheet. No global ordering of the two sheets is required. -/
theorem local_crossing_vertexSubcomplex_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K U A : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hUK : U ≤ K) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ U.vertices) → s ∈ U.faces)
    {c : E → V3} (hc : K.AffineOnFaces c) (R : Set E)
    (hU : ∀ z ∈ K.space, z ∈ U.space ↔ z ∈ R ∧ (c z 0 = 0 ∨ c z 1 = 0))
    (hA : ∀ z ∈ K.space, z ∈ A.space ↔ z ∈ R ∧ c z 0 = 0 ∧ c z 1 = 0)
    (j : Fin 2) :
    (K.vertexSubcomplex {z | z ∈ R ∧ c z j.castSucc = 0}).space =
      K.space ∩ {z | z ∈ R ∧ c z j.castSucc = 0} := by
  classical
  let V := {z | z ∈ R ∧ c z j.castSucc = 0}
  have hvU : ∀ v ∈ K.vertices, v ∈ V → v ∈ U.vertices := by
    intro v hv hvV
    have hvK := K.vertices_subset_space hv
    have hvUs : v ∈ U.space := (hU v hvK).mpr ⟨hvV.1, by
      fin_cases j <;> simp_all [V]⟩
    obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.mp hvUs
    exact U.down_closed ht (Finset.singleton_subset_iff.mpr
      ((K.vertex_mem_convexHull_iff hv (hUK ht)).mp hvt)) (Finset.singleton_nonempty v)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    have hsU := hfull s hs.1 (fun v hv => hvU v (K.face_subset_vertices hs.1 hv) (hs.2 v hv))
    have hzK := K.convexHull_subset_space hs.1 hzs
    refine ⟨hzK, ((hU z hzK).mp (U.convexHull_subset_space hsU hzs)).1, ?_⟩
    obtain ⟨b, hb⟩ := hc s hs.1
    have hz0 := AffineMap.eqOn_affineSpan
      (f := (LinearMap.proj j.castSucc : V3 →ₗ[ℝ] ℝ).toAffineMap.comp b.toAffineMap)
      (g := AffineMap.const ℝ E 0)
      (fun v hv => (congrArg (fun q : V3 => q j.castSucc) (hb (subset_convexHull ℝ _ hv))).symm.trans
        (hs.2 v hv).2) (convexHull_subset_affineSpan _ hzs)
    exact (congrArg (fun q : V3 => q j.castSucc) (hb hzs)).trans hz0
  · rintro z ⟨hzK, hzR, hzj⟩
    obtain ⟨s, hs, hzs, hmin, _⟩ := K.exists_minimal_faceStar_neighborhood_of_finite hK ⟨z, hzK⟩
    have hface (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hzB : z ∈ B.space) : s ∈ B.faces := by
      obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hzB
      exact B.down_closed ht (hmin t (hBK ht) hzt) (K.nonempty_of_mem_faces hs)
    have hzU : z ∈ U.space := (hU z hzK).mpr ⟨hzR, by fin_cases j <;> simp_all⟩
    have hsU := hface U hUK hzU
    obtain ⟨b, hb⟩ := hc s hs
    have hplanes := convex_subset_coordinate_cross
      ((convex_convexHull ℝ (s : Set E)).affine_image b) (by
        rintro q ⟨w, hw, rfl⟩
        change b w 0 = 0 ∨ b w 1 = 0
        rw [← hb hw]
        exact ((hU w (K.convexHull_subset_space hs hw)).mp (U.convexHull_subset_space hsU hw)).2)
    have hone : (∀ w ∈ convexHull ℝ (s : Set E), c w 0 = 0) ∨
        ∀ w ∈ convexHull ℝ (s : Set E), c w 1 = 0 := by
      rcases hplanes with h | h
      · exact Or.inl (fun w hw => (congrArg (fun q : V3 => q 0) (hb hw)).trans (h _ ⟨w, hw, rfl⟩))
      · exact Or.inr (fun w hw => (congrArg (fun q : V3 => q 1) (hb hw)).trans (h _ ⟨w, hw, rfl⟩))
    have hzother (hother : c z j.rev.castSucc = 0) : s ∈ A.faces := by
      apply hface A hAK
      apply (hA z hzK).mpr
      fin_cases j <;> simp_all
    refine SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, ?_⟩, hzs⟩
    intro v hv
    have hvh := subset_convexHull ℝ (s : Set E) hv
    have hvK := K.convexHull_subset_space hs hvh
    refine ⟨((hU v hvK).mp (U.convexHull_subset_space hsU hvh)).1, ?_⟩
    rcases hone with h0 | h1
    · fin_cases j
      · exact h0 v hvh
      · exact ((hA v hvK).mp (A.convexHull_subset_space (hzother (h0 z hzs)) hvh)).2.2
    · fin_cases j
      · exact ((hA v hvK).mp (A.convexHull_subset_space (hzother (h1 z hzs)) hvh)).2.1
      · exact h1 v hvh

/-- The original constructed model has actual full local sheet marks on
every selected star, including a self-paired component. -/
theorem ComponentBranchModel.exists_marked_raw_star
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : (Fin 2 → ℝ) → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    ∃ (x y : Fin 2 → ℝ) (C : RawCrossingChart e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.closedStar p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      ∀ j : Fin 2,
        ((D.complex.closedStar p).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.closedStar p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0} := by
  classical
  obtain ⟨q, hmap, hface⟩ := D.selected_stars p hp
  obtain ⟨x, y, C, _, hB, hBC⟩ := D.raw_charts q
  let K := D.complex.closedStar p
  have hKD : K ≤ D.complex := fun _ hs => hs.1
  have hKs := SimplicialComplex.space_subset_of_le hKD
  have hKC : MapsTo (fun z ↦ (D.inverse z : X)) K.space C.chart.source :=
    fun _ hz => hBC (hmap hz)
  have hCface : K.AffineOnFaces (fun z ↦ C.chart (D.inverse z)) := by
    simpa only [hB] using hface
  have hUspace := D.complex.space_inf_eq_inter_of_le D.diskImage K D.diskImage_le hKD
  have hAspace := D.complex.space_inf_eq_inter_of_le D.axis K D.axis_le hKD
  have hfull : ∀ s ∈ K.faces,
      (∀ v ∈ s, v ∈ (D.diskImage ⊓ K).vertices) → s ∈ (D.diskImage ⊓ K).faces := by
    intro s hs hv
    exact ⟨D.diskImage_full s (hKD hs) (fun v hvs => (hv v hvs).1), hs⟩
  have haxis (z : D.sample → ℝ × V3) (hz : z ∈ K.space) :
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    rw [D.axis_space]
    constructor
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      exact (D.graph_separates _ (D.inverse z).property _
        ((D.graph_inverse z (hKs hz)).trans haz.symm)).symm
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      change D.graph (f a) = z
      rw [haz, D.graph_inverse z (hKs hz)]
  have hCA (z : D.sample → ℝ × V3) (hz : z ∈ K.space) :
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0 := by
    rw [haxis z hz]
    simpa only [hB] using D.chart_axis q (D.inverse z) (hmap hz)
  refine ⟨x, y, C, hKC, hCface, hCA, fun j => ?_⟩
  apply local_crossing_vertexSubcomplex_space K (D.diskImage ⊓ K) (D.axis ⊓ K)
    (SimplicialComplex.finite_closedStar_faces D.complex_finite p)
    inf_le_right inf_le_right hfull hCface {z | (D.inverse z : X) ∈ R}
  · intro z hz
    rw [hUspace, mem_inter_iff, and_iff_left hz, D.mem_diskImage z (hKs hz)]
    exact C.disk_image_iff _ (hKC hz)
  · intro z hz
    rw [hAspace, mem_inter_iff, and_iff_left hz]
    exact hCA z hz

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalVertexSectors
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
set_option maxHeartbeats 800000 in
/-- Every actual selected vertex has four finite PL sector balls in a
constructed raw chart, with the complete local sheet marks retained.
The local labels are permitted to exchange at the next vertex. -/
theorem ComponentBranchModel.exists_raw_vertex_sectors
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (x y : V2) (C : RawCrossingChart e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.closedStar p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.closedStar p).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.closedStar p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ signs : Fin 2 → Bool,
        let V := D.complex.barycentricDualBlock {p}
        let cuts := {z | ∀ j : Fin 2,
          if signs j then 0 ≤ C.chart (D.inverse z) j.castSucc
          else C.chart (D.inverse z) j.castSucc ≤ 0}
        IsFinitePLBallPair V3 (V.space ∩ cuts)
          {z | z ∈ V.space ∧ z ∈ cuts ∧
            (z ∈ (V.link p).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)} := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨x, y, C, hC, hface, haxis, hsheet⟩ := D.exists_marked_raw_star p hp
  have hpK : p ∈ D.complex.vertices := D.axis_le hp
  have hpstar : p ∈ (D.complex.closedStar p).space := by
    apply (D.complex.closedStar p).vertices_subset_space
    exact ⟨hpK, by simpa using (show {p} ∈ D.complex.faces from hpK)⟩
  have hpaxis := D.axis.vertices_subset_space hp
  have hpzero := (haxis p hpstar).mp hpaxis
  have hpcore : (D.inverse p : X) ∈ interior D.core := by
    apply D.core_neighborhood
    obtain ⟨a, ha, hap⟩ := D.axis_space.subset hpaxis
    refine ⟨a, ha, ?_⟩
    exact (D.graph_separates _ (D.inverse p).property _
      ((D.graph_inverse p (D.complex.vertices_subset_space hpK)).trans hap.symm)).symm
  refine ⟨x, y, C, hC, hface, haxis, hsheet, fun signs => ?_⟩
  have hball := isFinitePLBallPair_original_vertex_coordinate_sector D.complex D.homeomorph
    D.inverse D.inverse_value p hpK hpcore C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert hface using 1; congr 2; exact Subsingleton.elim _ _)
    (by intro j; fin_cases j; exact hpzero.2.1; exact hpzero.2.2) signs
  dsimp only at hball ⊢
  convert hball using 1
  congr 8
  funext z
  congr 6
  exact Subsingleton.elim _ _

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalEdgeJoints
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- An edge of the actual selected axis constructs its whole joint disk
in a raw chart at either endpoint. -/
theorem ComponentBranchModel.exists_raw_edge_joint
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (x y : V2) (C : RawCrossingChart e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.closedStar p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.closedStar p).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.closedStar p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      IsFinitePLBallPair (ℝ × ℝ) (D.complex.barycentricDualBlock s).space
        ((D.complex.barycentricDualBlock s).link (s.centroid ℝ id)).space ∧
      (D.complex.barycentricDualBlock s).space ∩ D.axis.space = {s.centroid ℝ id} := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  have hp := D.axis.face_subset_vertices hs hps
  obtain ⟨x, y, C, hC, hface, haxis, hsheet⟩ := D.exists_marked_raw_star p hp
  have hpcore : (D.inverse p : X) ∈ interior D.core := by
    apply D.core_neighborhood
    obtain ⟨a, ha, hap⟩ := D.axis_space.subset (D.axis.vertices_subset_space hp)
    refine ⟨a, ha, ?_⟩
    exact (D.graph_separates _ (D.inverse p).property _
      ((D.graph_inverse p (D.complex.vertices_subset_space (D.axis_le hp))).trans hap.symm)).symm
  have hsubstar : D.axis.closedStar p ≤ D.complex.closedStar p :=
    fun _ ht => ⟨D.axis_le ht.1, D.axis_le ht.2⟩
  have hstarzero (z : D.sample → ℝ × V3) (hz : z ∈ (D.axis.closedStar p).space) :
      C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0 :=
    ((haxis z (SimplicialComplex.space_subset_of_le hsubstar hz)).mp
      (SimplicialComplex.space_subset_of_le (show D.axis.closedStar p ≤ D.axis
        from fun _ ht => ht.1) hz)).2
  have hstarinj := (D.complex.exists_original_open_neighborhood_inside_closedStar
    D.complex_finite D.homeomorph D.inverse D.inverse_value (D.axis_le hp) hpcore C.chart hC).1
  have hheight : (D.axis.closedStar p).AffineOnFaces (fun z => C.chart (D.inverse z) 2) := by
    change (D.axis.closedStar p).AffineOnFaces
      (((ContinuousLinearMap.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).toContinuousAffineMap) ∘
        fun z => C.chart (D.inverse z))
    exact (show (D.axis.closedStar p).AffineOnFaces (fun z => C.chart (D.inverse z)) from
      fun t ht => hface t (hsubstar ht)).postcomp _
  have hheightinj : InjOn (fun z => C.chart (D.inverse z) 2) (D.axis.closedStar p).space := by
    intro z hz w hw he
    apply hstarinj (SimplicialComplex.space_subset_of_le hsubstar hz)
      (SimplicialComplex.space_subset_of_le hsubstar hw)
    ext j
    fin_cases j
    · exact (hstarzero z hz).1.trans (hstarzero w hw).1.symm
    · exact (hstarzero z hz).2.trans (hstarzero w hw).2.symm
    · exact he
  have hmax (t : Finset (D.sample → ℝ × V3)) (ht : t ∈ D.axis.faces) (hst : s ⊆ t) : t = s := by
    have htstar : t ∈ (D.axis.closedStar p).faces :=
      ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
    have hbound := hheight.face_card_le_of_injOn hheightinj htstar
    exact (Finset.eq_of_subset_of_card_le hst (by simpa [hcard] using hbound)).symm
  let : Fintype D.axis.faces := (D.complex_finite.subset D.axis_le).fintype
  refine ⟨x, y, C, hC, hface, haxis, hsheet,
    isFinitePLBallPair_original_interior_edge_dual D.complex D.homeomorph D.inverse
      D.inverse_value (D.axis_le hs) hcard hps hpcore C.chart hC hface, ?_⟩
  exact (D.complex.barycentricDualBlock_space_inter_subcomplex D.axis D.axis_le s).trans
    (D.axis.barycentricDualBlock_space_eq_singleton_of_maximal hs hmax)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalJointRadii
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Geometry

namespace Geometry.SimplicialComplex

/-- A whole dual interval with its actual coface endpoints is exactly
the union of the two literal centroid edges. -/
theorem dual_interval_eq_centroid_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (hI : IsFinitePLBallPair ℝ (K.barycentricDualBlock s).space
      {t.centroid ℝ id, u.centroid ℝ id})
    (hm : s.centroid ℝ id ∈ (K.barycentricDualBlock s).space \
      {t.centroid ℝ id, u.centroid ℝ id}) :
    (K.barycentricDualBlock s).space =
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
        segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
    segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
        segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  classical
  let m := s.centroid ℝ id
  let a := t.centroid ℝ id
  let b := u.centroid ℝ id
  have hma : m ≠ a := fun h => hm.2 (Or.inl h)
  have hmb : m ≠ b := fun h => hm.2 (Or.inr h)
  have hab : a ≠ b := by
    intro h
    exact htu (congrArg Subtype.val (K.faceCentroid_injective
      (a₁ := ⟨t, ht⟩) (a₂ := ⟨u, hu⟩) h))
  have hedge (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) :
      ({m, v.centroid ℝ id} : Finset E) ∈ (K.barycentricDualBlock s).faces := by
    refine ⟨(K.barycentric_centroid_pair_face_iff ⟨s, hs⟩ ⟨v, hv⟩).mpr (Or.inl hsv), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · exact ⟨s, hs, Subset.rfl, hz.symm⟩
    · exact ⟨v, hv, hsv, (Finset.mem_singleton.mp hz).symm⟩
  have hsub (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) :
      segment ℝ m (v.centroid ℝ id) ⊆ (K.barycentricDualBlock s).space := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      (K.barycentricDualBlock s).convexHull_subset_space (hedge v hv hsv)
  have hinter : segment ℝ m a ∩ segment ℝ m b = {m} := by
    apply Subset.antisymm
    · intro z hz
      have h := K.barycentricSubdivision.inter_subset_convexHull (hedge t ht hst).1
        (hedge u hu hsu).1
        ⟨by simpa only [Finset.coe_pair, convexHull_pair] using hz.1,
          by simpa only [Finset.coe_pair, convexHull_pair] using hz.2⟩
      have hpair : ({m, a} : Set E) ∩ {m, b} = {m} := by
        ext w
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        aesop
      simp only [Finset.coe_pair] at h
      change z ∈ convexHull ℝ (({m, a} : Set E) ∩ {m, b}) at h
      simpa only [hpair, convexHull_singleton] using h
    · rintro z rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hsegments := isFinitePLBallPair_two_segments hma.symm hmb (by
    simpa only [segment_symm (𝕜 := ℝ) a m] using hinter)
  have hsegments' : IsFinitePLBallPair ℝ (segment ℝ m a ∪ segment ℝ m b) {a, b} := by
    simpa only [segment_symm (𝕜 := ℝ) a m] using hsegments
  exact ⟨(hsegments'.eq_of_subset_with_same_endpoints hI
    (union_subset (hsub t ht hst) (hsub u hu hsu)) hab).symm, hinter⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalSheetIntervals
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- The actual local sheet mark has a complete transverse dual interval.
Both endpoints are centroids of constructed triangle cofaces. -/
theorem ComponentBranchModel.exists_local_sheet_interval
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source)
    (hface : (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar p).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (j : Fin 2)
    (hsheet : ((D.complex.closedStar p).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar p).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    let N := (D.complex.closedStar p).vertexSubcomplex
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
    letI : Fintype N.faces := ((D.complex.closedStar p).vertexSubcomplex_finite _
      (SimplicialComplex.finite_closedStar_faces D.complex_finite p)).fintype
    ∃ t ∈ N.faces, ∃ u ∈ N.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      (∀ v ∈ N.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      IsFinitePLBallPair ℝ (N.barycentricDualBlock s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (N.barycentricDualBlock s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((N.barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      (N.barycentricDualBlock s).space = (D.complex.barycentricDualBlock s).space ∩
        {z | C.chart (D.inverse z) j.castSucc = 0} ∧
      (N.barycentricDualBlock s).space ∩
          ((D.complex.barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc < 0 ∧
      0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc ∧
      (N.barycentricDualBlock s).space =
        segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
          segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
          segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  let K := D.complex.closedStar p
  let N := K.vertexSubcomplex
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
  have hNfinite : N.faces.Finite := K.vertexSubcomplex_finite _
    (SimplicialComplex.finite_closedStar_faces D.complex_finite p)
  let : Fintype N.faces := hNfinite.fintype
  have hNK : N ≤ K := K.vertexSubcomplex_le _
  have hKD : K ≤ D.complex := fun _ ht => ht.1
  have hNstar : N.closedStar p ≤ K := fun _ ht => hNK ht.1
  have hNk := SimplicialComplex.space_subset_of_le hNK
  have hKk := SimplicialComplex.space_subset_of_le hKD
  have hp := D.axis.face_subset_vertices hs hps
  have hpK : p ∈ D.complex.vertices := D.axis_le hp
  have hsK : s ∈ K.faces := ⟨D.axis_le hs, by
    simpa only [Finset.insert_eq_of_mem hps] using D.axis_le hs⟩
  have hsN : s ∈ N.faces := by
    refine ⟨hsK, fun v hv => ?_⟩
    have hzero := (haxis v (K.subset_space hsK hv)).mp (D.axis.subset_space hs hv)
    refine ⟨hzero.1, ?_⟩
    fin_cases j
    · exact hzero.2.1
    · exact hzero.2.2
  have hpN : p ∈ N.vertices := N.face_subset_vertices hsN hps
  have hpstar := hNk (N.vertices_subset_space hpN)
  have hpzero := (haxis p hpstar).mp (D.axis.vertices_subset_space hp)
  have hpcore : (D.inverse p : X) ∈ interior D.core := by
    apply D.core_neighborhood
    obtain ⟨a, ha, hap⟩ := D.axis_space.subset (D.axis.vertices_subset_space hp)
    exact ⟨a, ha, (D.graph_separates _ (D.inverse p).property _
      ((D.graph_inverse p (D.complex.vertices_subset_space hpK)).trans hap.symm)).symm⟩
  obtain ⟨hchartinj, ⟨O, hOo, hpO, hOC, hOK⟩, _⟩ :=
    D.complex.exists_original_open_neighborhood_inside_closedStar D.complex_finite
      D.homeomorph D.inverse D.inverse_value hpK hpcore C.chart hC
  let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj j.rev.castSucc).prod
    (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
  let a : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun k : Fin 3 =>
    if k = j.castSucc then 0 else
      if k = j.rev.castSucc then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let shift : V3 →ᴬ[ℝ] V3 := ContinuousAffineMap.id ℝ V3 -
    ContinuousAffineMap.const ℝ V3 (C.chart (D.inverse p))
  let ell : (D.sample → ℝ × V3) → P2 :=
    fun z => r (C.chart (D.inverse z) - C.chart (D.inverse p))
  have hra (w : P2) : r (a w) = w := by fin_cases j <;> simp [r, a]
  have ha0 : a 0 = 0 := by ext k; fin_cases j <;> fin_cases k <;> simp [a]
  have haz (w : P2) : a w j.castSucc = 0 := by fin_cases j <;> simp [a]
  have hpz : C.chart (D.inverse p) j.castSucc = 0 := by
    fin_cases j
    · exact hpzero.2.1
    · exact hpzero.2.2
  have hNz (z : D.sample → ℝ × V3) (hz : z ∈ (N.closedStar p).space) :
      C.chart (D.inverse z) j.castSucc = 0 :=
    (hsheet.subset (SimplicialComplex.space_subset_of_le
      (show N.closedStar p ≤ N from fun _ ht => ht.1) hz)).2.2
  have hell : (N.closedStar p).AffineOnFaces ell :=
    ((show (N.closedStar p).AffineOnFaces (fun z => C.chart (D.inverse z)) from
      fun t ht => hface t (hNstar ht)).postcomp shift).postcomp r
  have helli : InjOn ell (N.closedStar p).space := by
    intro z hz w hw he
    apply hchartinj (SimplicialComplex.space_subset_of_le hNstar hz)
      (SimplicialComplex.space_subset_of_le hNstar hw)
    have he0 := congrArg Prod.fst he
    have he1 := congrArg Prod.snd he
    change C.chart (D.inverse z) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc =
      C.chart (D.inverse w) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc at he0
    change C.chart (D.inverse z) 2 - C.chart (D.inverse p) 2 =
      C.chart (D.inverse w) 2 - C.chart (D.inverse p) 2 at he1
    have he0' := sub_left_inj.mp he0
    have he1' := sub_left_inj.mp he1
    ext k
    fin_cases j <;> fin_cases k
    · exact (hNz z hz).trans (hNz w hw).symm
    · exact he0'
    · exact he1'
    · exact he0'
    · exact (hNz z hz).trans (hNz w hw).symm
    · exact he1'
  obtain ⟨eta, heta, hsmall⟩ := N.exists_ball_inter_space_subset_closedStar hNfinite hpN
  let U := O ∩ interior R ∩ D.graph ⁻¹' ball p eta
  have hUo : IsOpen U := (hOo.inter isOpen_interior).inter
    (isOpen_ball.preimage D.graph_continuous)
  have hpU : (D.inverse p : X) ∈ U :=
    ⟨⟨hpO, hcore (D.inverse p).property⟩,
      by change D.graph (D.inverse p) ∈ ball p eta
         rw [D.graph_inverse p (D.complex.vertices_subset_space hpK)]
         exact mem_ball_self heta⟩
  let b : X → V3 := fun z => C.chart z - C.chart (D.inverse p)
  have hbU : IsOpen (b '' U) := by
    have heq : b '' U = (Homeomorph.subRight (C.chart (D.inverse p))) '' (C.chart '' U) := by
      rw [image_image]; rfl
    rw [heq]
    exact (Homeomorph.subRight _).isOpenMap _
      (C.chart.isOpen_image_of_subset_source hUo (fun _ hz => hOC hz.1.1))
  let W := a ⁻¹' (b '' U)
  have hWo : IsOpen W := hbU.preimage a.continuous
  have hW0 : (0 : P2) ∈ W := ⟨D.inverse p, hpU, by simp [b, ha0]⟩
  have hWimage : W ⊆ ell '' (N.closedStar p).space := by
    rintro w ⟨z, hz, hbz⟩
    obtain ⟨v, hvK, hvz⟩ := hOK hz.1.1
    change (D.inverse v : X) = z at hvz
    have hgv : D.graph z = v := by rw [← hvz, D.graph_inverse v (hKk hvK)]
    have hvR : (D.inverse v : X) ∈ R := hvz.symm ▸ interior_subset hz.1.2
    have hvzero : C.chart (D.inverse v) j.castSucc = 0 := by
      have he := congrArg (fun q : V3 => q j.castSucc) hbz
      simpa only [b, Pi.sub_apply, hpz, sub_zero, haz, hvz] using he
    have hvN : v ∈ N.space := hsheet.symm.subset ⟨hvK, hvR, hvzero⟩
    refine ⟨v, hsmall ⟨hvN, hgv ▸ hz.2⟩, ?_⟩
    change r (C.chart (D.inverse v) - C.chart (D.inverse p)) = w
    rw [hvz]
    change r (b z) = w
    rw [hbz, hra]
  have hellp : ell p = 0 := by simp [ell, r]
  have hint : ell p ∈ interior (ell '' (N.closedStar p).space) := by
    rw [hellp]
    exact interior_maximal hWimage hWo hW0
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI⟩ :=
    N.exists_dual_interval_of_embedded_star hsN (by simpa using hcard) hps ell hell helli hint
  have hradii := N.dual_interval_eq_centroid_segments hsN ht hu hst hsu htu hI hmI
  let J := D.complex.barycentricDualBlock s
  have hND : N ≤ D.complex := le_trans hNK hKD
  have hJstar : J.space ⊆ K.space := by
    intro z hz
    have hzV := SimplicialComplex.space_subset_of_le
      (D.complex.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
    obtain ⟨w, hw, hvw⟩ := D.complex.exists_original_star_face_of_vertex_dual_face hpK hv
    exact K.convexHull_subset_space hw (hvw hzv)
  have hzero : (N.barycentricDualBlock s).space = J.space ∩
      {z | C.chart (D.inverse z) j.castSucc = 0} := by
    rw [← D.complex.barycentricDualBlock_space_inter_subcomplex N hND s]
    ext z
    constructor
    · rintro ⟨hz, hzN⟩
      exact ⟨hz, (hsheet.subset hzN).2.2⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, hsheet.symm.subset ⟨hJstar hz,
        interior_subset (hcore (D.inverse z).property), hz0⟩⟩
  have hboundary : (N.barycentricDualBlock s).space ∩
      (J.link (s.centroid ℝ id)).space = {t.centroid ℝ id, u.centroid ℝ id} := by
    rw [← J.link_space_eq_inter_of_closedStar_eq (N.barycentricDualBlock s)
      (D.complex.barycentricDualBlock_mono_of_subcomplex N hND s) (s.centroid ℝ id)
      (N.barycentricDualBlock_closedStar_faceCentroid hsN)]
    exact hbI
  have hsstar : s ∈ (N.closedStar p).faces :=
    ⟨hsN, by simpa only [Finset.insert_eq_of_mem hps] using hsN⟩
  have htstar : t ∈ (N.closedStar p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have hustar : u ∈ (N.closedStar p).faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
  have hsign := hell.opposite_centroid_signs helli hsstar htstar hustar
    (by simpa using hcard) htc huc hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
    (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
    (by
      intro z hzs
      change C.chart (D.inverse z) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc = 0
      have hzaxis := (haxis z (K.subset_space hsK hzs)).mp (D.axis.subset_space hs hzs)
      fin_cases j <;> simp_all)
  have hprev : C.chart (D.inverse p) j.rev.castSucc = 0 := by
    fin_cases j
    · exact hpzero.2.2
    · exact hpzero.2.1
  change
    (C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc < 0 ∧
      0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc) ∨
    (0 < C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc ∧
      C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc < 0) at hsign
  simp only [hprev, sub_zero] at hsign
  rcases hsign with hsign | hsign
  · refine ⟨t, ht, u, hu, hst, hsu, ?_, ?_, htu, ?_, hI, hmI, hbI, hzero, hboundary,
      hsign.1, hsign.2, hradii⟩
    · simpa using htc
    · simpa using huc
    · intro v hv hsv hvc
      exact hco v hv hsv (by simpa using hvc)
  · refine ⟨u, hu, t, ht, hsu, hst, ?_, ?_, htu.symm, ?_, ?_, ?_, ?_, hzero, ?_,
      hsign.2, hsign.1, ?_, ?_⟩
    · simpa using huc
    · simpa using htc
    · intro v hv hsv hvc
      exact (hco v hv hsv (by simpa using hvc)).symm
    · simpa only [pair_comm] using hI
    · simpa only [pair_comm] using hmI
    · simpa only [pair_comm] using hbI
    · simpa only [pair_comm] using hboundary
    · simpa only [union_comm] using hradii.1
    · simpa only [inter_comm] using hradii.2

open Classical in
/-- The original model constructs the joint disk and both complete local
sheet intervals together. This applies without distinguishing the two
source components and hence includes self-paired circles. -/
theorem ComponentBranchModel.exists_raw_edge_joint_intervals
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (x y : V2) (C : RawCrossingChart e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.closedStar p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.closedStar p).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.closedStar p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      IsFinitePLBallPair P2 (D.complex.barycentricDualBlock s).space
        ((D.complex.barycentricDualBlock s).link (s.centroid ℝ id)).space ∧
      (D.complex.barycentricDualBlock s).space ∩ D.axis.space = {s.centroid ℝ id} ∧
      ∀ j : Fin 2,
        let N := (D.complex.closedStar p).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
        letI : Fintype N.faces := ((D.complex.closedStar p).vertexSubcomplex_finite _
          (SimplicialComplex.finite_closedStar_faces D.complex_finite p)).fintype
        ∃ t ∈ N.faces, ∃ u ∈ N.faces,
          s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
          (∀ v ∈ N.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
          IsFinitePLBallPair ℝ (N.barycentricDualBlock s).space
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          s.centroid ℝ id ∈ (N.barycentricDualBlock s).space \
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          ((N.barycentricDualBlock s).link (s.centroid ℝ id)).space =
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          (N.barycentricDualBlock s).space = (D.complex.barycentricDualBlock s).space ∩
            {z | C.chart (D.inverse z) j.castSucc = 0} ∧
          (N.barycentricDualBlock s).space ∩
              ((D.complex.barycentricDualBlock s).link (s.centroid ℝ id)).space =
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc < 0 ∧
          0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc ∧
          (N.barycentricDualBlock s).space =
            segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
              segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
          segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
              segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  obtain ⟨x, y, C, hC, hface, haxis, hsheet, hJ, hJA⟩ := D.exists_raw_edge_joint s hs hcard p hps
  exact ⟨x, y, C, hC, hface, haxis, hsheet, hJ, hJA,
    fun j => D.exists_local_sheet_interval hcore s hs hcard p hps C hC hface haxis j (hsheet j)⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SignedJointCross
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

/-- Geometric data of an actual transverse joint. The two local sheet
labels need not extend around the physical circle. -/
structure SignedJointCross (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  disk : Set E
  rim : Set E
  coordinate : Fin 2 → E → ℝ
  center : E
  endpoint : Fin 2 → Bool → E
  disk_ball : IsFinitePLBallPair (ℝ × ℝ) disk rim
  coordinate_continuous : ∀ j, ContinuousOn (coordinate j) disk
  axis_ball : ∀ j, IsFinitePLBallPair ℝ (disk ∩ {z | coordinate j z = 0})
    {endpoint j false, endpoint j true}
  center_interior : ∀ j, center ∈ (disk ∩ {z | coordinate j z = 0}) \
    {endpoint j false, endpoint j true}
  rim_zero : ∀ j, rim ∩ {z | coordinate j z = 0} = {endpoint j false, endpoint j true}
  axes_intersection : (disk ∩ {z | coordinate 0 z = 0}) ∩
    (disk ∩ {z | coordinate 1 z = 0}) = {center}
  endpoint_sign : ∀ (j : Fin 2) (b : Bool), if b then 0 < coordinate j.rev (endpoint j b)
    else coordinate j.rev (endpoint j b) < 0
  axis_radii : ∀ j, disk ∩ {z | coordinate j z = 0} =
    segment ℝ center (endpoint j false) ∪ segment ℝ center (endpoint j true)

namespace SignedJointCross

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : SignedJointCross E)

def axis (j : Fin 2) : Set E := J.disk ∩ {z | J.coordinate j z = 0}
def radius (j : Fin 2) (b : Bool) : Set E := segment ℝ J.center (J.endpoint j b)
def side (b : Bool) (v : ℝ) : Prop := if b then 0 ≤ v else v ≤ 0
def quarter (b c : Bool) : Set E :=
  {z | z ∈ J.disk ∧ side b (J.coordinate 0 z) ∧ side c (J.coordinate 1 z)}

theorem endpoint_ne_center (j : Fin 2) (b : Bool) : J.endpoint j b ≠ J.center := by
  intro h
  apply (J.center_interior j).2
  cases b
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem endpoints_ne (j : Fin 2) : J.endpoint j false ≠ J.endpoint j true := by
  intro h
  have hn := J.endpoint_sign j false
  have hp := J.endpoint_sign j true
  change J.coordinate j.rev (J.endpoint j false) < 0 at hn
  change 0 < J.coordinate j.rev (J.endpoint j true) at hp
  rw [h] at hn
  exact (not_lt_of_gt hp) hn

theorem radius_subset_axis (j : Fin 2) (b : Bool) : J.radius j b ⊆ J.axis j := by
  rw [axis, J.axis_radii j]
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem radius_ball [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    IsFinitePLBallPair ℝ (J.radius j b) {J.center, J.endpoint j b} := by
  have hb := (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
    (ContinuousAffineMap.lineMap J.center (J.endpoint j b))
    (AffineMap.lineMap_injective ℝ (J.endpoint_ne_center j b).symm).injOn
  change IsFinitePLBallPair ℝ ((AffineMap.lineMap J.center (J.endpoint j b)) '' Icc (0 : ℝ) 1)
    ((AffineMap.lineMap J.center (J.endpoint j b)) '' ({0, 1} : Set ℝ)) at hb
  rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at hb
  exact hb

theorem center_zero (j : Fin 2) : J.coordinate j J.center = 0 :=
  (J.center_interior j).1.2

theorem endpoint_mem_rim (j : Fin 2) (b : Bool) : J.endpoint j b ∈ J.rim := by
  apply ((J.rim_zero j).symm.subset ?_).1
  cases b <;> simp

theorem radius_cross_zero (j : Fin 2) (b : Bool) :
    J.radius j b ∩ {z | J.coordinate j.rev z = 0} ⊆ {J.center} := by
  intro z hz
  have hzj := J.radius_subset_axis j b hz.1
  have hzrev : z ∈ J.axis j.rev := ⟨hzj.1, hz.2⟩
  fin_cases j
  · exact J.axes_intersection.subset ⟨hzj, hzrev⟩
  · exact J.axes_intersection.subset ⟨hzrev, hzj⟩

theorem radius_side [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    ∀ z ∈ J.radius j b, side b (J.coordinate j.rev z) := by
  have hz : J.radius j b ∩ {z | J.coordinate j.rev z = 0} ⊆
      {J.center, J.endpoint j b} := fun z hz => Or.inl (J.radius_cross_zero j b hz)
  have hcont := (J.coordinate_continuous j.rev).mono
    ((J.radius_subset_axis j b).trans inter_subset_left)
  cases b
  · exact (J.radius_ball j false).mapsTo_nonpos_of_zeros_in_boundary _ hcont hz
      ⟨J.endpoint j false, right_mem_segment ℝ _ _, J.endpoint_sign j false⟩
  · exact (J.radius_ball j true).mapsTo_nonneg_of_zeros_in_boundary _ hcont hz
      ⟨J.endpoint j true, right_mem_segment ℝ _ _, J.endpoint_sign j true⟩

theorem radius_cut [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    J.radius j b = J.axis j ∩ {z | side b (J.coordinate j.rev z)} := by
  apply Subset.antisymm
  · exact fun z hz => ⟨J.radius_subset_axis j b hz, J.radius_side j b z hz⟩
  · rintro z ⟨hz, hsign⟩
    rcases (J.axis_radii j).subset hz with hn | hp
    · cases b
      · exact hn
      · have he := J.radius_cross_zero j false
          ⟨hn, le_antisymm (J.radius_side j false z hn) hsign⟩
        exact he.symm ▸ left_mem_segment ℝ _ _
    · cases b
      · have he := J.radius_cross_zero j true
          ⟨hp, le_antisymm hsign (J.radius_side j true z hp)⟩
        exact he.symm ▸ left_mem_segment ℝ _ _
      · exact hp

theorem radius_rim [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    J.radius j b ∩ J.rim = {J.endpoint j b} := by
  apply Subset.antisymm
  · rintro z ⟨hz, hzq⟩
    have hends := (J.rim_zero j).subset ⟨hzq, (J.radius_subset_axis j b hz).2⟩
    rcases hends with hn | hp
    · cases b
      · exact hn
      · have hsign := J.radius_side j true z hz
        rw [hn] at hsign
        exact (not_le_of_gt (J.endpoint_sign j false) hsign).elim
    · cases b
      · have hsign := J.radius_side j false z hz
        rw [hp] at hsign
        exact (not_le_of_gt (J.endpoint_sign j true) hsign).elim
      · exact hp
  · rintro z rfl
    exact ⟨right_mem_segment ℝ _ _, J.endpoint_mem_rim j b⟩

theorem cross_radii (b c : Bool) : J.radius 0 c ∩ J.radius 1 b = {J.center} := by
  apply Subset.antisymm
  · exact fun z hz => J.axes_intersection.subset
      ⟨J.radius_subset_axis 0 c hz.1, J.radius_subset_axis 1 b hz.2⟩
  · rintro z rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

end SignedJointCross
end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.OriginalJointCross
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- Construct the transverse crossing record from the original marked
model. Its disk, rim, coordinate functions and center are the literal
joint geometry, and its four endpoints remain actual coface centroids. -/
theorem ComponentBranchModel.exists_signed_joint_cross
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (x y : V2) (C : RawCrossingChart e f R x y) (J : SignedJointCross (D.sample → ℝ × V3)),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.closedStar p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      J.disk = (D.complex.barycentricDualBlock s).space ∧
      J.rim = ((D.complex.barycentricDualBlock s).link (s.centroid ℝ id)).space ∧
      J.coordinate = (fun j z => C.chart (D.inverse z) j.castSucc) ∧
      J.center = s.centroid ℝ id ∧
      ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
        t ∈ ((D.complex.closedStar p).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).faces ∧
        s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨x, y, C, hC, hface, haxis, hsheet, hJ, hJA, hinterval⟩ :=
    D.exists_raw_edge_joint_intervals hcore s hs hcard p hps
  let K := D.complex.barycentricDualBlock s
  let N (j : Fin 2) := (D.complex.closedStar p).vertexSubcomplex
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
  let _ (j : Fin 2) : Fintype (N j).faces :=
    ((D.complex.closedStar p).vertexSubcomplex_finite _
      (SimplicialComplex.finite_closedStar_faces D.complex_finite p)).fintype
  choose t ht u hu hst hsu htc huc htu hco hI hmI hbI hzero hboundary hneg hpos hradii hmeet
    using hinterval
  let endpoint (j : Fin 2) (b : Bool) := if b then (u j).centroid ℝ id else (t j).centroid ℝ id
  have hKstar : K.space ⊆ (D.complex.closedStar p).space := by
    intro z hz
    have hzV := SimplicialComplex.space_subset_of_le
      (D.complex.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
    obtain ⟨w, hw, hvw⟩ := D.complex.exists_original_star_face_of_vertex_dual_face
      (D.axis_le (D.axis.face_subset_vertices hs hps)) hv
    exact (D.complex.closedStar p).convexHull_subset_space hw (hvw hzv)
  have hKK : K.space ⊆ D.complex.space := hKstar.trans
    (SimplicialComplex.space_subset_of_le (show D.complex.closedStar p ≤ D.complex
      from fun _ ht => ht.1))
  let lam (j : Fin 2) (z : D.sample → ℝ × V3) := C.chart (D.inverse z) j.castSucc
  have hcont (j : Fin 2) : ContinuousOn (lam j) K.space :=
    (continuous_apply j.castSucc).comp_continuousOn
      (C.chart.continuousOn.comp (D.inverse_PL.continuousOn.mono hKK)
        (fun _ hz => hC (hKstar hz)))
  have hball (j : Fin 2) : IsFinitePLBallPair ℝ (K.space ∩ {z | lam j z = 0})
      {endpoint j false, endpoint j true} := by
    rw [← hzero j]
    exact hI j
  have hmid (j : Fin 2) : s.centroid ℝ id ∈ (K.space ∩ {z | lam j z = 0}) \
      {endpoint j false, endpoint j true} := by
    rw [← hzero j]
    exact hmI j
  have hrim (j : Fin 2) : (K.link (s.centroid ℝ id)).space ∩ {z | lam j z = 0} =
      {endpoint j false, endpoint j true} := by
    change (K.link (s.centroid ℝ id)).space ∩ {z | lam j z = 0} =
      {(t j).centroid ℝ id, (u j).centroid ℝ id}
    rw [← hboundary j, hzero j]
    ext z
    exact ⟨fun hz => ⟨⟨hJ.1 hz.1, hz.2⟩, hz.1⟩, fun hz => ⟨hz.2, hz.1.2⟩⟩
  have hcross : (K.space ∩ {z | lam 0 z = 0}) ∩
      (K.space ∩ {z | lam 1 z = 0}) = {s.centroid ℝ id} := by
    rw [← hJA]
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.1, (haxis z (hKstar h0.1)).mpr
        ⟨interior_subset (hcore (D.inverse z).property), h0.2, h1.2⟩⟩
    · rintro ⟨hz, hzA⟩
      have h := (haxis z (hKstar hz)).mp hzA
      exact ⟨⟨hz, h.2.1⟩, hz, h.2.2⟩
  let J : SignedJointCross (D.sample → ℝ × V3) := {
    disk := K.space
    rim := (K.link (s.centroid ℝ id)).space
    coordinate := lam
    center := s.centroid ℝ id
    endpoint := endpoint
    disk_ball := hJ
    coordinate_continuous := hcont
    axis_ball := hball
    center_interior := hmid
    rim_zero := hrim
    axes_intersection := hcross
    endpoint_sign := by intro j b; cases b; exact hneg j; exact hpos j
    axis_radii := by intro j; rw [← hzero j]; exact hradii j }
  refine ⟨x, y, C, J, hC, hface, haxis, rfl, rfl, rfl, rfl, ?_⟩
  intro j b
  cases b
  · exact ⟨t j, ht j, hst j, htc j, rfl⟩
  · exact ⟨u j, hu j, hsu j, huc j, rfl⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SignedJointQuarters
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn.SignedJointCross

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (J : SignedJointCross E)

/-- The first complete zero interval cuts the actual disk into its two
literal signed half-disks. -/
theorem half_ball (j : Fin 2) (b : Bool) :
    IsFinitePLBallPair (ℝ × ℝ) (J.disk ∩ {z | side b (J.coordinate j z)})
      ((J.rim ∩ {z | side b (J.coordinate j z)}) ∪ J.axis j) := by
  have h := J.disk_ball.signed_halves_of_zero_arc (J.coordinate j)
    (J.coordinate_continuous j) (J.axis_ball j) (J.endpoints_ne j) rfl (J.rim_zero j)
    ⟨J.endpoint j.rev false, J.endpoint_mem_rim j.rev false, by
      simpa only [Fin.rev_rev, Bool.false_eq_true, if_false] using J.endpoint_sign j.rev false⟩
    ⟨J.endpoint j.rev true, J.endpoint_mem_rim j.rev true, by
      simpa only [Fin.rev_rev, if_true] using J.endpoint_sign j.rev true⟩
  cases b
  · exact h.1
  · simpa only [side, axis, if_true, union_comm] using h.2

/-- Cutting the first half-disks along the other radius constructs all
four literal quarters, with the whole outer rim and both radial sides. -/
theorem quarter_ball (b c : Bool) :
    IsFinitePLBallPair (ℝ × ℝ) (J.quarter b c)
      ((J.quarter b c ∩ J.rim) ∪ (J.radius 0 c ∪ J.radius 1 b)) := by
  let D := J.disk ∩ {z | side b (J.coordinate 0 z)}
  let rim := (J.rim ∩ {z | side b (J.coordinate 0 z)}) ∪ J.axis 0
  have hDzero : D ∩ {z | J.coordinate 1 z = 0} = J.radius 1 b := by
    rw [J.radius_cut]
    ext z
    exact ⟨fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩,
      fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩
  have hrimzero : rim ∩ {z | J.coordinate 1 z = 0} = {J.center, J.endpoint 1 b} := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hz1⟩
      · have hzR : z ∈ J.radius 1 b := (J.radius_cut 1 b).symm.subset
          ⟨⟨J.disk_ball.1 hz.1, hz1⟩, hz.2⟩
        exact Or.inr ((J.radius_rim 1 b).subset ⟨hzR, hz.1⟩)
      · exact Or.inl (J.axes_intersection.subset ⟨hz, hz.1, hz1⟩)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inr (J.center_interior 0).1, J.center_zero 1⟩
      · have haR : J.endpoint 1 b ∈ J.radius 1 b := right_mem_segment ℝ _ _
        exact ⟨Or.inl ⟨J.endpoint_mem_rim 1 b, J.radius_side 1 b _ haR⟩,
          (J.radius_subset_axis 1 b haR).2⟩
  have h := (J.half_ball 0 b).signed_halves_of_zero_arc (J.coordinate 1)
    ((J.coordinate_continuous 1).mono inter_subset_left) (J.radius_ball 1 b)
    (J.endpoint_ne_center 1 b).symm hDzero hrimzero
    ⟨J.endpoint 0 false, Or.inr (J.radius_subset_axis 0 false (right_mem_segment ℝ _ _)),
      J.endpoint_sign 0 false⟩
    ⟨J.endpoint 0 true, Or.inr (J.radius_subset_axis 0 true (right_mem_segment ℝ _ _)),
      J.endpoint_sign 0 true⟩
  have hball : IsFinitePLBallPair (ℝ × ℝ) (D ∩ {z | side c (J.coordinate 1 z)})
      ((rim ∩ {z | side c (J.coordinate 1 z)}) ∪ J.radius 1 b) := by
    cases c
    · exact h.1
    · simpa only [D, rim, side, if_true, union_comm] using h.2
  have hcarrier : D ∩ {z | side c (J.coordinate 1 z)} = J.quarter b c := by
    ext z
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have houter : (J.rim ∩ {z | side b (J.coordinate 0 z)}) ∩
      {z | side c (J.coordinate 1 z)} = J.quarter b c ∩ J.rim := by
    ext z
    exact ⟨fun h => ⟨⟨J.disk_ball.1 h.1.1, h.1.2, h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, h.1.2.1⟩, h.1.2.2⟩⟩
  have hboundary : (rim ∩ {z | side c (J.coordinate 1 z)}) ∪ J.radius 1 b =
      (J.quarter b c ∩ J.rim) ∪ (J.radius 0 c ∪ J.radius 1 b) := by
    have hr : J.radius 0 c = J.axis 0 ∩ {z | side c (J.coordinate 1 z)} := J.radius_cut 0 c
    change (((J.rim ∩ {z | side b (J.coordinate 0 z)}) ∪ J.axis 0) ∩
      {z | side c (J.coordinate 1 z)}) ∪ J.radius 1 b = _
    rw [union_inter_distrib_right, houter, ← hr, union_assoc]
  simpa only [hcarrier, hboundary] using hball

theorem quarter_axis_zero (b c : Bool) : J.quarter b c ∩ J.axis 0 = J.radius 0 c := by
  rw [J.radius_cut]
  ext z
  constructor
  · exact fun hz => ⟨hz.2, hz.1.2.2⟩
  · intro hz
    refine ⟨⟨hz.1.1, ?_, hz.2⟩, hz.1⟩
    have hz0 : J.coordinate 0 z = 0 := hz.1.2
    cases b <;> simp [side, hz0]

theorem quarter_axis_one (b c : Bool) : J.quarter b c ∩ J.axis 1 = J.radius 1 b := by
  rw [J.radius_cut]
  ext z
  constructor
  · exact fun hz => ⟨hz.2, hz.1.2.1⟩
  · intro hz
    refine ⟨⟨hz.1.1, hz.2, ?_⟩, hz.1⟩
    have hz1 : J.coordinate 1 z = 0 := hz.1.2
    cases c <;> simp [side, hz1]

/-- The complete outer part of each quarter rim is an actual finite PL
interval with the two prescribed centroid endpoints. -/
theorem quarter_boundary_arcs (b c : Bool) :
    IsFinitePLBallPair ℝ (J.radius 0 c ∪ J.radius 1 b) {J.endpoint 0 c, J.endpoint 1 b} ∧
    IsFinitePLBallPair ℝ (J.quarter b c ∩ J.rim) {J.endpoint 0 c, J.endpoint 1 b} ∧
    (J.radius 0 c ∪ J.radius 1 b) ∩ (J.quarter b c ∩ J.rim) =
      {J.endpoint 0 c, J.endpoint 1 b} := by
  let U := J.radius 0 c ∪ J.radius 1 b
  let O := J.quarter b c ∩ J.rim
  have hR0 : J.radius 0 c ⊆ J.quarter b c :=
    fun _ hz => ((J.quarter_axis_zero b c).symm.subset hz).1
  have hR1 : J.radius 1 b ⊆ J.quarter b c :=
    fun _ hz => ((J.quarter_axis_one b c).symm.subset hz).1
  have hU : IsFinitePLBallPair ℝ U {J.endpoint 0 c, J.endpoint 1 b} := by
    have hinter : segment ℝ (J.endpoint 0 c) J.center ∩
        segment ℝ J.center (J.endpoint 1 b) = {J.center} := by
      simpa only [radius, segment_symm (𝕜 := ℝ) (J.endpoint 0 c) J.center]
        using J.cross_radii b c
    have h := isFinitePLBallPair_two_segments (J.endpoint_ne_center 0 c)
      (J.endpoint_ne_center 1 b).symm hinter
    simpa only [U, radius, segment_symm (𝕜 := ℝ) (J.endpoint 0 c) J.center] using h
  have hends : J.endpoint 0 c ≠ J.endpoint 1 b := by
    intro h
    exact J.endpoint_ne_center 0 c ((J.cross_radii b c).subset
      ⟨right_mem_segment ℝ _ _, h.symm ▸ right_mem_segment ℝ _ _⟩)
  have hUO : U ∩ O = {J.endpoint 0 c, J.endpoint 1 b} := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, _, hzq⟩
      · exact Or.inl ((J.radius_rim 0 c).subset ⟨hz, hzq⟩)
      · exact Or.inr ((J.radius_rim 1 b).subset ⟨hz, hzq⟩)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inl (right_mem_segment ℝ _ _), hR0 (right_mem_segment ℝ _ _),
          J.endpoint_mem_rim 0 c⟩
      · exact ⟨Or.inr (right_mem_segment ℝ _ _), hR1 (right_mem_segment ℝ _ _),
          J.endpoint_mem_rim 1 b⟩
  obtain ⟨O', hO', hwhole, hinter⟩ := (J.quarter_ball b c).exists_boundary_arc_complement
    hU subset_union_right hends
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
  have hOball : IsFinitePLBallPair ℝ O {J.endpoint 0 c, J.endpoint 1 b} := by
    rw [← hOeq]
    exact hO'
  exact ⟨hU, hOball, hUO⟩

/-- Adjacent quarters share the literal radius, and opposite quarters
meet only at the original axis centroid. -/
theorem quarter_intersections (b c : Bool) :
    J.quarter b c ∩ J.quarter b (!c) = J.radius 1 b ∧
    J.quarter b c ∩ J.quarter (!b) c = J.radius 0 c ∧
    J.quarter b c ∩ J.quarter (!b) (!c) = {J.center} := by
  have hboth (b : Bool) {x : ℝ} (h : side b x) (h' : side (!b) x) : x = 0 := by
    cases b
    · exact le_antisymm h h'
    · exact le_antisymm h' h
  have hm (b c : Bool) : J.center ∈ J.quarter b c := by
    refine ⟨(J.center_interior 0).1.1, ?_, ?_⟩
    · cases b <;> simp [side, J.center_zero]
    · cases c <;> simp [side, J.center_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply Subset.antisymm
    · intro z hz
      exact (J.quarter_axis_one b c).subset
        ⟨hz.1, hz.1.1, hboth c hz.1.2.2 hz.2.2.2⟩
    · intro z hz
      exact ⟨((J.quarter_axis_one b c).symm.subset hz).1,
        ((J.quarter_axis_one b (!c)).symm.subset hz).1⟩
  · apply Subset.antisymm
    · intro z hz
      exact (J.quarter_axis_zero b c).subset
        ⟨hz.1, hz.1.1, hboth b hz.1.2.1 hz.2.2.1⟩
    · intro z hz
      exact ⟨((J.quarter_axis_zero b c).symm.subset hz).1,
        ((J.quarter_axis_zero (!b) c).symm.subset hz).1⟩
  · apply Subset.antisymm
    · intro z hz
      exact J.axes_intersection.subset
        ⟨⟨hz.1.1, hboth b hz.1.2.1 hz.2.2.1⟩, hz.1.1, hboth c hz.1.2.2 hz.2.2.2⟩
    · rintro z rfl
      exact ⟨hm b c, hm (!b) (!c)⟩

omit [FiniteDimensional ℝ E] in
theorem quarter_union : (⋃ b : Bool, ⋃ c : Bool, J.quarter b c) = J.disk := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, c, hz⟩ := mem_iUnion₂.mp hz
    exact hz.1
  · intro hz
    have hside (x : ℝ) : ∃ b : Bool, side b x := by
      rcases le_total x 0 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := hside (J.coordinate 0 z)
    obtain ⟨c, hc⟩ := hside (J.coordinate 1 z)
    exact mem_iUnion₂.mpr ⟨b, c, hz, hb, hc⟩

end PoincareMT.M76.Dehn.SignedJointCross
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SharedJointBranches
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

open Classical in
/-- The whole joint lies in the original star of each incident vertex. -/
theorem ComponentBranchModel.joint_subset_star
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    {s : Finset (D.sample → ℝ × V3)} (hs : s ∈ D.axis.faces)
    {p : D.sample → ℝ × V3} (hps : p ∈ s) :
    (D.complex.barycentricDualBlock s).space ⊆ (D.complex.closedStar p).space := by
  intro z hz
  have hzV := SimplicialComplex.space_subset_of_le
    (D.complex.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hps)) hz
  obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
  obtain ⟨w, hw, hvw⟩ := D.complex.exists_original_star_face_of_vertex_dual_face
    (D.axis_le (D.axis.face_subset_vertices hs hps)) hv
  exact (D.complex.closedStar p).convexHull_subset_space hw (hvw hzv)

/-- Whole connected source lifts determine the sheet permutation between
two actual charts of the same joint. The complete source-preimage law
also proves the reverse implication for every point of the joint. -/
theorem ComponentBranchModel.exists_joint_sheet_swap
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y x' y' : V2} (C : RawCrossingChart e f R x y) (C' : RawCrossingChart e f R x' y')
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source)
    (hLC' : MapsTo (fun z ↦ (D.inverse z : X)) L.space C'.chart.source)
    (J : SignedJointCross (D.sample → ℝ × V3)) (hJ : J.disk = L.space)
    (hcoord : J.coordinate = fun j z => C.chart (D.inverse z) j.castSucc) :
    ∃ swap : Bool, ∀ (j : Bool) z, z ∈ L.space →
      (C.chart (D.inverse z) (if j then 1 else 0) = 0 ↔
        C'.chart (D.inverse z) (if Bool.xor swap j then 1 else 0) = 0) := by
  classical
  obtain ⟨P, u, hP, hPs, huPL, hu, huinv, hcover⟩ :=
    D.exists_local_branch_inverses L hL hLK C hLC
  let sheet (j : Bool) := L.space ∩
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
  have hsheet (j : Bool) : sheet j = J.axis (if j then 1 else 0) := by
    ext z
    simp only [sheet, SignedJointCross.axis, hJ, hcoord]
    have hzR : (D.inverse z : X) ∈ R := interior_subset (hcore (D.inverse z).property)
    cases j <;> simp [hzR]
  have hconn (j : Bool) : IsPreconnected (P j).space := by
    have hc : IsPreconnected (sheet j) := by
      rw [hsheet j]
      exact (J.axis_ball _).isConnected.isPreconnected
    let : PreconnectedSpace (sheet j) := isPreconnected_iff_preconnectedSpace.mp hc
    have hrange : range (fun z : sheet j => (u j z : V2)) = (P j).space := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        exact (u j z).property
      · intro ha
        obtain ⟨z, hz⟩ := (u j).surjective ⟨a, ha⟩
        exact ⟨z, congrArg Subtype.val hz⟩
    rw [← hrange]
    exact isPreconnected_range (continuous_subtype_val.comp (u j).continuous)
  have hPD (j : Bool) : (P j).space ⊆ D2 :=
    fun _ ha => ((hPs j).subset ha).1.1
  have hPf (j : Bool) (a : (P j).space) : f a = (D.inverse ((u j).symm a) : X) := by
    have he := (hu j ((u j).symm a)).1
    simpa only [Homeomorph.apply_symm_apply] using he
  have hPC' (j : Bool) : MapsTo f (P j).space C'.chart.source := by
    intro a ha
    rw [hPf j ⟨a, ha⟩]
    exact hLC' ((u j).symm ⟨a, ha⟩).property.1
  have hm (j : Bool) : J.center ∈ sheet j := by
    rw [hsheet j]
    exact (J.center_interior _).1
  let a : (P false).space := u false ⟨J.center, hm false⟩
  let b : (P true).space := u true ⟨J.center, hm true⟩
  have hab : (a : V2) ≠ b := by
    intro he
    exact C.disjoint.notMem_of_mem_left ((hPs false).subset a.property).2
      (he ▸ ((hPs true).subset b.property).2)
  obtain ⟨swap, hswap0, hswap1⟩ := C'.exists_connected_lift_swap
    (hconn false) (hconn true) (hPD false) (hPD true) (hPC' false) (hPC' true)
    ⟨a, a.property, b, b.property, hab,
      (hu false ⟨J.center, hm false⟩).1.trans (hu true ⟨J.center, hm true⟩).1.symm⟩
  let branch (j : Bool) := if j then C'.right else C'.left
  have hswap (j : Bool) : (P j).space ⊆ branch (Bool.xor swap j) := by
    cases j <;> cases swap <;> assumption
  have hbranchD (j : Bool) : branch j ⊆ D2 := by
    cases j
    · exact C'.left_subset
    · exact C'.right_subset
  have himage (j : Bool) (z : X) (hz : z ∈ C'.chart.source) :
      z ∈ f '' branch j ↔ z ∈ R ∧ C'.chart z (if j then 1 else 0) = 0 := by
    cases j
    · exact (C'.left_image z hz).trans and_comm
    · exact (C'.right_image z hz).trans and_comm
  refine ⟨swap, fun j z hz => ⟨?_, ?_⟩⟩
  · intro hz0
    let z' : sheet j := ⟨z, hz, interior_subset (hcore (D.inverse z).property), hz0⟩
    exact ((himage (Bool.xor swap j) (D.inverse z) (hLC' hz)).mp
      ⟨u j z', hswap j (u j z').property, (hu j z').1⟩).2
  · intro hz0
    obtain ⟨a, ha, haf⟩ := (himage (Bool.xor swap j) (D.inverse z) (hLC' hz)).mpr
      ⟨interior_subset (hcore (D.inverse z).property), hz0⟩
    have hgraph : D.graph (f a) = z := (congrArg D.graph haf).trans (D.graph_inverse z (hLK hz))
    have hacover : a ∈ (P false).space ∪ (P true).space := hcover.symm.subset
      ⟨hbranchD _ ha, show D.graph (f a) ∈ L.space from hgraph.symm ▸ hz⟩
    have haP : a ∈ (P j).space := by
      cases j
      · rcases hacover with h | h
        · exact h
        · cases swap
          · exact (disjoint_left.mp C'.disjoint ha (hswap true h)).elim
          · exact (disjoint_left.mp C'.disjoint (hswap true h) ha).elim
      · rcases hacover with h | h
        · cases swap
          · exact (disjoint_left.mp C'.disjoint (hswap false h) ha).elim
          · exact (disjoint_left.mp C'.disjoint ha (hswap false h)).elim
        · exact h
    have hzsheet := ((u j).symm ⟨a, haP⟩).property.2.2
    have hval : ((u j).symm ⟨a, haP⟩ : D.sample → ℝ × V3) = z :=
      (huinv j ⟨a, haP⟩).trans hgraph
    simpa only [hval] using hzsheet

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.IncidentJointSigns
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace Geometry.SimplicialComplex

/-- A face centroid in a subcomplex forces its entire original face
into that subcomplex. Both carriers use the same geometric complex. -/
theorem face_mem_subcomplex_of_centroid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
    (hLK : L ≤ K) {s : Finset E} (hs : s ∈ K.faces)
    (hc : s.centroid ℝ id ∈ L.space) : s ∈ L.faces := by
  have hcv : s.centroid ℝ id ∈ K.barycentricSubdivision.vertices :=
    (K.mem_barycentricSubdivision_vertices_iff _).mpr ⟨s, hs, rfl⟩
  have hcs : s.centroid ℝ id ∈ L.barycentricSubdivision.space :=
    L.barycentricSubdivision_isSubdivision.space_eq.symm ▸ hc
  obtain ⟨t, ht, hct⟩ := mem_space_iff.mp hcs
  have hctv := (K.barycentricSubdivision.vertex_mem_convexHull_iff hcv
    (L.barycentricSubdivision_mono hLK ht)).mp hct
  exact (K.faceCentroid_mem_barycentricSubdivision_iff hLK ⟨s, hs⟩).mp
    (L.barycentricSubdivision.face_subset_vertices ht hctv)

end Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

def jointSheetIndex (swap : Bool) (j : Fin 2) : Fin 2 := if swap then j.rev else j

theorem jointSheetIndex_rev (swap : Bool) (j : Fin 2) :
    jointSheetIndex swap j.rev = (jointSheetIndex swap j).rev := by
  cases swap <;> rfl

open Classical in
/-- An incident affine chart gives opposite strict signs at the same
actual coface centroids, even when it exchanges the two sheet labels. -/
theorem ComponentBranchModel.exists_incident_joint_signs
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (J : SignedJointCross (D.sample → ℝ × V3))
    (hJ : J.disk = (D.complex.barycentricDualBlock s).space)
    (hcoface : ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id)
    (swap : Bool)
    (hzero : ∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
      C.chart (D.inverse z) (jointSheetIndex swap j).castSucc = 0)) :
    ∃ eta : Fin 2 → Bool, ∀ j : Fin 2,
      if eta j then
        C.chart (D.inverse (J.endpoint j.rev false)) (jointSheetIndex swap j).castSucc < 0 ∧
          0 < C.chart (D.inverse (J.endpoint j.rev true)) (jointSheetIndex swap j).castSucc
      else
        0 < C.chart (D.inverse (J.endpoint j.rev false)) (jointSheetIndex swap j).castSucc ∧
          C.chart (D.inverse (J.endpoint j.rev true)) (jointSheetIndex swap j).castSucc < 0 := by
  classical
  have hex (j : Fin 2) : ∃ b : Bool,
      if b then
        C.chart (D.inverse (J.endpoint j.rev false)) (jointSheetIndex swap j).castSucc < 0 ∧
          0 < C.chart (D.inverse (J.endpoint j.rev true)) (jointSheetIndex swap j).castSucc
      else
        0 < C.chart (D.inverse (J.endpoint j.rev false)) (jointSheetIndex swap j).castSucc ∧
          C.chart (D.inverse (J.endpoint j.rev true)) (jointSheetIndex swap j).castSucc < 0 := by
    let k := jointSheetIndex swap j.rev
    let N := (D.complex.closedStar v).vertexSubcomplex
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) k.castSucc = 0}
    have hNK : N ≤ D.complex.closedStar v := (D.complex.closedStar v).vertexSubcomplex_le _
    have hND : N ≤ D.complex := fun _ ht => (hNK ht).1
    let : Fintype N.faces := ((D.complex.closedStar v).vertexSubcomplex_finite _
      (SimplicialComplex.finite_closedStar_faces D.complex_finite v)).fintype
    have hcentroid (b : Bool) : J.endpoint j.rev b ∈ N.space := by
      have haI := J.radius_subset_axis j.rev b (right_mem_segment ℝ _ _)
      apply (hsheet k).symm.subset
      exact ⟨D.joint_subset_star hs hvs (hJ.subset haI.1),
        interior_subset (hcore (D.inverse _).property), (hzero j.rev _ haI.1).mp haI.2⟩
    obtain ⟨t, ht, hst, htc, hat⟩ := hcoface j.rev false
    obtain ⟨u, hu, hsu, huc, hau⟩ := hcoface j.rev true
    have htN : t ∈ N.faces := D.complex.face_mem_subcomplex_of_centroid N hND ht
      (hat ▸ hcentroid false)
    have huN : u ∈ N.faces := D.complex.face_mem_subcomplex_of_centroid N hND hu
      (hau ▸ hcentroid true)
    have hsN : s ∈ N.faces := N.down_closed htN hst (D.axis.nonempty_of_mem_faces hs)
    have htu : t ≠ u := by
      intro he
      exact J.endpoints_ne j.rev (hat.trans ((congrArg (fun t => t.centroid ℝ id) he).trans hau.symm))
    let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj k.rev.castSucc).prod
      (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
    let ell : (D.sample → ℝ × V3) → P2 := fun z => r (C.chart (D.inverse z))
    have hell : N.AffineOnFaces ell :=
      (show N.AffineOnFaces (fun z => C.chart (D.inverse z)) from
        fun t ht => hface t (hNK ht)).postcomp r
    have hNz (z : D.sample → ℝ × V3) (hz : z ∈ N.space) :
        C.chart (D.inverse z) k.castSucc = 0 := ((hsheet k).subset hz).2.2
    have hchartinj : InjOn (fun z => C.chart (D.inverse z)) (D.complex.closedStar v).space := by
      intro z hz w hw he
      have hzw := C.chart.injOn (hC hz) (hC hw) he
      have hzK := SimplicialComplex.space_subset_of_le
        (show D.complex.closedStar v ≤ D.complex from fun _ ht => ht.1) hz
      have hwK := SimplicialComplex.space_subset_of_le
        (show D.complex.closedStar v ≤ D.complex from fun _ ht => ht.1) hw
      exact (D.graph_inverse z hzK).symm.trans ((congrArg D.graph hzw).trans (D.graph_inverse w hwK))
    have helli : InjOn ell N.space := by
      intro z hz w hw he
      apply hchartinj (SimplicialComplex.space_subset_of_le hNK hz)
        (SimplicialComplex.space_subset_of_le hNK hw)
      have he0 := congrArg Prod.fst he
      have he1 := congrArg Prod.snd he
      change C.chart (D.inverse z) k.rev.castSucc = C.chart (D.inverse w) k.rev.castSucc at he0
      change C.chart (D.inverse z) 2 = C.chart (D.inverse w) 2 at he1
      have hk : k = 0 ∨ k = 1 := by omega
      have hez := (hNz z hz).trans (hNz w hw).symm
      rcases hk with hk | hk
      · ext l
        fin_cases l
        · simpa [hk] using hez
        · simpa [hk] using he0
        · exact he1
      · ext l
        fin_cases l
        · simpa [hk] using he0
        · simpa [hk] using hez
        · exact he1
    have hsign := hell.opposite_centroid_signs helli hsN htN huN
      (by simpa using hcard) (by simpa using htc) (by simpa using huc) hst hsu htu
      (LinearMap.fst ℝ ℝ ℝ).toAffineMap
      (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
      (by
        intro z hzs
        have hzstar := SimplicialComplex.space_subset_of_le hNK (N.subset_space hsN hzs)
        have hzA := (haxis z hzstar).mp (D.axis.subset_space hs hzs)
        change C.chart (D.inverse z) k.rev.castSucc = 0
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with hk | hk
        · simpa [hk] using hzA.2.2
        · simpa [hk] using hzA.2.1)
    change (C.chart (D.inverse (t.centroid ℝ id)) k.rev.castSucc < 0 ∧
        0 < C.chart (D.inverse (u.centroid ℝ id)) k.rev.castSucc) ∨
      (0 < C.chart (D.inverse (t.centroid ℝ id)) k.rev.castSucc ∧
        C.chart (D.inverse (u.centroid ℝ id)) k.rev.castSucc < 0) at hsign
    have hk : k.rev = jointSheetIndex swap j := by simp [k, jointSheetIndex_rev]
    rw [hk, ← hat, ← hau] at hsign
    exact hsign.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  exact Classical.axiomOfChoice hex

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SignedAxisPermutations
section
set_option maxHeartbeats 1200000
/-!
# Signed permutations of the transverse diamond

A frame records an optional exchange of the two sheet coordinates and
one sign for each incoming coordinate. The resulting linear map preserves
the actual diamond, its whole quarters, its sheet diameters and its radii.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

/-- The eight signed axis permutations, with signs indexed before the swap. -/
@[ext] structure SignedAxisPermutation where
  swap : Bool
  sign : Fin 2 → Bool

namespace SignedAxisPermutation

def index (a : SignedAxisPermutation) (j : Fin 2) : Fin 2 := jointSheetIndex a.swap j

def refl : SignedAxisPermutation := ⟨false, fun _ ↦ true⟩

/-- Apply the first frame, then the second frame. -/
def trans (a b : SignedAxisPermutation) : SignedAxisPermutation :=
  ⟨Bool.xor a.swap b.swap, fun j ↦ signedTubeReindex (b.sign (a.index j)) (a.sign j)⟩

def symm (a : SignedAxisPermutation) : SignedAxisPermutation :=
  ⟨a.swap, fun j ↦ a.sign (a.index j)⟩

def coordinate (j : Fin 2) (x : P2) : ℝ := if j = 0 then x.1 else x.2

noncomputable def linear (a : SignedAxisPermutation) : P2 ≃L[ℝ] P2 :=
  (signedTubeReflection a.sign).trans
    (if a.swap then ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
      else ContinuousLinearEquiv.refl ℝ P2)

theorem linear_apply (a : SignedAxisPermutation) (x : P2) :
    a.linear x = if a.swap then
      ((if a.sign 1 then 1 else -1) * x.2, (if a.sign 0 then 1 else -1) * x.1)
    else ((if a.sign 0 then 1 else -1) * x.1, (if a.sign 1 then 1 else -1) * x.2) := by
  cases h : a.swap <;> simp [linear, h, signedTubeReflection_apply]

theorem index_rev (a : SignedAxisPermutation) (j : Fin 2) :
    a.index j.rev = (a.index j).rev := jointSheetIndex_rev a.swap j

@[simp] theorem linear_zero (a : SignedAxisPermutation) : a.linear (0, 0) = (0, 0) :=
  map_zero a.linear

theorem coordinate_linear (a : SignedAxisPermutation) (j : Fin 2) (x : P2) :
    coordinate (a.index j) (a.linear x) =
      (if a.sign j then 1 else -1) * coordinate j x := by
  cases hs : a.swap <;> fin_cases j <;>
    simp [coordinate, index, jointSheetIndex, linear_apply, hs, Fin.rev]

theorem coordinate_zero_iff (a : SignedAxisPermutation) (j : Fin 2) (x : P2) :
    coordinate (a.index j) (a.linear x) = 0 ↔ coordinate j x = 0 := by
  rw [coordinate_linear]
  cases a.sign j <;> simp

theorem side_iff (a : SignedAxisPermutation) (j : Fin 2) (b : Bool) (x : P2) :
    SignedJointCross.side b (coordinate j x) ↔
      SignedJointCross.side (signedTubeReindex (a.sign j) b)
        (coordinate (a.index j) (a.linear x)) := by
  rw [coordinate_linear]
  cases a.sign j <;> cases b <;>
    simp [SignedJointCross.side, signedTubeReindex]

theorem linear_trans_apply (a b : SignedAxisPermutation) (x : P2) :
    (a.trans b).linear x = b.linear (a.linear x) := by
  rcases a with ⟨aswap, asign⟩
  rcases b with ⟨bswap, bsign⟩
  cases aswap <;> cases bswap <;>
    cases ha0 : asign 0 <;> cases ha1 : asign 1 <;>
    cases hb0 : bsign 0 <;> cases hb1 : bsign 1 <;>
    simp [linear_apply, trans, index, jointSheetIndex, signedTubeReindex,
      ha0, ha1, hb0, hb1, Fin.rev]

theorem linear_apply_symm (a : SignedAxisPermutation) (x : P2) :
    a.linear (a.symm.linear x) = x := by
  rcases a with ⟨swap, sign⟩
  cases swap <;> cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [linear_apply, symm, index, jointSheetIndex, h0, h1, Fin.rev]

theorem linear_symm_apply (a : SignedAxisPermutation) (x : P2) :
    a.symm.linear (a.linear x) = x := by
  rcases a with ⟨swap, sign⟩
  cases swap <;> cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [linear_apply, symm, index, jointSheetIndex, h0, h1, Fin.rev]

theorem mem_diamond (a : SignedAxisPermutation) (x : P2) :
    x ∈ signedTubeDiamond ↔ a.linear x ∈ signedTubeDiamond := by
  rw [signedTubeDiamond_coordinate_iff, signedTubeDiamond_coordinate_iff]
  cases hs : a.swap <;> cases h0 : a.sign 0 <;> cases h1 : a.sign 1 <;>
    simp [linear_apply, hs, h0, h1, add_comm]

noncomputable def diamond (a : SignedAxisPermutation) :
    signedTubeDiamond ≃ₜ signedTubeDiamond :=
  a.linear.toHomeomorph.subtype (a.mem_diamond)

theorem diamond_trans_apply (a b : SignedAxisPermutation) (x : signedTubeDiamond) :
    (a.trans b).diamond x = b.diamond (a.diamond x) :=
  Subtype.ext (a.linear_trans_apply b x)

theorem diamond_apply_symm (a : SignedAxisPermutation) (x : signedTubeDiamond) :
    a.diamond (a.symm.diamond x) = x := Subtype.ext (a.linear_apply_symm x)

theorem diamond_symm_apply (a : SignedAxisPermutation) (x : signedTubeDiamond) :
    a.symm.diamond (a.diamond x) = x := Subtype.ext (a.linear_symm_apply x)

theorem diamond_isFinitePL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {G : signedTubeDiamond ≃ₜ s} (hG : G.IsFinitePL)
    (a : SignedAxisPermutation) : a.diamond.IsFinitePL := by
  obtain ⟨f, ⟨K, hK, hspace, _⟩, _⟩ := hG
  exact ⟨a.linear, ⟨K, hK, hspace,
    K.affineOnFaces_affine a.linear.toContinuousLinearMap.toContinuousAffineMap⟩,
      fun _ ↦ rfl⟩

theorem linear_corner (a : SignedAxisPermutation) (i : Fin 2) (b : Bool) :
    a.linear (signedTubeCorner i b) =
      signedTubeCorner (a.index i) (signedTubeReindex (a.sign i.rev) b) := by
  cases hs : a.swap <;> fin_cases i <;>
    cases h0 : a.sign 0 <;> cases h1 : a.sign 1 <;> cases b <;>
    norm_num [linear_apply, index, jointSheetIndex, signedTubeCorner, signedTubeReindex,
      hs, h0, h1, Fin.rev, Fin.last]

theorem linear_radius (a : SignedAxisPermutation) (i : Fin 2) (b : Bool) :
    a.linear '' signedTubeRadius i b =
      signedTubeRadius (a.index i) (signedTubeReindex (a.sign i.rev) b) := by
  have h := image_segment ℝ a.linear.toLinearMap.toAffineMap (0, 0) (signedTubeCorner i b)
  change a.linear '' segment ℝ (0, 0) (signedTubeCorner i b) =
    segment ℝ (a.linear (0, 0)) (a.linear (signedTubeCorner i b)) at h
  simpa only [signedTubeRadius, linear_zero, a.linear_corner i b] using h

def quarterLabel (a : SignedAxisPermutation) (label : Fin 2 → Bool) (j : Fin 2) : Bool :=
  signedTubeReindex (a.sign (a.index j)) (label (a.index j))

theorem mem_quarter (a : SignedAxisPermutation) (label : Fin 2 → Bool) (x : P2) :
    a.linear x ∈ signedTubeQuarter (a.quarterLabel label 0) (a.quarterLabel label 1) ↔
      x ∈ signedTubeQuarter (label 0) (label 1) := by
  rw [signedTubeQuarter_coordinate_iff, signedTubeQuarter_coordinate_iff]
  cases hs : a.swap <;>
    cases h0 : a.sign 0 <;> cases h1 : a.sign 1 <;>
    cases hb0 : label 0 <;> cases hb1 : label 1 <;>
    simp [linear_apply, quarterLabel, index, jointSheetIndex, signedTubeReindex,
      hs, h0, h1, hb0, hb1, Fin.rev, add_comm, and_left_comm]

theorem mem_sheet (a : SignedAxisPermutation) (x : signedTubeDiamond) (i : Fin 2) :
    (a.diamond x : P2) ∈ signedTubeSheet (a.index i) ↔
      (x : P2) ∈ signedTubeSheet i := by
  rw [signedTubeSheet_coordinate_iff _ (a.diamond x).property,
    signedTubeSheet_coordinate_iff _ x.property]
  exact a.coordinate_zero_iff i x

end SignedAxisPermutation

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SourceStripClosing
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- A computed signed frame acts on a whole sheet diameter with the
sign of its nonzero coordinate and the corresponding sheet permutation. -/
theorem signedSheetStripMap_closing (closing : SignedAxisPermutation)
    (j : Fin 2) (u a b : ℝ) :
    signedSheetStripMap (closing.index j) ((if closing.sign j.rev then u else -u), b) =
      (closing.linear (signedSheetStripMap j (u, a)).1, b) := by
  rcases closing with ⟨swap, sign⟩
  cases swap <;> fin_cases j <;> cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [signedSheetStripMap_apply, SignedAxisPermutation.index, jointSheetIndex,
      SignedAxisPermutation.linear_apply, h0, h1, Fin.rev]

/-- Away from the center, equality of two framed sheet diameters
determines both the sheet label and the transverse parameter. -/
theorem signed_sheet_coordinate_eq_iff (closing : SignedAxisPermutation)
    (j k : Fin 2) (u v : ℝ) :
    closing.linear (signedSheetStripMap j (u, 0)).1 =
        (signedSheetStripMap k (v, 0)).1 ↔
      (k = closing.index j ∧ v = (if closing.sign j.rev then u else -u)) ∨
        (u = 0 ∧ v = 0) := by
  rcases closing with ⟨swap, sign⟩
  cases swap <;> fin_cases j <;> fin_cases k <;>
    cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [signedSheetStripMap_apply, SignedAxisPermutation.index, jointSheetIndex,
      SignedAxisPermutation.linear_apply, h0, h1, Fin.rev] <;> aesop

/-- The physical tube's complete closing identification determines the
complete source-strip closing equations, including the central point.
Only nonaxis fiber uniqueness is used before taking the continuous limit. -/
theorem source_strip_closing_of_physical_closing
    {X E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S : Set F} (f : F → X) (inverse : E → X) (sigma : P2 × ℝ → E)
    {a b : ℝ} (hab : a < b) (closing : SignedAxisPermutation)
    (hclosing : ∀ x ∈ signedTubeDiamond, sigma (x, a) = sigma (closing.linear x, b))
    (phi : Fin 2 → P2 → F)
    (hPL : ∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hD : ∀ j, MapsTo (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) S)
    (hvalue : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      f (phi j z) = inverse (sigma (signedSheetStripMap j z)))
    (hunique : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → z.1 ≠ 0 →
      ∀ w ∈ S, f w = inverse (sigma (signedSheetStripMap j z)) → w = phi j z) :
    ∀ j u, u ∈ Icc (-1 : ℝ) 1 →
      phi j (u, a) = phi (closing.index j) ((if closing.sign j.rev then u else -u), b) := by
  intro j
  let negated : ℝ → ℝ := fun u => if closing.sign j.rev then u else -u
  have hneg : Continuous negated := by
    dsimp only [negated]
    split <;> fun_prop
  have hnegmem (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : negated u ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [negated]
    split
    · exact hu
    · constructor <;> linarith [hu.1, hu.2]
  have hleft (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      (u, a) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := ⟨hu, le_rfl, hab.le⟩
  have hright (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      (negated u, b) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := ⟨hnegmem u hu, hab.le, le_rfl⟩
  apply eqOn_transverse_interval_of_eq_ne_zero (by norm_num : (0 : ℝ) < 1)
    ((hPL j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hleft)
    ((hPL (closing.index j)).continuousOn.comp (hneg.prodMk continuous_const).continuousOn hright)
  intro u hu hne
  apply (hunique j (u, a) (hleft u hu) hne _ (hD _ (hright u hu)) ?_).symm
  rw [hvalue _ _ (hright u hu)]
  change inverse (sigma (signedSheetStripMap (closing.index j)
    ((if closing.sign j.rev then u else -u), b))) = _
  rw [signedSheetStripMap_closing closing j u a b]
  simpa only [signedSheetStripMap_apply] using
    congrArg inverse (hclosing _ (signedSheetStripMap_mem j (hleft u hu)).1).symm

/-- The actual opposite source branches and the computed closing
equations distinguish both axis lifts at every time, including the cut. -/
theorem source_axis_fibers_of_signed_tube
    {E F : Type*} (sigma : P2 × ℝ → E) {a b : ℝ} (hab : a < b)
    (closing : SignedAxisPermutation)
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (phi : Fin 2 → P2 → F) (graph : F → E)
    (hgraph : ∀ j s, s ∈ Icc a b → graph (phi j (0, s)) = sigma ((0, 0), s))
    (hsep : ∀ j s, s ∈ Icc a b → phi j (0, s) ≠ phi j.rev (0, s))
    (hclose : ∀ j, phi j (0, a) = phi (closing.index j) (0, b)) :
    ∀ j k (s t : Icc a b),
      phi j (0, s) = phi k (0, t) ↔
        (j = k ∧ s = t) ∨
        ((s : ℝ) = a ∧ (t : ℝ) = b ∧ k = closing.index j) ∨
        ((t : ℝ) = a ∧ (s : ℝ) = b ∧ j = closing.index k) := by
  have hindex (j k : Fin 2) (s : ℝ) (hs : s ∈ Icc a b)
      (heq : phi j (0, s) = phi k (0, s)) : j = k := by
    by_contra hne
    have hk : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all [Fin.rev]
    exact hsep j s hs (hk ▸ heq)
  have hzero : (0, 0) ∈ signedTubeDiamond := by
    rw [signedTubeDiamond_coordinate_iff]
    norm_num
  intro j k s t
  constructor
  · intro heq
    have hphysical : sigma ((0, 0), (s : ℝ)) = sigma ((0, 0), (t : ℝ)) :=
      (hgraph j s s.property).symm.trans ((congrArg graph heq).trans (hgraph k t t.property))
    rcases (hfib ⟨((0, 0), s), hzero, s.property⟩
      ⟨((0, 0), t), hzero, t.property⟩).mp hphysical with h | h | h
    · have hst : s = t := Subtype.ext (congrArg
        (fun z : ↥(signedTubeDiamond ×ˢ Icc a b) => (z : P2 × ℝ).2) h)
      subst t
      exact Or.inl ⟨hindex j k s s.property heq, rfl⟩
    · change (s : ℝ) = a ∧ (t : ℝ) = b ∧ _ at h
      have heq' : phi (closing.index j) (0, b) = phi k (0, b) := by
        rw [h.1, h.2.1] at heq
        exact (hclose j).symm.trans heq
      exact Or.inr (Or.inl ⟨h.1, h.2.1, (hindex _ _ b ⟨hab.le, le_rfl⟩ heq').symm⟩)
    · change (t : ℝ) = a ∧ (s : ℝ) = b ∧ _ at h
      have heq' : phi (closing.index k) (0, b) = phi j (0, b) := by
        rw [h.1, h.2.1] at heq
        exact (hclose k).symm.trans heq.symm
      exact Or.inr (Or.inr ⟨h.1, h.2.1, (hindex _ _ b ⟨hab.le, le_rfl⟩ heq').symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hs, ht, rfl⟩ | ⟨ht, hs, rfl⟩)
    · rfl
    · rw [hs, ht]
      exact hclose j
    · rw [hs, ht]
      exact (hclose k).symm

/-- Each cut strip is injective away from the two period ends, directly
from the whole physical tube fiber relation. -/
theorem source_strip_injOn_open_of_signed_tube
    {E F : Type*} (sigma : P2 × ℝ → E) {a b : ℝ}
    (closing : SignedAxisPermutation)
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (phi : Fin 2 → P2 → F) (graph : F → E)
    (hgraph : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      graph (phi j z) = sigma (signedSheetStripMap j z)) :
    ∀ j, InjOn (phi j) (Ioo (-1 : ℝ) 1 ×ˢ Ioo a b) := by
  intro j z hz w hw heq
  have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩
  have hw' : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩
  have heq' := (hgraph j z hz').symm.trans ((congrArg graph heq).trans (hgraph j w hw'))
  rcases (hfib ⟨_, signedSheetStripMap_mem j hz'⟩
    ⟨_, signedSheetStripMap_mem j hw'⟩).mp heq' with h | h | h
  · have hv := congrArg Subtype.val h
    apply Prod.ext
    · have hcoord := congrArg (fun q : P2 × ℝ => if j = 0 then q.1.2 else q.1.1) hv
      fin_cases j <;> simpa [signedSheetStripMap_apply] using hcoord
    · simpa only [signedSheetStripMap_apply] using congrArg Prod.snd hv
  · exact (hz.2.1.ne' (by simpa only [signedSheetStripMap_apply] using h.1)).elim
  · exact (hw.2.1.ne' (by simpa only [signedSheetStripMap_apply] using h.1)).elim

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentSourceAxis
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The model axis has precisely the selected self-paired component as
its entire original disk preimage. -/
theorem ComponentBranchModel.graph_mem_self_paired_axis_iff
    (D : ComponentBranchModel old i) (hself : old.mate i = i)
    {w : V2} (hw : w ∈ D2) (hcore : f w ∈ D.core) :
    D.graph (f w) ∈ D.axis.space ↔ w ∈ old.pieces i := by
  have hphysical : D.graph (f w) ∈ D.axis.space ↔ f w ∈ f '' old.pieces i := by
    rw [D.axis_space]
    constructor
    · rintro ⟨v, hv, hgraph⟩
      exact ⟨v, hv, (D.graph_separates (f w) hcore (f v) hgraph.symm).symm⟩
    · rintro ⟨v, hv, hfv⟩
      exact ⟨v, hv, congrArg D.graph hfv⟩
  rw [hphysical, old.piece_image_preimage i w hw, hself, union_self]

/-- The literal middle parameter of either actual source strip is
exactly its intersection with the original selected polygon component. -/
theorem ComponentBranchModel.source_strip_selected_iff
    (D : ComponentBranchModel old i) (hself : old.mate i = i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (haxis : ∀ z ∈ signedTubeDiamond ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (phi : Fin 2 → P2 → V2)
    (hphi : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ D2 ∧ f (phi j z) = (D.inverse (sigma (signedSheetStripMap j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (signedSheetStripMap j z)) :
    ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z ∈ old.pieces i ↔ z.1 = 0) := by
  intro j z hz
  have h := hphi j z hz
  have hcore : f (phi j z) ∈ D.core := h.2.1.symm ▸ (D.inverse _).property
  rw [← D.graph_mem_self_paired_axis_iff hself h.1 hcore, h.2.2,
    haxis _ (signedSheetStripMap_mem j hz)]
  fin_cases j <;> simp [signedSheetStripMap_apply]

/-- The two actual axis lifts exhaust the whole selected source
component. This uses the complete disk-preimage equation of the tube. -/
theorem ComponentBranchModel.source_strip_axis_cover
    (D : ComponentBranchModel old i) (hself : old.mate i = i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (haxis : ∀ z ∈ signedTubeDiamond ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (haxisimage : (fun s => sigma ((0, 0), s)) '' Icc a b = D.axis.space)
    (phi : Fin 2 → P2 → V2)
    (hphi : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ D2 ∧ f (phi j z) = (D.inverse (sigma (signedSheetStripMap j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (signedSheetStripMap j z))
    (hwhole : D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (signedTubeDiamond ×ˢ Icc a b)) =
      ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) :
    (⋃ j, (fun s => phi j (0, s)) '' Icc a b) = old.pieces i := by
  have hselected := D.source_strip_selected_iff hself sigma haxis phi hphi
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  ext w
  constructor
  · intro hw
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hw
    exact (hselected j (0, s) ⟨hzero, hs⟩).mpr rfl
  · intro hw
    have hwD : w ∈ D2 := (old.piece_subset_double i hw).1
    have hgraph : D.graph (f w) ∈ D.axis.space :=
      D.axis_space.symm.subset ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hsig⟩ := haxisimage.symm.subset hgraph
    change sigma ((0, 0), s) = D.graph (f w) at hsig
    have hsK : sigma ((0, 0), s) ∈ D.complex.space :=
      SimplicialComplex.space_subset_of_le D.axis_le (hsig.symm ▸ hgraph)
    have hvalue : (D.inverse (sigma ((0, 0), s)) : X) = f w :=
      D.graph_separates _ (D.inverse _).property _ ((D.graph_inverse _ hsK).trans hsig)
    have hwpre : w ∈ D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (signedTubeDiamond ×ˢ Icc a b)) := by
      refine ⟨hwD, ((0, 0), s), ⟨?_, hs⟩, hvalue⟩
      rw [signedTubeDiamond_coordinate_iff]
      norm_num
    obtain ⟨j, z, hz, hzw⟩ := mem_iUnion.mp (hwhole.subset hwpre)
    have hz0 : z.1 = 0 := (hselected j z hz).mp (hzw.symm ▸ hw)
    refine mem_iUnion.mpr ⟨j, z.2, hz.2, ?_⟩
    have hform : (0, z.2) = z := Prod.ext hz0.symm rfl
    exact (congrArg (phi j) hform).trans hzw

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SourceStripFibers
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)

/-- The source cut strips have exactly the computed signed closing
fibers. Their two source points over the central axis remain distinct
except for that same endpoint identification. -/
theorem source_strip_fibers_of_signed_tube
    {E F : Type*} (sigma : P2 × ℝ → E) {a b : ℝ}
    (closing : SignedAxisPermutation)
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (phi : Fin 2 → P2 → F) (graph : F → E)
    (hgraph : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      graph (phi j z) = sigma (signedSheetStripMap j z))
    (hsep : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → phi j z ≠ phi j.rev z)
    (hclose : ∀ j u, u ∈ Icc (-1 : ℝ) 1 →
      phi j (u, a) = phi (closing.index j) ((if closing.sign j.rev then u else -u), b)) :
    ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔
        (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = closing.index j ∧
          w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = closing.index k ∧
          z.1 = (if closing.sign k.rev then w.1 else -w.1))) := by
  have hindex (j k : Fin 2) (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
      (heq : phi j z = phi k z) : j = k := by
    by_contra hne
    have hk : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all [Fin.rev]
    exact hsep j z hz (hk ▸ heq)
  have hwrap (j k : Fin 2) (z w : P2)
      (hw : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) (hza : z.2 = a) (hwb : w.2 = b)
      (hc : closing.linear (signedSheetStripMap j z).1 = (signedSheetStripMap k w).1)
      (heq : phi j z = phi k w) :
      k = closing.index j ∧ w.1 = (if closing.sign j.rev then z.1 else -z.1) := by
    have hcoords : closing.linear (signedSheetStripMap j (z.1, 0)).1 =
        (signedSheetStripMap k (w.1, 0)).1 := by
      simpa only [signedSheetStripMap_apply] using hc
    rcases (signed_sheet_coordinate_eq_iff closing j k z.1 w.1).mp hcoords with h | h
    · exact h
    · have hzform : z = (0, a) := Prod.ext h.1 hza
      have hwform : w = (0, b) := Prod.ext h.2 hwb
      rw [hzform, hwform] at heq
      have hc0 : phi j (0, a) = phi (closing.index j) (0, b) := by
        simpa using hclose j 0 (by norm_num)
      have hind := hindex (closing.index j) k (0, b) (hwform ▸ hw) (hc0.symm.trans heq)
      exact ⟨hind.symm, by rw [h.1, h.2]; simp⟩
  intro j k z hz w hw
  constructor
  · intro heq
    have heq' := (hgraph j z hz).symm.trans ((congrArg graph heq).trans (hgraph k w hw))
    rcases (hfib ⟨_, signedSheetStripMap_mem j hz⟩
      ⟨_, signedSheetStripMap_mem k hw⟩).mp heq' with h | h | h
    · have hv := congrArg Subtype.val h
      have htime : z.2 = w.2 := by simpa only [signedSheetStripMap_apply] using congrArg Prod.snd hv
      have hcoords : SignedAxisPermutation.refl.linear (signedSheetStripMap j (z.1, 0)).1 =
          (signedSheetStripMap k (w.1, 0)).1 := by
        simpa [SignedAxisPermutation.linear_apply, SignedAxisPermutation.refl,
          signedSheetStripMap_apply] using congrArg Prod.fst hv
      have hh := (signed_sheet_coordinate_eq_iff SignedAxisPermutation.refl j k z.1 w.1).mp hcoords
      simp only [SignedAxisPermutation.refl, SignedAxisPermutation.index, jointSheetIndex,
        Bool.false_eq_true, if_false, if_true] at hh
      rcases hh with ⟨hkj, hcoord⟩ | ⟨hz0, hw0⟩
      · exact Or.inl ⟨hkj.symm, Prod.ext hcoord.symm htime⟩
      · have hzw : z = w := Prod.ext (hz0.trans hw0.symm) htime
        exact Or.inl ⟨hindex j k z hz (hzw.symm ▸ heq), hzw⟩
    · have hza : z.2 = a := by simpa only [signedSheetStripMap_apply] using h.1
      have hwb : w.2 = b := by simpa only [signedSheetStripMap_apply] using h.2.1
      exact Or.inr (Or.inl ⟨hza, hwb, hwrap j k z w hw hza hwb h.2.2 heq⟩)
    · have hwa : w.2 = a := by simpa only [signedSheetStripMap_apply] using h.1
      have hzb : z.2 = b := by simpa only [signedSheetStripMap_apply] using h.2.1
      exact Or.inr (Or.inr ⟨hwa, hzb, hwrap k j w z hz hwa hzb h.2.2 heq.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hza, hwb, rfl, hcoord⟩ | ⟨hwa, hzb, rfl, hcoord⟩)
    · rfl
    · have hzform : z = (z.1, a) := Prod.ext rfl hza
      have hwform : w = ((if closing.sign j.rev then z.1 else -z.1), b) := Prod.ext hcoord hwb
      rw [hzform, hwform]
      exact hclose j z.1 hz.1
    · have hwform : w = (w.1, a) := Prod.ext rfl hwa
      have hzform : z = ((if closing.sign k.rev then w.1 else -w.1), b) := Prod.ext hcoord hzb
      rw [hzform, hwform]
      exact (hclose k w.1 hw.1).symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SignedAxisMonodromy
section
set_option maxHeartbeats 1200000
/-!
# Planar classification of signed axis monodromy

The two sides of an actual planar source strip have opposite Jordan
labels. Exchanged end identifications therefore have equal transverse
signs, excluding quarter-turn monodromy. The remaining exchanged case
is conjugate to the standard reflection used by the resolving annulus.
See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Geometry

namespace Polygon

/-- The complete transverse half-strips occupy opposite Jordan sides. -/
theorem transverse_strip_side_labels {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : FinitePiecewiseAffineOn f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0) :
    (f '' (Ioc 0 r ×ˢ Icc a b) ⊆ P.inside ∧
      f '' (Ico (-r) 0 ×ˢ Icc a b) ⊆ P.outside) ∨
    (f '' (Ico (-r) 0 ×ˢ Icc a b) ⊆ P.inside ∧
      f '' (Ioc 0 r ×ˢ Icc a b) ⊆ P.outside) := by
  let S := Icc (-r) r ×ˢ Icc a b
  let A := Ioc 0 r ×ˢ Icc a b
  let B := Ico (-r) 0 ×ˢ Icc a b
  have hAS : A ⊆ S := fun x hx ↦
    ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hBS : B ⊆ S := fun x hx ↦
    ⟨⟨hx.1.1, hx.1.2.le.trans hr.le⟩, hx.2⟩
  have hA : IsPreconnected (f '' A) :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image f (hf.continuousOn.mono hAS)
  have hB : IsPreconnected (f '' B) :=
    (isPreconnected_Ico.prod isPreconnected_Icc).image f (hf.continuousOn.mono hBS)
  have hcomp : f '' A ∪ f '' B ⊆ (P.boundary ℝ)ᶜ := by
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
    · exact hx.1.1.ne' ((haxis x (hAS hx)).mp hy)
    · exact hx.1.2.ne ((haxis x (hBS hx)).mp hy)
  let q : ℝ × ℝ := (0, (a + b) / 2)
  have hq : q ∈ Ioo (-r) r ×ˢ Ioo a b := by
    dsimp [q]
    constructor <;> constructor <;> linarith
  obtain ⟨K, hK, hconv, hqK, hKsub⟩ :=
    (isOpen_Ioo.prod isOpen_Ioo).exists_finite_convex_neighborhood hq
  have hKS : K.space ⊆ S := fun x hx ↦
    ⟨⟨(hKsub hx).1.1.le, (hKsub hx).1.2.le⟩,
      (hKsub hx).2.1.le, (hKsub hx).2.2.le⟩
  have hqU : f q ∈ interior (f '' K.space) :=
    (hf.restrict K hK hKS).mem_interior_image_of_convex hconv rfl
      (hinj.mono hKsub) hqK
  have hqP : f q ∈ P.boundary ℝ :=
    (haxis q (hKS (interior_subset hqK))).mpr rfl
  have hcover : interior (f '' K.space) \ P.boundary ℝ ⊆ f '' A ∪ f '' B := by
    rintro y ⟨hy, hyP⟩
    obtain ⟨x, hxK, rfl⟩ := interior_subset hy
    have hx := hKS hxK
    have hx0 : x.1 ≠ 0 := fun heq ↦ hyP ((haxis x hx).mpr heq)
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · exact Or.inr ⟨x, ⟨⟨hx.1.1, hn⟩, hx.2⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨⟨hp, hx.1.2⟩, hx.2⟩, rfl⟩
  have hsideA := hA.subset_or_subset (P.isOpen_inside hP hinjP)
    (P.isOpen_outside hP hinjP) P.disjoint_inside_outside
    ((subset_union_left.trans hcomp).trans P.compl_boundary_eq_inside_union_outside.subset)
  have hsideB := hB.subset_or_subset (P.isOpen_inside hP hinjP)
    (P.isOpen_outside hP hinjP) P.disjoint_inside_outside
    ((subset_union_right.trans hcomp).trans P.compl_boundary_eq_inside_union_outside.subset)
  rcases hsideA with hAi | hAo <;> rcases hsideB with hBi | hBo
  · have hqcl : f q ∈ closure P.outside :=
      frontier_subset_closure ((P.frontier_outside hP hinjP).symm ▸ hqP)
    obtain ⟨z, hzU, hzO⟩ := mem_closure_iff.mp hqcl _ isOpen_interior hqU
    exact False.elim (Set.disjoint_left.mp P.disjoint_inside_outside
      ((hcover ⟨hzU, hzO.1⟩).elim (fun h ↦ hAi h) (fun h ↦ hBi h)) hzO)
  · exact Or.inl ⟨hAi, hBo⟩
  · exact Or.inr ⟨hBi, hAo⟩
  · have hqcl : f q ∈ closure P.inside :=
      frontier_subset_closure ((P.frontier_inside hP hinjP).symm ▸ hqP)
    obtain ⟨z, hzU, hzI⟩ := mem_closure_iff.mp hqcl _ isOpen_interior hqU
    exact False.elim (Set.disjoint_left.mp P.disjoint_inside_outside hzI
      ((hcover ⟨hzU, hzI.1⟩).elim (fun h ↦ hAo h) (fun h ↦ hBo h)))

/-- Two actual source strips with exchanged ends have equal closing signs. -/
theorem exchanged_strip_signs_eq {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → (ℝ × ℝ) → (ℝ × ℝ))
    (hPL : ∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn (phi 0) (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ P.boundary ℝ ↔ x.1 = 0))
    (sign : Fin 2 → Bool)
    (hclose : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi j.rev ((if sign j.rev then u else -u), b)) :
    sign 0 = sign 1 := by
  let A := phi 0 '' (Ioc 0 r ×ˢ Icc a b)
  let B := phi 0 '' (Ico (-r) 0 ×ˢ Icc a b)
  let Z := phi 1 '' (Ioc 0 r ×ˢ Icc a b)
  have hhalf : Ioc 0 r ×ˢ Icc a b ⊆ Icc (-r) r ×ˢ Icc a b := by
    intro x hx
    exact ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hZ : IsPreconnected Z :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image (phi 1)
      ((hPL 1).continuousOn.mono hhalf)
  have hZcomp : Z ⊆ (P.boundary ℝ)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx.1.1.ne' ((haxis 1 x (hhalf hx)).mp h)
  have hZside := hZ.subset_or_subset (P.isOpen_inside hP hinjP)
    (P.isOpen_outside hP hinjP) P.disjoint_inside_outside
    (hZcomp.trans P.compl_boundary_eq_inside_union_outside.subset)
  have hsides := P.transverse_strip_side_labels hP hinjP hr hab (hPL 0) hinj (haxis 0)
  have hno (p q : ℝ × ℝ) (hpA : p ∈ A) (hpZ : p ∈ Z)
      (hqB : q ∈ B) (hqZ : q ∈ Z) : False := by
    rcases hsides with ⟨hAi, hBo⟩ | ⟨hBi, hAo⟩ <;> rcases hZside with hZi | hZo
    · exact Set.disjoint_left.mp P.disjoint_inside_outside (hZi hqZ) (hBo hqB)
    · exact Set.disjoint_left.mp P.disjoint_inside_outside (hAi hpA) (hZo hpZ)
    · exact Set.disjoint_left.mp P.disjoint_inside_outside (hZi hpZ) (hAo hpA)
    · exact Set.disjoint_left.mp P.disjoint_inside_outside (hBi hqB) (hZo hqZ)
  have hrI : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hnrI : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hAa : phi 0 (r, a) ∈ A := ⟨(r, a), ⟨⟨hr, le_rfl⟩, le_rfl, hab.le⟩, rfl⟩
  have hAb : phi 0 (r, b) ∈ A := ⟨(r, b), ⟨⟨hr, le_rfl⟩, hab.le, le_rfl⟩, rfl⟩
  have hBa : phi 0 (-r, a) ∈ B :=
    ⟨(-r, a), ⟨⟨le_rfl, neg_lt_zero.mpr hr⟩, le_rfl, hab.le⟩, rfl⟩
  have hBb : phi 0 (-r, b) ∈ B :=
    ⟨(-r, b), ⟨⟨le_rfl, neg_lt_zero.mpr hr⟩, hab.le, le_rfl⟩, rfl⟩
  have hZa : phi 1 (r, a) ∈ Z := ⟨(r, a), ⟨⟨hr, le_rfl⟩, le_rfl, hab.le⟩, rfl⟩
  have hZb : phi 1 (r, b) ∈ Z := ⟨(r, b), ⟨⟨hr, le_rfl⟩, hab.le, le_rfl⟩, rfl⟩
  cases h0 : sign 0 <;> cases h1 : sign 1
  · rfl
  · have hc0 : phi 0 (r, a) = phi 1 (r, b) := by
      simpa [Fin.rev, h1] using hclose 0 r hrI
    have hc1 : phi 1 (r, a) = phi 0 (-r, b) := by
      simpa [Fin.rev, h0] using hclose 1 r hrI
    exact (hno _ _ hAa (hc0.symm ▸ hZb) hBb (hc1 ▸ hZa)).elim
  · have hc0 : phi 0 (-r, a) = phi 1 (r, b) := by
      simpa [Fin.rev, h1] using hclose 0 (-r) hnrI
    have hc1 : phi 1 (r, a) = phi 0 (r, b) := by
      simpa [Fin.rev, h0] using hclose 1 r hrI
    exact (hno _ _ hAb (hc1 ▸ hZa) hBa (hc0.symm ▸ hZb)).elim
  · rfl

end Polygon

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)

/-- The connected original source component rules out two separately
closed sheet trajectories. Its actual closing permutation must swap them. -/
theorem signed_axis_closing_swaps_of_connected_source
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (closing : SignedAxisPermutation) {a b : ℝ} (hab : a < b)
    (axis : Fin 2 → ℝ → X) (haxis : ∀ j, ContinuousOn (axis j) (Icc a b))
    (C : Set X) (hC : IsPreconnected C)
    (hcover : C = axis 0 '' Icc a b ∪ axis 1 '' Icc a b)
    (hfib : ∀ (j k : Fin 2) s, s ∈ Icc a b → ∀ t, t ∈ Icc a b →
      (axis j s = axis k t ↔ (j = k ∧ s = t) ∨
        (s = a ∧ t = b ∧ k = closing.index j) ∨
        (t = a ∧ s = b ∧ j = closing.index k))) :
    closing.swap = true := by
  cases hs : closing.swap with
  | true => rfl
  | false =>
    have hcompact (j : Fin 2) := isCompact_Icc.image_of_continuousOn (haxis j)
    have h0 : axis 0 a ∈ axis 0 '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    have h1 : axis 1 a ∈ axis 1 '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    obtain ⟨x, _, ⟨s, hsI, hsx⟩, ⟨t, htI, htx⟩⟩ :=
      isPreconnected_closed_iff.mp hC _ _ (hcompact 0).isClosed (hcompact 1).isClosed
        hcover.subset ⟨axis 0 a, hcover.symm ▸ Or.inl h0, h0⟩
        ⟨axis 1 a, hcover.symm ▸ Or.inr h1, h1⟩
    have h := (hfib 0 1 s hsI t htI).mp (hsx.trans htx.symm)
    simp [SignedAxisPermutation.index, jointSheetIndex, hs] at h

/-- The source-coordinate version of the exchanged-strip obstruction. -/
theorem exchanged_source_strip_signs_eq {n : ℕ}
    (P : Polygon V2 (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → P2 → V2)
    (hPL : ∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn (phi 0) (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ P.boundary ℝ ↔ x.1 = 0))
    (sign : Fin 2 → Bool)
    (hclose : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi j.rev ((if sign j.rev then u else -u), b)) :
    sign 0 = sign 1 := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Q := P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ := P.affineImage_of_leftInvOn hP hinjP
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ ↦ e.symm_apply_apply _)
  apply Q.exchanged_strip_signs_eq hQ.2.1 hQ.1 hr hab (fun j ↦ e ∘ phi j)
    (fun j ↦ (hPL j).postcomp e.toContinuousLinearMap.toContinuousAffineMap)
    (fun _ hx _ hy hxy ↦ hinj hx hy (e.injective hxy)) ?_ sign
    (fun j u hu ↦ congrArg e (hclose j u hu))
  intro j x hx
  change e (phi j x) ∈ (P.affineImage _).boundary ℝ ↔ x.1 = 0
  rw [P.affineImage_boundary]
  exact e.injective.mem_set_image.trans (haxis j x hx)

/-- Actual planar source strips exclude all signed closures except the
identity and an exchange with equal coordinate signs. -/
theorem signed_axis_closing_classification_from_source_strips {n : ℕ}
    (P : Polygon V2 (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → P2 → V2)
    (hPL : ∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : ∀ j, InjOn (phi j) (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ P.boundary ℝ ↔ x.1 = 0))
    (closing : SignedAxisPermutation)
    (hclose : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi (closing.index j)
        ((if closing.sign j.rev then u else -u), b)) :
    closing = SignedAxisPermutation.refl ∨
      (closing.swap = true ∧ closing.sign 0 = closing.sign 1) := by
  cases hs : closing.swap with
  | false =>
    have hsign (j : Fin 2) : closing.sign j.rev = true :=
      P.strip_closing_sign_eq_true_in_coordinates (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
        hP hinjP hr hab (hPL j) (hinj j) (haxis j) (closing.sign j.rev)
        (by simpa [SignedAxisPermutation.index, jointSheetIndex, hs] using
          hclose j r ⟨by linarith, le_rfl⟩)
    refine Or.inl (SignedAxisPermutation.ext hs ?_)
    funext j
    simpa [SignedAxisPermutation.refl] using hsign j.rev
  | true =>
    refine Or.inr ⟨rfl, exchanged_source_strip_signs_eq P hP hinjP hr hab
      phi hPL (hinj 0) haxis closing.sign ?_⟩
    intro j u hu
    simpa [SignedAxisPermutation.index, jointSheetIndex, hs] using hclose j u hu

/-- Globally separated actual source sheets rule out an axis exchange;
their planar source polygons then force both signs to be positive. -/
theorem signed_axis_closing_eq_refl_of_paired_sheets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (sigma : P2 × ℝ → E) (closing : SignedAxisPermutation)
    (hPL : FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc a b))
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (S : Fin 2 → Set E) (C : Fin 2 → Set V2) (A : Set E)
    (u : ∀ j, S j ≃ₜ C j) (hu : ∀ j, (u j).IsFinitePL)
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).HasSimplicialEdges) (hinjP : ∀ j, Function.Injective (P j))
    (hsheet : ∀ j (x : ↥(signedTubeDiamond ×ˢ Icc a b)),
      sigma x ∈ S j ↔ (x : P2 × ℝ).1 ∈ signedTubeSheet j)
    (haxis : ∀ x : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x ∈ A ↔ (x : P2 × ℝ).1 = (0, 0))
    (huaxis : ∀ j (z : S j), (u j z : V2) ∈ (P j).boundary ℝ ↔ (z : E) ∈ A) :
    closing = SignedAxisPermutation.refl := by
  have hc : ((0, 1) : P2) ∈ signedTubeDiamond := by
    rw [signedTubeDiamond_coordinate_iff]
    norm_num
  have hx : (((0, 1) : P2), a) ∈ signedTubeDiamond ×ˢ Icc a b :=
    ⟨hc, le_rfl, hab.le⟩
  have hy : (closing.linear (0, 1), b) ∈ signedTubeDiamond ×ˢ Icc a b :=
    ⟨(closing.mem_diamond _).mp hc, hab.le, le_rfl⟩
  have heq : sigma ((0, 1), a) = sigma (closing.linear (0, 1), b) :=
    (hfib ⟨_, hx⟩ ⟨_, hy⟩).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hleft : sigma ((0, 1), a) ∈ S 0 :=
    (hsheet 0 ⟨_, hx⟩).mpr ((signedTubeSheet_coordinate_iff _ hc 0).mpr rfl)
  have hz := (signedTubeSheet_coordinate_iff _ hy.1 0).mp
    ((hsheet 0 ⟨_, hy⟩).mp (heq ▸ hleft))
  have hswap : closing.swap = false := by
    cases hs : closing.swap with
    | false => rfl
    | true =>
      cases hsign : closing.sign 1 <;>
        simp [SignedAxisPermutation.linear_apply, hs, hsign] at hz
  have hlinear (x : P2) : closing.linear x = signedTubeReflection closing.sign x := by
    simp [SignedAxisPermutation.linear_apply, hswap, signedTubeReflection_apply]
  have hsign := signed_diamond_closing_eq_true hab sigma closing.sign hPL
    (fun x y ↦ by simpa only [hlinear] using hfib x y)
    S C A u hu n P hP hinjP hsheet haxis huaxis
  exact SignedAxisPermutation.ext hswap (funext hsign)

namespace SignedAxisPermutation

/-- A diagonal sign change conjugates either allowed exchange to the
positive coordinate swap. -/
def reflectionFrame (a : SignedAxisPermutation) : SignedAxisPermutation :=
  ⟨false, ![true, a.sign 0]⟩

theorem reflectionFrame_conjugate (a : SignedAxisPermutation)
    (hswap : a.swap = true) (hsign : a.sign 0 = a.sign 1) (x : P2) :
    a.linear (a.reflectionFrame.linear x) = a.reflectionFrame.linear (x.2, x.1) := by
  cases h0 : a.sign 0 <;>
    simp [linear_apply, reflectionFrame, hswap, ← hsign, h0]

/-- The actual square-to-diamond coordinates with the computed sign frame. -/
noncomputable def reflectionCoordinates (a : SignedAxisPermutation) : P2 ≃L[ℝ] P2 :=
  signedSquareToDiamond.trans a.reflectionFrame.linear

theorem reflectionCoordinates_conjugate (a : SignedAxisPermutation)
    (hswap : a.swap = true) (hsign : a.sign 0 = a.sign 1) (x : P2) :
    a.linear (a.reflectionCoordinates x) = a.reflectionCoordinates (x.1, -x.2) := by
  change a.linear (a.reflectionFrame.linear (signedSquareToDiamond x)) =
    a.reflectionFrame.linear (signedSquareToDiamond (x.1, -x.2))
  rw [a.reflectionFrame_conjugate hswap hsign]
  congr 1
  ext <;> simp [signedSquareToDiamond_apply, sub_eq_add_neg]

theorem reflectionCoordinates_mem (a : SignedAxisPermutation) (x : P2) :
    a.reflectionCoordinates x ∈ signedTubeDiamond ↔
      x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  (a.reflectionFrame.mem_diamond (signedSquareToDiamond x)).symm.trans
    (signedSquareToDiamond_mem x)

end SignedAxisPermutation

end PoincareMT.M76.Dehn
end
