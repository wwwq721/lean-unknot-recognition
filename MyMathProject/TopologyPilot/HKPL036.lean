-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Order.Compact
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL034
import MyMathProject.TopologyPilot.HKPL035

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CenteredAnnulusChart
section
set_option maxHeartbeats 1200000
/-!
# The centered open PL annulus chart

The actual source-circle translation and planar translation
conjugate the constructed annulus chart. Its source remains
the whole open circle band, and its fixed central square is
retained for crossing-band gluing. See Hatcher p. 7,
Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The centered band is an actual open partial homeomorphism
on its entire open circle strip, with the literal centered
function retained. See Hatcher p. 7 and M76 derivation 270. -/
theorem exists_centeredAnnulus_openPartialHomeomorph {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    ∃ e : OpenPartialHomeomorph (AddCircle (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (AddCircle (4 * L) × ℝ) → ℝ × ℝ) = centeredAnnulusMap L hL := by
  obtain ⟨e, heS, heval⟩ := exists_annulus_openPartialHomeomorph hL hd hwidth
  let A : (AddCircle (4 * L) × ℝ) ≃ₜ (AddCircle (4 * L) × ℝ) :=
    (Homeomorph.addLeft ((L / 2 : ℝ) : AddCircle (4 * L))).prodCongr (Homeomorph.refl ℝ)
  let B : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-(L / 2), 0)).toHomeomorph
  let C := A.toOpenPartialHomeomorph.trans (e.trans B.toOpenPartialHomeomorph)
  refine ⟨C, ?_, ?_⟩
  · ext p
    change (p ∈ univ ∧ A p ∈ e.source ∧ e (A p) ∈ univ) ↔
      p ∈ univ ×ˢ Ioo (-d) d
    rw [heS]
    simp only [mem_univ, true_and, and_true, mem_prod]
    rfl
  · funext p
    change B (e (A p)) = centeredAnnulusMap L hL p
    rw [heval]
    change (-(L / 2) +
        (annulusMap L hL ((((L / 2 : ℝ) : AddCircle (4 * L)) + p.1), p.2)).1,
        0 + (annulusMap L hL ((((L / 2 : ℝ) : AddCircle (4 * L)) + p.1), p.2)).2) = _
    simp only [centeredAnnulusMap, zero_add, sub_eq_add_neg, add_comm]

/-- Every actual quotient-coordinate expression of the
centered annulus chart belongs to the PL groupoid in both
directions. See Hamilton p. 66 and M76 derivation 270. -/
theorem exists_centeredAnnulus_PL_openPartialHomeomorph {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ e : OpenPartialHomeomorph (AddCircle (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (AddCircle (4 * L) × ℝ) → ℝ × ℝ) = centeredAnnulusMap L hL ∧
      ∀ a : ℝ, ((AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
        (OpenPartialHomeomorph.refl ℝ)).trans e ∈ piecewiseAffineGroupoid (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨e, heS, heval⟩ := exists_centeredAnnulus_openPartialHomeomorph hL hd hwidth
  refine ⟨e, heS, heval, ?_⟩
  intro a
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  apply (mem_piecewiseAffineGroupoid_iff_forward (Q.trans e)).mpr
  have hPL := (locallyPiecewiseAffineOn_centeredAnnulusMap_lift hL hd hwidth).mono
    (Q.trans e).open_source (fun p hp => by
      have h := hp.2
      rw [heS] at h
      exact ⟨mem_univ _, h.2⟩)
  apply hPL.congr
  intro p _
  change centeredAnnulusMap L hL ((p.1 : AddCircle (4 * L)), p.2) = e (Q p)
  rw [heval]
  rfl

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.TorusHorizontalBand
section
set_option maxHeartbeats 1200000
/-!
# The actual horizontal PL band of the two-torus

The short transverse quotient chart followed by the centered
annulus gives a complete circle band on the actual product
torus. Its standard quotient-coordinate expressions are PL,
and its whole central square is fixed exactly. See Hatcher
p. 7, Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The actual horizontal torus band has its full prescribed
source, fixed central square and PL quotient-coordinate maps.
This is one of Hatcher's two crossing bands. See Hatcher p. 7,
Hamilton p. 66 and M76 derivation 270. -/
theorem exists_horizontal_torus_band {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) (hcore : 6 * d ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ H : OpenPartialHomeomorph (AddCircle (4 * L) × AddCircle (4 * L)) (ℝ × ℝ),
      H.source = univ ×ˢ (((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d) ∧
      (∀ p, H p = centeredAnnulusMap L hL
        (p.1, (AddCircle.shortArcQuotient (4 * L) d).symm p.2)) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        H ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ, ((AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
        (AddCircle.openPartialHomeomorphCoe (4 * L) b)).trans H ∈
          piecewiseAffineGroupoid (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hdhalf : d < (4 * L) / 2 := by linarith
  obtain ⟨e, heS, heval, hePL⟩ := exists_centeredAnnulus_PL_openPartialHomeomorph hL hd hwidth
  let q := AddCircle.shortArcQuotient (4 * L) d
  let H := ((OpenPartialHomeomorph.refl (AddCircle (4 * L))).prod q.symm).trans e
  have hHS : H.source = univ ×ˢ q.target := by
    ext p
    change ((p.1 ∈ univ ∧ p.2 ∈ q.target) ∧ (p.1, q.symm p.2) ∈ e.source) ↔
      (p.1 ∈ univ ∧ p.2 ∈ q.target)
    constructor
    · exact And.left
    · intro hp
      refine ⟨hp, ?_⟩
      rw [heS]
      refine ⟨mem_univ _, ?_⟩
      rw [← AddCircle.shortArcQuotient_source (4 * L) hdhalf]
      exact q.symm.mapsTo hp.2
  have hHval (p : AddCircle (4 * L) × AddCircle (4 * L)) :
      H p = centeredAnnulusMap L hL (p.1, q.symm p.2) := by
    change e (p.1, q.symm p.2) = _
    rw [heval]
  refine ⟨H, ?_, hHval, ?_, ?_⟩
  · rw [hHS, AddCircle.shortArcQuotient_target (4 * L) hdhalf]
  · intro s hs t ht
    rw [hHval, AddCircle.shortArcQuotient_symm_coe (4 * L) hdhalf ht]
    exact centeredAnnulusMap_core hL hwidth hcore
      (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  · intro a b
    let qa := AddCircle.openPartialHomeomorphCoe (4 * L) a
    let qb := AddCircle.openPartialHomeomorphCoe (4 * L) b
    have hfactor : (qa.prod qb).trans H =
        ((OpenPartialHomeomorph.refl ℝ).prod (qb.trans q.symm)).trans
          ((qa.prod (OpenPartialHomeomorph.refl ℝ)).trans e) := by
      simp only [H, ← OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.prod_trans,
        OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_trans]
    rw [hfactor]
    apply (piecewiseAffineGroupoid (ℝ × ℝ)).trans
    · exact piecewiseAffineGroupoid_prod _ _ (piecewiseAffineGroupoid ℝ).id_mem
        (AddCircle.shortArcQuotient_transition_mem_piecewiseAffineGroupoid (4 * L) d b)
    · exact hePL a

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.TorusCrossingBandCharts
section
set_option maxHeartbeats 1200000
/-!
# The two actual crossing PL charts on the torus

Swapping source and target coordinates gives the perpendicular
band. Both charts have their exact full sources and agree on
the entire common central square. Their planar images may
intersect elsewhere, as expected for the punctured-torus
immersion. See Hatcher p. 7, Hamilton 1976, p. 66 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- Two actual PL torus-band charts agree on their whole
overlap and retain the central coordinate square exactly.
No injectivity of their union is asserted. See Hatcher p. 7,
Hamilton p. 66 and M76 derivation 270. -/
theorem exists_crossing_torus_band_charts {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) (hcore : 6 * d ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d
    ∃ H V : OpenPartialHomeomorph (AddCircle (4 * L) × AddCircle (4 * L)) (ℝ × ℝ),
      H.source = univ ×ˢ arc ∧ V.source = arc ×ˢ univ ∧
      EqOn H V (H.source ∩ V.source) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        H ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        V ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ,
        let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
          (AddCircle.openPartialHomeomorphCoe (4 * L) b)
        (Q.trans H ∈ piecewiseAffineGroupoid (ℝ × ℝ)) ∧
          Q.trans V ∈ piecewiseAffineGroupoid (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d
  obtain ⟨H, hHS, _, hHcore, hHPL⟩ := exists_horizontal_torus_band hL hd hwidth hcore
  let S := (Homeomorph.prodComm (AddCircle (4 * L)) (AddCircle (4 * L))).toOpenPartialHomeomorph
  let W := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  let V := S.trans (H.trans W)
  have hVS : V.source = arc ×ˢ univ := by
    ext p
    change (p ∈ univ ∧ (p.2, p.1) ∈ H.source ∧ H (p.2, p.1) ∈ univ) ↔
      (p.1 ∈ arc ∧ p.2 ∈ univ)
    rw [hHS]
    simp only [mem_univ, mem_prod, true_and, and_true]
    rfl
  have hVval (p : AddCircle (4 * L) × AddCircle (4 * L)) : V p = (H p.swap).swap := rfl
  have hVcore (s : ℝ) (hs : s ∈ Ioo (-d) d) (t : ℝ) (ht : t ∈ Ioo (-d) d) :
      V ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t) := by
    rw [hVval]
    change (H ((t : AddCircle (4 * L)), (s : AddCircle (4 * L)))).swap = (s, t)
    rw [hHcore t ht s hs]
    rfl
  have hW : W ∈ piecewiseAffineGroupoid (ℝ × ℝ) := by
    let A := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    exact ⟨locallyPiecewiseAffineOn_affine A isOpen_univ,
      locallyPiecewiseAffineOn_affine A isOpen_univ⟩
  refine ⟨H, V, hHS, hVS, ?_, hHcore, hVcore, ?_⟩
  · intro p hp
    have hx : p.1 ∈ arc := by simpa only [hVS, mem_prod, mem_univ, and_true] using hp.2
    have hy : p.2 ∈ arc := by simpa only [hHS, mem_prod, mem_univ, true_and] using hp.1
    obtain ⟨s, hs, hsp⟩ := hx
    obtain ⟨t, ht, htp⟩ := hy
    have hpval : p = ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) :=
      Prod.ext hsp.symm htp.symm
    rw [hpval, hHcore s hs t ht, hVcore s hs t ht]
  · intro a b
    refine ⟨hHPL a b, ?_⟩
    let qa := AddCircle.openPartialHomeomorphCoe (4 * L) a
    let qb := AddCircle.openPartialHomeomorphCoe (4 * L) b
    have hswap : (qa.prod qb).trans S = W.trans (qb.prod qa) := by
      refine OpenPartialHomeomorph.ext ((qa.prod qb).trans S) (W.trans (qb.prod qa))
        (fun _ => rfl) (fun _ => rfl) ?_
      ext p
      change ((p.1 ∈ qa.source ∧ p.2 ∈ qb.source) ∧ (qa p.1, qb p.2) ∈ univ) ↔
        (p ∈ univ ∧ p.2 ∈ qb.source ∧ p.1 ∈ qa.source)
      simp only [mem_univ, true_and, and_comm]
    have hfactor : (qa.prod qb).trans V = W.trans (((qb.prod qa).trans H).trans W) := by
      calc
        (qa.prod qb).trans V = ((qa.prod qb).trans S).trans (H.trans W) :=
          (OpenPartialHomeomorph.trans_assoc _ _ _).symm
        _ = (W.trans (qb.prod qa)).trans (H.trans W) := by rw [hswap]
        _ = _ := by simp only [OpenPartialHomeomorph.trans_assoc]
    rw [hfactor]
    exact (piecewiseAffineGroupoid (ℝ × ℝ)).trans hW
      ((piecewiseAffineGroupoid (ℝ × ℝ)).trans (hHPL b a) hW)

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.TorusCrossingBandImmersion
section
set_option maxHeartbeats 1200000
/-!
# The actual PL immersion of two crossing torus bands

The two actual open band charts agree on their entire overlap.
Their pasted map is therefore a local homeomorphism on their
union and is locally PL in standard quotient coordinates.
The central square is retained exactly. See Hatcher p. 7,
Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- Agreeing open partial homeomorphisms paste to an actual
local homeomorphism on the union of their sources. Global
image injectivity is not required. See Hatcher p. 7 and
M76 derivation 270. -/
theorem exists_union_localHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e d : OpenPartialHomeomorph X Y) (heq : EqOn e d (e.source ∩ d.source)) :
    ∃ f : X → Y, IsLocalHomeomorphOn f (e.source ∪ d.source) ∧
      EqOn f e e.source ∧ EqOn f d d.source := by
  classical
  let f : X → Y := fun x => if x ∈ e.source then e x else d x
  have hfe : EqOn f e e.source := fun x hx => by simp only [f, if_pos hx]
  have hfd : EqOn f d d.source := by
    intro x hx
    by_cases hxe : x ∈ e.source
    · simpa only [f, if_pos hxe] using heq ⟨hxe, hx⟩
    · simp only [f, if_neg hxe]
  refine ⟨f, ?_, hfe, hfd⟩
  apply IsLocalHomeomorphOn.mk
  intro x hx
  rcases hx with hx | hx
  · exact ⟨e, hx, hfe⟩
  · exact ⟨d, hx, hfd⟩

end OpenPartialHomeomorph

namespace PLAnnularStrip

/-- The open neighborhood of the two coordinate circles
formed by the actual short quotient arcs. See Hatcher p. 7
and M76 derivation 270. -/
def crossingBandRegion (L d : ℝ) : Set (AddCircle (4 * L) × AddCircle (4 * L)) :=
  let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d
  (univ ×ˢ arc) ∪ (arc ×ˢ univ)

/-- The actual crossing-band neighborhood of the two-torus
has a PL local homeomorphism to the plane, fixing its central
square in literal quotient coordinates. This is the immersed
two-band stage; identifying a punctured torus with the band
neighborhood is a separate construction. See Hatcher p. 7,
Hamilton p. 66 and M76 derivation 270. -/
theorem exists_crossingBand_immersion {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) (hcore : 6 * d ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ f : (AddCircle (4 * L) × AddCircle (4 * L)) → ℝ × ℝ,
      IsLocalHomeomorphOn f (crossingBandRegion L d) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        f ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ,
        let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
          (AddCircle.openPartialHomeomorphCoe (4 * L) b)
        LocallyPiecewiseAffineOn (f ∘ Q) (Q.source ∩ Q ⁻¹' crossingBandRegion L d) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨H, V, hHS, hVS, hagree, hHcore, _, hPL⟩ :=
    exists_crossing_torus_band_charts hL hd hwidth hcore
  obtain ⟨f, hf, hfH, hfV⟩ := H.exists_union_localHomeomorph V hagree
  have hU : H.source ∪ V.source = crossingBandRegion L d := by
    rw [hHS, hVS]
    rfl
  refine ⟨f, hU ▸ hf, ?_, ?_⟩
  · intro s hs t ht
    have hx : ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) ∈ H.source := by
      rw [hHS]
      exact ⟨mem_univ _, ⟨t, ht, rfl⟩⟩
    exact (hfH hx).trans (hHcore s hs t ht)
  · intro a b
    let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
      (AddCircle.openPartialHomeomorphCoe (4 * L) b)
    let U := Q.source ∩ Q ⁻¹' crossingBandRegion L d
    have hUopen : IsOpen U :=
      Q.continuousOn_toFun.isOpen_inter_preimage Q.open_source
        (hU ▸ H.open_source.union V.open_source)
    have hHQ := (mem_piecewiseAffineGroupoid_iff (ℝ × ℝ) (Q.trans H)).mp (hPL a b).1 |>.1
    have hVQ := (mem_piecewiseAffineGroupoid_iff (ℝ × ℝ) (Q.trans V)).mp (hPL a b).2 |>.1
    apply LocallyPiecewiseAffineOn.locality
    intro x hx
    have hside : Q x ∈ H.source ∪ V.source := by
      rw [hU]
      exact hx.2
    rcases hside with hside | hside
    · refine ⟨(Q.trans H).source, ⟨hx.1, hside⟩, ?_⟩
      apply (hHQ.mono (hUopen.inter (Q.trans H).open_source) inter_subset_right).congr
      intro y hy
      exact (hfH hy.2.2).symm
    · refine ⟨(Q.trans V).source, ⟨hx.1, hside⟩, ?_⟩
      apply (hVQ.mono (hUopen.inter (Q.trans V).open_source) inter_subset_right).congr
      intro y hy
      exact (hfV hy.2.2).symm

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.SupportedChartHomeomorph
section
set_option maxHeartbeats 1200000
/-!
# Extending a compactly supported motion through a chart

A global homeomorphism fixed outside a compact subset of an
actual chart source extends by identity through that chart.
The chart source is preserved by injectivity; the conjugated
map and exterior identity then paste to a bijective local
homeomorphism. See M76 derivation 270, the supported rotation
stage in the Edwards reconstruction for Hamilton 1976, p. 66.
-/

set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

/-- A compactly supported global coordinate homeomorphism
extends through an actual chart. The exact conjugated value
is retained on the entire chart target, and the whole exterior
of the compact support image is fixed. Hausdorffness is used
to make that exterior open. See M76 derivation 270. -/
theorem exists_supported_chart_homeomorph {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    (Q : OpenPartialHomeomorph E X) (H : E ≃ₜ E)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ Q.source)
    (hfix : EqOn H id Kᶜ) :
    ∃ F : X ≃ₜ X,
      EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target ∧
      EqOn F id (Q '' K)ᶜ := by
  have hpres (G : E ≃ₜ E) (hG : EqOn G id Kᶜ) : MapsTo G Q.source Q.source := by
    intro x hx
    by_contra hn
    have hnotK : G x ∉ K := fun h => hn (hKS h)
    have he : G x = x := G.injective (hG hnotK)
    exact hn (he.symm ▸ hx)
  have hinvfix : EqOn H.symm id Kᶜ := by
    intro x hx
    change H.symm x = x
    apply H.injective
    rw [H.apply_symm_apply, show H x = x from hfix hx]
  let e := Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)
  have heS : e.source = Q.target := by
    ext z
    change (z ∈ Q.target ∧ Q.symm z ∈ univ ∧ H (Q.symm z) ∈ Q.source) ↔ z ∈ Q.target
    exact ⟨And.left, fun hz => ⟨hz, mem_univ _, hpres H hfix (Q.map_target hz)⟩⟩
  have heT : e.target = Q.target := by
    ext z
    change ((z ∈ Q.target ∧ Q.symm z ∈ univ) ∧ H.symm (Q.symm z) ∈ Q.source) ↔
      z ∈ Q.target
    exact ⟨fun hz => hz.1.1,
      fun hz => ⟨⟨hz, mem_univ _⟩, hpres H.symm hinvfix (Q.map_target hz)⟩⟩
  have hQK : IsCompact (Q '' K) :=
    hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)
  let O := (Q '' K)ᶜ
  let d := OpenPartialHomeomorph.ofSet O hQK.isClosed.isOpen_compl
  have hdS : d.source = O := rfl
  have hcover : e.source ∪ d.source = univ := by
    rw [heS, hdS]
    apply eq_univ_of_forall
    intro z
    by_cases hzQ : z ∈ Q.target
    · exact Or.inl hzQ
    · refine Or.inr ?_
      rintro ⟨x, hx, rfl⟩
      exact hzQ (Q.map_source (hKS hx))
  have heq : EqOn e d (e.source ∩ d.source) := by
    intro z hz
    have hzQ : z ∈ Q.target := heS ▸ hz.1
    have hxK : Q.symm z ∉ K := by
      intro hx
      exact hz.2 ⟨Q.symm z, hx, Q.right_inv hzQ⟩
    change Q (H (Q.symm z)) = z
    rw [hfix hxK]
    exact Q.right_inv hzQ
  obtain ⟨f, hf, hfe, hfd⟩ := e.exists_union_localHomeomorph d heq
  have hfglobal : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr (hcover ▸ hf)
  have hfout : EqOn f id Q.targetᶜ := by
    intro z hz
    apply hfd
    rintro ⟨x, hx, rfl⟩
    exact hz (Q.map_source (hKS hx))
  have hfin : MapsTo f Q.target Q.target := by
    intro z hz
    have hze : z ∈ e.source := heS.symm ▸ hz
    rw [hfe hze]
    exact heT ▸ e.map_source hze
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ Q.target
      · by_cases hy : y ∈ Q.target
        · have hxe : x ∈ e.source := heS.symm ▸ hx
          have hye : y ∈ e.source := heS.symm ▸ hy
          exact e.injOn hxe hye (by simpa only [hfe hxe, hfe hye] using hxy)
        · have hfy : f y = y := hfout hy
          exact (hy (hfy ▸ hxy ▸ hfin hx)).elim
      · by_cases hy : y ∈ Q.target
        · have hfx : f x = x := hfout hx
          exact (hx (hfx ▸ hxy.symm ▸ hfin hy)).elim
        · simpa only [hfout hx, hfout hy, id_eq] using hxy
    · intro y
      by_cases hy : y ∈ Q.target
      · have hyt : y ∈ e.target := heT.symm ▸ hy
        refine ⟨e.symm y, ?_⟩
        rw [hfe (e.map_target hyt)]
        exact e.right_inv hyt
      · exact ⟨y, hfout hy⟩
  refine ⟨hfglobal.toHomeomorphOfBijective hbij, ?_, ?_⟩
  · intro z hz
    exact hfe (heS.symm ▸ hz)
  · exact hfd

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.SupportedChartInverse
section
set_option maxHeartbeats 1200000
/-!
# Whole inverse formulas for an actual supported chart extension

The coordinate source is preserved by the inverse motion. The literal
chart-conjugated inverse and the entire exterior identity then follow
from injectivity of the actual ambient extension. See Hudson1969,
Lemma4.6, pp.97--99, and Dehn031, section2.
-/

set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

/-- The inverse of an actual supported chart extension has its complete
chart-target formula and fixes the whole exterior of the support image.
No totalized chart inverse is used outside its target.
See Dehn031, section2 and Hudson1969, Lemma4.6. -/
theorem supported_chart_symm_eqOn {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X]
    (Q : OpenPartialHomeomorph E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K : Set E} (hKS : K ⊆ Q.source) (hfix : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (hFout : EqOn F id (Q '' K)ᶜ) :
    EqOn F.symm (Q.symm.trans (H.symm.toOpenPartialHomeomorph.trans Q)) Q.target ∧
      EqOn F.symm id (Q '' K)ᶜ := by
  have hinvfix : EqOn H.symm id Kᶜ := by
    intro x hx
    apply H.injective
    change H (H.symm x) = H x
    rw [H.apply_symm_apply, hfix hx]
    rfl
  have hsource : MapsTo H.symm Q.source Q.source := by
    intro x hx
    by_contra hn
    have hnotK : H.symm x ∉ K := fun h => hn (hKS h)
    have he : H.symm x = x := H.symm.injective (hinvfix hnotK)
    exact hn (he.symm ▸ hx)
  constructor
  · intro y hy
    have hx : H.symm (Q.symm y) ∈ Q.source := hsource (Q.map_target hy)
    apply F.injective
    change F (F.symm y) = F (Q (H.symm (Q.symm y)))
    rw [F.apply_symm_apply, hFQ (Q.map_source hx)]
    change y = Q (H (Q.symm (Q (H.symm (Q.symm y)))))
    rw [Q.left_inv hx, H.apply_symm_apply, Q.right_inv hy]
  · intro y hy
    apply F.injective
    change F (F.symm y) = F y
    rw [F.apply_symm_apply, hFout hy]
    rfl

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.SupportedChartFamily
section
set_option maxHeartbeats 1200000
/-!
# Joint continuity of actual supported chart families

Extend each coordinate homeomorphism through the same actual chart.
The fixed open cover by the whole chart target and the support exterior
proves joint continuity of both directions. See Hudson1969, Lemma4.6,
pp.97--99, and Dehn031, section2.
-/

set_option autoImplicit false

open Set Topology

namespace OpenPartialHomeomorph

/-- A jointly continuous family of coordinate homeomorphisms supported
in one compact chart source extends to a jointly continuous family in
the original space. Both complete chart formulas and both exterior
identities are retained. See Dehn031, section2. -/
theorem exists_supported_chart_family {T E X : Type*}
    [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    (Q : OpenPartialHomeomorph E X) (H : T → E ≃ₜ E)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ Q.source)
    (hfix : ∀ t, EqOn (H t) id Kᶜ)
    (hH : Continuous (fun p : T × E => H p.1 p.2))
    (hHinv : Continuous (fun p : T × E => (H p.1).symm p.2)) :
    ∃ G : T → X ≃ₜ X,
      Continuous (fun p : T × X => G p.1 p.2) ∧
      Continuous (fun p : T × X => (G p.1).symm p.2) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' K)ᶜ) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' K)ᶜ) := by
  classical
  choose G hGQ hGout using fun t =>
    Q.exists_supported_chart_homeomorph (H t) hK hKS (hfix t)
  have hinverse (t : T) :=
    Q.supported_chart_symm_eqOn (H t) (G t) hKS (hfix t) (hGQ t) (hGout t)
  have hcompact : IsCompact (Q '' K) :=
    hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)
  have hjoint (A : T → E ≃ₜ E) (B : T → X ≃ₜ X)
      (hA : Continuous (fun p : T × E => A p.1 p.2))
      (hAfix : ∀ t, EqOn (A t) id Kᶜ)
      (hBQ : ∀ t, EqOn (B t)
        (Q.symm.trans ((A t).toOpenPartialHomeomorph.trans Q)) Q.target)
      (hBout : ∀ t, EqOn (B t) id (Q '' K)ᶜ) :
      Continuous (fun p : T × X => B p.1 p.2) := by
    have hsource (t : T) : MapsTo (A t) Q.source Q.source := by
      intro x hx
      by_contra hn
      have hnotK : A t x ∉ K := fun h => hn (hKS h)
      have he : A t x = x := (A t).injective (hAfix t hnotK)
      exact hn (he.symm ▸ hx)
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p.2 ∈ Q.target
    · have hinner : ContinuousAt (fun z : T × X => A z.1 (Q.symm z.2)) p :=
        hA.continuousAt.comp (continuous_fst.continuousAt.prodMk
          ((Q.continuousAt_symm hp).comp continuous_snd.continuousAt))
      have hcoord : ContinuousAt (fun z : T × X => Q (A z.1 (Q.symm z.2))) p :=
        ContinuousAt.comp (f := fun z : T × X => A z.1 (Q.symm z.2)) (x := p)
          (Q.continuousAt (hsource p.1 (Q.map_target hp))) hinner
      apply hcoord.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        (Q.open_target.mem_nhds hp)] with z hz
      exact hBQ z.1 hz
    · have hpout : p.2 ∈ (Q '' K)ᶜ := by
        rintro ⟨x, hx, hxp⟩
        exact hp (hxp ▸ Q.map_source (hKS hx))
      apply continuous_snd.continuousAt.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        (hcompact.isClosed.isOpen_compl.mem_nhds hpout)] with z hz
      exact hBout z.1 hz
  have hinvfix (t : T) : EqOn (H t).symm id Kᶜ := by
    intro x hx
    apply (H t).injective
    change H t ((H t).symm x) = H t x
    rw [(H t).apply_symm_apply, hfix t hx]
    rfl
  exact ⟨G, hjoint H G hH hfix hGQ hGout,
    hjoint (fun t => (H t).symm) (fun t => (G t).symm) hHinv hinvfix
      (fun t => (hinverse t).1) (fun t => (hinverse t).2),
    hGQ, hGout, fun t => (hinverse t).1, fun t => (hinverse t).2⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.PLCarrierChartMotion
section
set_option maxHeartbeats 1200000
/-!
# Transport the constructed carrier motion through one original chart

The actual finite carrier supplies compact support. The extended family
starts at the identity, fixes every protected point, and retains both
whole chart formulas and joint continuity. See Hudson1969, Lemma4.6,
pp.97--99, and Dehn031, section2.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

/-- Extend an actual constructed coordinate motion through a chart.
The full original protected carrier is fixed and both chart formulas
are retained for every time. See Dehn031, section2. -/
theorem exists_chart_motion {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : PLCarrierMotion J.space P ε)
    (Q : OpenPartialHomeomorph E X) (hJQ : J.space ⊆ Q.source)
    (hPQ : P ⊆ Q.source) :
    ∃ G : I → X ≃ₜ X,
      Continuous (fun p : I × X => G p.1 p.2) ∧
      Continuous (fun p : I × X => (G p.1).symm p.2) ∧
      (∀ y, G 0 y = y) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (Q '' P)) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H.map t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' J.space)ᶜ) := by
  have hfix (t : I) : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  obtain ⟨G, hG, hGinv, hGQ, hGout, hGinvQ, hGinvout⟩ :=
    Q.exists_supported_chart_family H.map (J.isCompact_space_of_finite hJ) hJQ
      hfix H.continuous_map H.continuous_symm
  refine ⟨G, hG, hGinv, ?_, hGQ, hGout, ?_, hGinvQ, hGinvout⟩
  · intro y
    by_cases hy : y ∈ Q.target
    · rw [hGQ 0 hy]
      change Q (H.map 0 (Q.symm y)) = y
      rw [H.zero, Q.right_inv hy]
    · apply hGout 0
      rintro ⟨x, hx, rfl⟩
      exact hy (Q.map_source (hJQ hx))
  · intro t y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hGQ t (Q.map_source (hPQ hx))]
    change Q (H.map t (Q.symm (Q x))) = Q x
    rw [Q.left_inv (hPQ hx), H.fixed_protected t x hx]

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.PLCarrierMotionRegularity
section
set_option maxHeartbeats 1200000
/-!
# Whole coordinate regularity of actual protected motions

The given carrier restriction and exterior identity imply PL regularity
of every slice on every finite polyhedron, and the inverse theorem gives
the same result for the inverse slice. The entire permitted support set
is preserved by injectivity. See Dehn030, section5.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C P : Set E} {ε : ℝ}

/-- Each actual slice is finite PL on its complete original carrier.
The representative from the subtype homeomorphism agrees there with
the ambient slice at every point. See Dehn030, section5. -/
theorem finitePiecewiseAffineOn_carrier
    (H : PLCarrierMotion C P ε) (t : I) :
    FinitePiecewiseAffineOn (H.map t : E → E) C := by
  obtain ⟨d, hd, hval⟩ := H.finitePL t
  obtain ⟨f, hf, hfval⟩ := hd
  apply hf.congr
  intro x hx
  exact (hfval ⟨x, hx⟩).symm.trans (hval ⟨x, hx⟩)

/-- An actual slice and its inverse are finite PL on every finite
polyhedron, even when that polyhedron is selected after the motion.
See Dehn030, section5 and the proved whole-region extension. -/
theorem finitePiecewiseAffineOn_finite_polyhedron [FiniteDimensional ℝ E]
    (H : PLCarrierMotion C P ε) (t : I)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    FinitePiecewiseAffineOn (H.map t : E → E) K.space ∧
      FinitePiecewiseAffineOn ((H.map t).symm : E → E) K.space := by
  have hglobal (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
      FinitePiecewiseAffineOn (H.map t : E → E) L.space :=
    (H.finitePiecewiseAffineOn_carrier t).homeomorph_on_finite_polyhedron_of_eq_id_off
      (fun x hx => H.outside t x (fun hi => hx (interior_subset hi))) L hL
  exact ⟨hglobal K hK,
    (H.map t).finitePiecewiseAffineOn_symm_of_forall_finite_polyhedron hglobal K hK⟩

/-- Every set containing the support carrier is preserved in both
directions by the actual motion. In particular this retains the whole
permitted open marked chart neighborhood. See Dehn030, section5. -/
theorem mem_superset_iff (H : PLCarrierMotion C P ε)
    {U : Set E} (hCU : C ⊆ U) (t : I) (x : E) :
    H.map t x ∈ U ↔ x ∈ U := by
  have hfixed (y : E) (hy : y ∉ U) : H.map t y = y :=
    H.outside t y (fun hi => hy (hCU (interior_subset hi)))
  constructor
  · intro hx
    by_contra hn
    exact hn ((hfixed x hn) ▸ hx)
  · intro hx
    by_contra hn
    have heq : H.map t (H.map t x) = H.map t x := hfixed _ hn
    have hpoint : H.map t x = x := (H.map t).injective heq
    exact hn (hpoint.symm ▸ hx)

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.PLCarrierMotionLocal
section
set_option maxHeartbeats 1200000
/-!
# Whole local PL regularity of every actual motion slice

Finite formulas on every finite polyhedron supply an actual finite
neighborhood at each ambient point. The proved inverse criterion puts
the entire homeomorphism in the original PL groupoid. See Hudson1969,
Lemma4.6, pp.97--99, and Dehn031, section3.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

/-- Every slice of the constructed motion belongs to the PL groupoid
on the whole coordinate space. The finite neighborhood is constructed
at each point, including points of the support frontier.
See Dehn031, section3. -/
theorem slice_mem_piecewiseAffineGroupoid {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C P : Set E} {ε : ℝ} (H : PLCarrierMotion C P ε) (t : I) :
    (H.map t).toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E := by
  apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed
      (E := E) isCompact_singleton isOpen_univ (subset_univ {x})
  obtain ⟨L, hL, hLs, hLaff⟩ :=
    (H.finitePiecewiseAffineOn_finite_polyhedron t K hK).1
  refine ⟨L, hL, ?_, subset_univ _, hLaff⟩
  rw [hLs]
  exact hxK (mem_singleton x)

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.SupportedChartPLTransition
section
set_option maxHeartbeats 1200000
/-!
# PL coordinates for a supported chart extension

The actual chart-conjugated formula and exterior identity
give two open source patches for every coordinate transition.
Composition and locality retain the full source, including
points on the support frontier. See M76 derivation 270,
supported rotation descent for Hamilton 1976, p. 66.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- A supported chart extension has PL coordinates whenever
the three required original chart transitions and the actual
coordinate motion are PL. The entire transition source is
retained. See M76 derivation 270. -/
theorem supported_chart_transition_mem_piecewiseAffineGroupoid
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    (Q A B : OpenPartialHomeomorph E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ Q.source)
    (hHfix : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (hFout : EqOn F id (Q '' K)ᶜ)
    (hHPL : H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E)
    (hAQ : A.trans Q.symm ∈ piecewiseAffineGroupoid E)
    (hBQ : B.trans Q.symm ∈ piecewiseAffineGroupoid E)
    (hAB : A.trans B.symm ∈ piecewiseAffineGroupoid E) :
    A.trans (F.toOpenPartialHomeomorph.trans B.symm) ∈ piecewiseAffineGroupoid E := by
  let T := A.trans (F.toOpenPartialHomeomorph.trans B.symm)
  let D := A.trans Q.symm
  let C := Q.trans B.symm
  let G := D.trans (H.toOpenPartialHomeomorph.trans C)
  let O := (Q '' K)ᶜ
  have hHS : MapsTo H Q.source Q.source := by
    intro x hx
    by_contra hn
    have hnotK : H x ∉ K := fun h => hn (hKS h)
    have he : H x = x := H.injective (hHfix hnotK)
    exact hn (he.symm ▸ hx)
  have hO : IsOpen O :=
    (hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)).isClosed.isOpen_compl
  have hCPL : C ∈ piecewiseAffineGroupoid E :=
    (piecewiseAffineGroupoid E).symm hBQ
  have hGPL : LocallyPiecewiseAffineOn G G.source :=
    (mem_piecewiseAffineGroupoid_iff E G).mp
      ((piecewiseAffineGroupoid E).trans hAQ
        ((piecewiseAffineGroupoid E).trans hHPL hCPL)) |>.1
  have hABPL := (mem_piecewiseAffineGroupoid_iff E (A.trans B.symm)).mp hAB |>.1
  apply (mem_piecewiseAffineGroupoid_iff_forward T).mpr
  apply LocallyPiecewiseAffineOn.locality
  intro x hx
  by_cases hxQ : A x ∈ Q.target
  · refine ⟨D.source, ⟨hx.1, hxQ⟩, ?_⟩
    have hsub : T.source ∩ D.source ⊆ G.source := by
      intro y hy
      refine ⟨hy.2, mem_univ _, hHS (Q.map_target hy.2.2), ?_⟩
      have hval : F (A y) = Q (H (Q.symm (A y))) := hFQ hy.2.2
      change Q (H (Q.symm (A y))) ∈ B.target
      rw [← hval]
      exact hy.1.2.2
    apply (hGPL.mono (T.open_source.inter D.open_source) hsub).congr
    intro y hy
    change B.symm (Q (H (Q.symm (A y)))) = B.symm (F (A y))
    exact congrArg B.symm (hFQ hy.2.2).symm
  · have hxO : A x ∈ O := by
      rintro ⟨y, hy, he⟩
      exact hxQ (he ▸ Q.map_source (hKS hy))
    let W := A.source ∩ A ⁻¹' O
    have hW : IsOpen W := A.continuousOn_toFun.isOpen_inter_preimage A.open_source hO
    refine ⟨W, ⟨hx.1, hxO⟩, ?_⟩
    have hsub : T.source ∩ W ⊆ (A.trans B.symm).source := by
      intro y hy
      refine ⟨hy.1.1, ?_⟩
      have hval : F (A y) = A y := hFout hy.2.2
      change A y ∈ B.target
      rw [← hval]
      exact hy.1.2.2
    apply (hABPL.mono (T.open_source.inter hW) hsub).congr
    intro y hy
    change B.symm (A y) = B.symm (F (A y))
    exact congrArg B.symm (hFout hy.2.2).symm

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.PLCarrierChartTransitions
section
set_option maxHeartbeats 1200000
/-!
# Whole original PL transitions of a transported carrier motion

Each slice and inverse slice use the original atlas and the actual
chart extension. The complete transition sources are retained.
See Hudson1969, Lemma4.6, pp.97--99, and Dehn031, section3.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

/-- Every original coordinate transition of the extended slice and
its inverse is PL on its whole source. This includes support-boundary
points and uses the actual extension formulas. See Dehn031, section3. -/
theorem chart_transitions {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : PLCarrierMotion J.space P ε)
    (Q : OpenPartialHomeomorph E X) (hJQ : J.space ⊆ Q.source)
    (e : ι → OpenPartialHomeomorph X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hQ : ∀ i, (e i).symm.trans Q.symm ∈ piecewiseAffineGroupoid E)
    (t : I) (F : X ≃ₜ X)
    (hFQ : EqOn F (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target)
    (hFout : EqOn F id (Q '' J.space)ᶜ) :
    (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      piecewiseAffineGroupoid E) ∧
    (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      piecewiseAffineGroupoid E) := by
  have hfix : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  have hinvfix : EqOn (H.map t).symm id J.spaceᶜ := by
    intro x hx
    apply (H.map t).injective
    change H.map t ((H.map t).symm x) = H.map t x
    rw [(H.map t).apply_symm_apply, hfix hx]
    rfl
  have hHPL := H.slice_mem_piecewiseAffineGroupoid t
  have hHinvPL : (H.map t).symm.toOpenPartialHomeomorph ∈
      piecewiseAffineGroupoid E := (piecewiseAffineGroupoid E).symm hHPL
  have hinv := Q.supported_chart_symm_eqOn (H.map t) F hJQ hfix hFQ hFout
  constructor
  · intro i j
    exact Q.supported_chart_transition_mem_piecewiseAffineGroupoid
      (e i).symm (e j).symm (H.map t) F (J.isCompact_space_of_finite hJ) hJQ
      hfix hFQ hFout hHPL (hQ i) (hQ j) (he i j)
  · intro i j
    exact Q.supported_chart_transition_mem_piecewiseAffineGroupoid
      (e i).symm (e j).symm (H.map t).symm F.symm
      (J.isCompact_space_of_finite hJ) hJQ hinvfix hinv.1 hinv.2 hHinvPL
      (hQ i) (hQ j) (he i j)

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.ExtendByIdentity
section
set_option maxHeartbeats 1200000
/-!
# Extending a supported local homeomorphism

A self-homeomorphism of an open subset that fixes the complement of a closed
subset contained in it extends to the ambient space by the identity. This
justifies the topological extension step in Hamilton 1976, pp. 68--69.
See M76 derivation 04. It does not construct a straightening or an isotopy.
-/

set_option autoImplicit false

open Set

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {U K : Set X}

/-- The inverse fixes every point fixed by a local homeomorphism, as used in
the extension argument of M76 derivation 04. -/
theorem symm_eqOn_compl (e : U ≃ₜ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) :
    ∀ x : U, (x : X) ∉ K → e.symm x = x := by
  intro x hx
  apply e.injective
  rw [e.apply_symm_apply, he x hx]

private theorem continuous_extendDomain (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) :
    letI := Classical.propDecidable
    Continuous (Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U) : X → X) := by
  classical
  let f : X → X := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
  have hfU : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    ext x
    exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl U) x.property
  have hfK : EqOn f id Kᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · simpa [f, Equiv.Perm.extendDomain_apply_subtype _ _ hxU] using
        congrArg Subtype.val (he ⟨x, hxU⟩ hx)
    · simp [f, Equiv.Perm.extendDomain_apply_not_subtype _ _ hxU]
  have hcover : U ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  have hf := hfU.union_of_isOpen (continuous_id.continuousOn.congr hfK) hU hK.isOpen_compl
  rw [hcover] at hf
  exact continuousOn_univ.mp hf

/-- Extend a homeomorphism by the identity outside its open domain, assuming
it fixes the complement of a closed subset contained in the domain.
See Hamilton 1976, pp. 68--69, and M76 derivation 04. -/
noncomputable def extendByIdentity (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) : X ≃ₜ X := by
  classical
  exact
    { toEquiv := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
      continuous_toFun := continuous_extendDomain e hU hK hKU he
      continuous_invFun := continuous_extendDomain e.symm hU hK hKU (e.symm_eqOn_compl he) }

/-- The ambient extension agrees with the local homeomorphism on its domain.
See M76 derivation 04. -/
theorem extendByIdentity_apply_mem (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∈ U) :
    e.extendByIdentity hU hK hKU he x = (e ⟨x, hx⟩ : X) := by
  classical
  exact Equiv.Perm.extendDomain_apply_subtype _ _ hx

/-- Extending the domain introduces no moved points outside the specified
closed subset. See Hamilton p. 69 and M76 derivation 04. -/
theorem extendByIdentity_apply_of_notMem (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∉ K) :
    e.extendByIdentity hU hK hKU he x = x := by
  classical
  by_cases hxU : x ∈ U
  · rw [e.extendByIdentity_apply_mem hU hK hKU he hxU]
    exact congrArg Subtype.val (he ⟨x, hxU⟩ hx)
  · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxU

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Handles.HamiltonPLAtlasCorrection
section
set_option maxHeartbeats 1200000
/-!
# Supported correction of an incoming chart

A self-homeomorphism of an overlap, supported in a closed subset
of that overlap, extends by the identity and preserves both open
regions. Precomposing the incoming chart keeps its exact source
and target. See Hamilton 1976, Theorem 2.1, p. 69 and
M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Function.Injective

variable {X : Type*} {f : X → X}

/-- An injective map fixing the complement of a set preserves
that set exactly. A moved point cannot map to a fixed exterior
point. See Hamilton p. 69 and M76 derivation 258. -/
theorem preimage_eq_self_of_eqOn_compl (hf : Injective f) {U : Set X}
    (hfix : EqOn f id Uᶜ) : f ⁻¹' U = U := by
  ext x
  change f x ∈ U ↔ x ∈ U
  by_cases hx : x ∈ U
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_contra hfx
    have heq : f x = x := hf (hfix hfx)
    exact hfx (heq.symm ▸ hx)
  · rw [hfix hx]
    rfl

end Function.Injective

namespace OpenPartialHomeomorph

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- Extending the actual supported overlap correction gives
an ambient map preserving the old region and the incoming
chart source. The corrected chart agrees literally with the
local correction on the overlap and with the old chart off
the support. No PL straightening is asserted here.
See Hamilton p. 69 and M76 derivation 258. -/
theorem exists_supported_overlap_chart_correction
    (c : OpenPartialHomeomorph M E) {U K : Set M}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U ∩ c.source)
    (h : (U ∩ c.source : Set M) ≃ₜ (U ∩ c.source : Set M))
    (hfix : ∀ x : (U ∩ c.source : Set M), (x : M) ∉ K → h x = x) :
    ∃ H : M ≃ₜ M,
      (∀ x : (U ∩ c.source : Set M), H x = (h x : M)) ∧
      EqOn (H : M → M) id Kᶜ ∧ H ⁻¹' U = U ∧
      (H.transOpenPartialHomeomorph c).source = c.source ∧
      (H.transOpenPartialHomeomorph c).target = c.target ∧
      (∀ x : (U ∩ c.source : Set M),
        H.transOpenPartialHomeomorph c x = c (h x)) ∧
      EqOn (H.transOpenPartialHomeomorph c : M → E) c Kᶜ := by
  let H := h.extendByIdentity (hU.inter c.open_source) hK hKU hfix
  have hlocal (x : (U ∩ c.source : Set M)) : H x = (h x : M) :=
    h.extendByIdentity_apply_mem (hU.inter c.open_source) hK hKU hfix x.property
  have hfixed : EqOn (H : M → M) id Kᶜ := fun _ hx =>
    h.extendByIdentity_apply_of_notMem (hU.inter c.open_source) hK hKU hfix hx
  have hpresU : H ⁻¹' U = U := H.injective.preimage_eq_self_of_eqOn_compl
    (fun _ hx => hfixed (fun hxK => hx (hKU hxK).1))
  have hpresV : H ⁻¹' c.source = c.source := H.injective.preimage_eq_self_of_eqOn_compl
    (fun _ hx => hfixed (fun hxK => hx (hKU hxK).2))
  refine ⟨H, hlocal, hfixed, hpresU, hpresV, rfl, ?_, ?_⟩
  · intro x
    change c (H x) = c (h x)
    rw [hlocal]
  · intro x hx
    change c (H x) = c x
    rw [hfixed hx]
    rfl

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.SupportedChartRegion
section
set_option maxHeartbeats 1200000
/-!
# Entire original region and boundary mark under a chart motion

The whole chart-source model determines preservation of the original
region. Homeomorphism transport then preserves its entire frontier.
An ambient open representative retains the complete relatively open
boundary mark. See Hudson1969, Lemma4.6, and Dehn031, section4.
-/

set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

/-- A supported chart extension preserves the whole original region
when the coordinate motion preserves its complete local model.
No chart equation is used outside its source. See Dehn031, section4. -/
theorem supported_chart_preimage_region {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X]
    (Q : OpenPartialHomeomorph E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K B : Set E} {R : Set X} (hKQ : K ⊆ Q.source)
    (hfix : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (hFout : EqOn F id (Q '' K)ᶜ)
    (hmodel : ∀ z ∈ Q.source, Q z ∈ R ↔ z ∈ B)
    (hB : ∀ z, H z ∈ B ↔ z ∈ B) : F ⁻¹' R = R := by
  have hsource : MapsTo H Q.source Q.source := by
    intro x hx
    by_contra hn
    have hnotK : H x ∉ K := fun h => hn (hKQ h)
    have he : H x = x := H.injective (hfix hnotK)
    exact hn (he.symm ▸ hx)
  ext y
  change F y ∈ R ↔ y ∈ R
  by_cases hy : y ∈ Q.target
  · rw [hFQ hy]
    change Q (H (Q.symm y)) ∈ R ↔ y ∈ R
    rw [hmodel _ (hsource (Q.map_target hy)), hB]
    simpa only [Q.right_inv hy] using (hmodel _ (Q.map_target hy)).symm
  · have hout : y ∉ Q '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hy (Q.map_source (hKQ hz))
    rw [hFout hout]
    rfl

end OpenPartialHomeomorph

namespace Homeomorph

/-- The whole frontier and its entire boundary mark are preserved by
an actual region-preserving homeomorphism supported in the mark's
ambient representative. The representative need not itself be open
for this conclusion. See Dehn031, section4. -/
theorem preimage_frontier_mark_of_supported {X : Type*} [TopologicalSpace X]
    (F : X ≃ₜ X) {R C W : Set X} (hR : F ⁻¹' R = R)
    (hfix : EqOn F id Cᶜ) (hCW : C ⊆ W) :
    F ⁻¹' frontier R = frontier R ∧
      F ⁻¹' (frontier R ∩ W) = frontier R ∩ W := by
  have hfront : F ⁻¹' frontier R = frontier R := by
    rw [F.preimage_frontier, hR]
  have hW : F ⁻¹' W = W := F.injective.preimage_eq_self_of_eqOn_compl
    (fun _ hx => hfix (fun h => hx (hCW h)))
  exact ⟨hfront, by rw [preimage_inter, hfront, hW]⟩

end Homeomorph

namespace Topology

/-- A relatively open subset of the full original frontier has an
actual ambient open representative with an exact whole-set equation.
See Dehn031, section4. -/
theorem exists_open_frontier_mark {X : Type*} [TopologicalSpace X]
    {R F : Set X} (hF : F ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F)) :
    ∃ W : Set X, IsOpen W ∧ F = frontier R ∩ W := by
  obtain ⟨W, hW, heq⟩ := isOpen_induced_iff.mp hopen
  refine ⟨W, hW, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hF hx, ?_⟩
    have hm : (⟨x, hF hx⟩ : frontier R) ∈ (Subtype.val : frontier R → X) ⁻¹' F := hx
    rw [← heq] at hm
    exact hm
  · rintro ⟨hxR, hxW⟩
    have hm : (⟨x, hxR⟩ : frontier R) ∈ (Subtype.val : frontier R → X) ⁻¹' W := hxW
    rw [heq] at hm
    exact hm

end Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.InteriorCarrierBoundaryFix
section
set_option maxHeartbeats 1200000
/-!
# Whole boundary fixation for the actual interior half-carrier

A motion supported in the interior of a carrier contained in a
closed affine halfspace fixes every point of its zero plane. Its
injectivity also preserves the entire halfspace. This is the exact
interior-phase consequence of the constructed half-box in Dehn032,
section6, following Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

/-- The entire original affine boundary is fixed by a carrier
motion in the closed halfspace, including plane points outside
the finite carrier. The whole halfspace is preserved at every time.
See Dehn032, section6. -/
theorem preserves_halfspace_and_fixes_plane
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C P : Set E} {ε : ℝ}
    (H : PLCarrierMotion C P ε) (ell : E →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) (hC : C ⊆ {x | 0 ≤ ell x}) :
    (∀ t : I, (H.map t) ⁻¹' {x | 0 ≤ ell x} = {x | 0 ≤ ell x}) ∧
      ∀ t : I, EqOn (H.map t) id {x | ell x = 0} := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  constructor
  · intro t
    apply (H.map t).injective.preimage_eq_self_of_eqOn_compl
    intro x hx
    exact H.outside t x (fun hi => hx (hC (interior_subset hi)))
  · intro t x hx
    apply H.outside t x
    intro hi
    have hhalf : x ∈ interior {z | 0 ≤ ell z} := interior_mono hC hi
    have hpositive : ell x ∈ interior (Ici (0 : ℝ)) :=
      hopen.interior_preimage_subset_preimage_interior hhalf
    rw [interior_Ici] at hpositive
    change 0 < ell x at hpositive
    change ell x = 0 at hx
    rw [hx] at hpositive
    exact lt_irrefl _ hpositive

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.PLCarrierInteriorChartMotion
section
set_option maxHeartbeats 1200000
/-!
# The actual interior-phase motion fixes the whole original boundary

Transport the constructed full interior carrier or closed half-carrier
motion through its original region chart. In the halfspace case the
complete affine zero plane is fixed. In both cases every point of the
whole old frontier, and hence every marked subset, stays fixed.
See Hudson1969, Lemma4.6, and Dehn032, section6.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

/-- Construct the actual original-chart interior motion with its
entire frontier fixed pointwise. The support need not lie in an open
representative of the boundary mark. Both complete PL transition
families and original region/mark equations are retained.
See Dehn032, section6. -/
theorem exists_interior_chart_motion {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : PLCarrierMotion J.space P ε)
    (Q : OpenPartialHomeomorph E X) (hJQ : J.space ⊆ Q.source)
    (hPQ : P ⊆ Q.source) (e : ι → OpenPartialHomeomorph X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hQ : ∀ i, (e i).symm.trans Q.symm ∈ piecewiseAffineGroupoid E)
    {R F : Set X} (hF : F ⊆ frontier R)
    (hmodel : Q.target ⊆ interior R ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        J.space ⊆ {x | 0 ≤ ell x} ∧
        ∀ z ∈ Q.source, Q z ∈ R ↔ 0 ≤ ell z) :
    ∃ G : I → X ≃ₜ X,
      Continuous (fun p : I × X => G p.1 p.2) ∧
      Continuous (fun p : I × X => (G p.1).symm p.2) ∧
      (∀ y, G 0 y = y) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (Q '' P)) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H.map t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (frontier R)) ∧
      (∀ t, (G t) ⁻¹' R = R ∧ (G t) ⁻¹' F = F) ∧
      (∀ t i j, (e i).symm.trans ((G t).toOpenPartialHomeomorph.trans (e j)) ∈
        piecewiseAffineGroupoid E) ∧
      (∀ t i j, (e i).symm.trans ((G t).symm.toOpenPartialHomeomorph.trans (e j)) ∈
        piecewiseAffineGroupoid E) := by
  obtain ⟨G, hG, hGinv, hzero, hGQ, hGout, hprotected, hGinvQ, hGinvout⟩ :=
    exists_chart_motion J hJ H Q hJQ hPQ
  have hfix (t : I) : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  have hregion : ∀ t, (G t) ⁻¹' R = R := by
    intro t
    rcases hmodel with hinside | ⟨ell, hell, hhalf, hQR⟩
    · apply Q.supported_chart_preimage_region (H.map t) (G t) hJQ (hfix t)
        (hGQ t) (hGout t) (B := univ)
      · intro z hz
        exact iff_of_true (interior_subset (hinside (Q.map_source hz))) (mem_univ z)
      · exact fun _ => iff_of_true (mem_univ _) (mem_univ _)
    · have hhalfmap := (H.preserves_halfspace_and_fixes_plane ell hell hhalf).1 t
      exact Q.supported_chart_preimage_region (H.map t) (G t) hJQ (hfix t)
        (hGQ t) (hGout t) hQR (fun z => Set.ext_iff.mp hhalfmap z)
  have hfront : ∀ t, EqOn (G t) id (frontier R) := by
    intro t y hy
    by_cases hyQ : y ∈ Q.target
    · rcases hmodel with hinside | ⟨ell, hell, hhalf, hQR⟩
      · exact False.elim (hy.2 (hinside hyQ))
      · have hforward : ∀ x ∈ Q.target, x ∈ R ↔ 0 ≤ ell (Q.symm x) := by
          intro x hx
          simpa only [Q.right_inv hx] using hQR (Q.symm x) (Q.map_target hx)
        have hboundary := Q.symm.isImage_frontier_of_affine_nonneg ell hell hforward
        have hzeroell : ell (Q.symm y) = 0 := (hboundary.apply_mem_iff hyQ).mpr hy
        have hfixed : H.map t (Q.symm y) = Q.symm y :=
          (H.preserves_halfspace_and_fixes_plane ell hell hhalf).2 t hzeroell
        rw [hGQ t hyQ]
        change Q (H.map t (Q.symm y)) = y
        rw [hfixed, Q.right_inv hyQ]
    · apply hGout t
      rintro ⟨z, hz, rfl⟩
      exact hyQ (Q.map_source (hJQ hz))
  have hmark (t : I) : (G t) ⁻¹' F = F := by
    have hfixed : EqOn (G t) id F := fun _ hx => hfront t (hF hx)
    ext y
    constructor
    · intro hy
      change G t y ∈ F at hy
      have hyfix : G t y = y := (G t).injective (hfixed hy)
      exact hyfix ▸ hy
    · intro hy
      change G t y ∈ F
      have hyfix : G t y = y := hfixed hy
      rw [hyfix]
      exact hy
  have htrans (t : I) := chart_transitions J hJ H Q hJQ e he hQ t (G t)
    (hGQ t) (hGout t)
  exact ⟨G, hG, hGinv, hzero, hGQ, hGout, hprotected, hGinvQ, hGinvout,
    hfront, fun t => ⟨hregion t, hmark t⟩, fun t => (htrans t).1, fun t => (htrans t).2⟩

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.NestedFiniteCoordinateCubes
section
set_option maxHeartbeats 1200000
/-!
# Actual nested finite coordinate cubes

Affine images of the literal unit cube give finite closed support
carriers. Three radii inside the original open coordinate domain
separate the initial face neighborhood, retained neighborhood and
whole ambient support box. See Hudson1969, Lemma4.6, and Dehn032,
section3. Boundary motion uses this full ambient support carrier.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped Pointwise

namespace Geometry.SimplicialComplex

/-- A closed cube in finite real coordinates has an actual finite
triangulation at any center and nonnegative radius.
See Dehn032, section3. -/
theorem exists_finite_coordinate_closedBall
    {ι : Type*} [Fintype ι] (z : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ J : SimplicialComplex ℝ (ι → ℝ),
      J.faces.Finite ∧ J.space = closedBall z r := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := ι)
  let A : (ι → ℝ) →ᴬ[ℝ] (ι → ℝ) :=
    ContinuousAffineMap.const ℝ (ι → ℝ) z + r • ContinuousAffineMap.id ℝ (ι → ℝ)
  obtain ⟨J, hJ, hJs, _⟩ := (K.affineOnFaces_affine A).exists_finite_triangulation_image hK
  refine ⟨J, hJ, hJs.trans ?_⟩
  rw [hKs]
  have himage : A '' closedBall (0 : ι → ℝ) 1 =
      (fun y => z + y) '' ((fun y : ι → ℝ => r • y) '' closedBall 0 1) := by
    rw [image_image]
    rfl
  rw [himage]
  change z +ᵥ r • closedBall (0 : ι → ℝ) 1 = closedBall z r
  exact affinity_unitClosedBall hr z

/-- Inside an actual open coordinate neighborhood choose a finite
closed support cube and two smaller open cubes with the complete
closure margins required by the face induction. The support is the
full ambient cube, including in boundary charts. See Dehn032, section3. -/
theorem exists_nested_finite_coordinate_cubes
    {ι : Type*} [Fintype ι] {O : Set (ι → ℝ)} (hO : IsOpen O)
    {z : ι → ℝ} (hz : z ∈ O) :
    ∃ (r : ℝ) (J : SimplicialComplex ℝ (ι → ℝ)),
      0 < r ∧ J.faces.Finite ∧ J.space = closedBall z (3 * r) ∧
      J.space ⊆ O ∧ closure (ball z r) ⊆ ball z (2 * r) ∧
      closure (ball z (2 * r)) ⊆ interior J.space := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z hz
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have h3r : 0 ≤ 3 * r := by positivity
  obtain ⟨J, hJ, hJs⟩ := exists_finite_coordinate_closedBall z h3r
  have hclosure (s : ℝ) : closure (ball z s) ⊆ closedBall z s :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  refine ⟨r, J, hr, hJ, hJs, ?_, ?_, ?_⟩
  · rw [hJs]
    intro y hy
    apply hball
    exact (mem_closedBall.mp hy).trans_lt (by dsimp [r]; linarith)
  · intro y hy
    exact (mem_closedBall.mp (hclosure r hy)).trans_lt (by linarith)
  · rw [hJs]
    intro y hy
    apply ball_subset_interior_closedBall
    exact (mem_closedBall.mp (hclosure (2 * r) hy)).trans_lt (by linarith)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.Mathlib.NormalizedEdgeCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Ambient affine coordinates normalized on an entire edge

The explicit span map retains the original parameter on the whole line.
A complementary plane is constructed internally. See Prime031, section2,
reconstructing the coordinate step of Kneser1929, p.254.
-/

set_option autoImplicit false

open Module

namespace ContinuousAffineEquiv

/-- Distinct endpoints in dimension three construct ambient coordinates
which agree with their line map for every real parameter. No transverse
plane or coordinate-system supplier is assumed. See Prime031, section2. -/
theorem exists_normalized_edge_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (p q : E) (hpq : p ≠ q) :
    ∃ F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      ∀ t : ℝ, F ((0, 0), t) = AffineMap.lineMap p q t := by
  classical
  have hv : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  let Q : Submodule ℝ E := ℝ ∙ (q - p)
  let eQ : ℝ ≃ₗ[ℝ] Q := LinearEquiv.toSpanNonzeroSingleton ℝ E (q - p) hv
  have hQ : finrank ℝ Q = 1 := by simpa using eQ.symm.finrank_eq
  obtain ⟨P, hQP⟩ := Q.exists_isCompl
  let L := P.prodEquivOfIsCompl Q hQP.symm
  have hP : finrank ℝ P = 2 := by
    have hd := L.finrank_eq
    rw [finrank_prod, hQ, hdim] at hd
    omega
  let eP : (ℝ × ℝ) ≃ₗ[ℝ] P := LinearEquiv.ofFinrankEq _ _ (by
    simp [finrank_prod, hP])
  let e := (eP.prodCongr eQ).trans L
  have he (t : ℝ) : e ((0, 0), t) = t • (q - p) := by
    change (↑(eP 0) : E) + ↑(eQ t) = _
    simp only [map_zero, Submodule.coe_zero, zero_add]
    rfl
  let F := e.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ E p)
  have hF (z : (ℝ × ℝ) × ℝ) : F z = e z + p := add_comm _ _
  exact ⟨F, fun t => by rw [hF, he, AffineMap.lineMap_apply_module']⟩

end ContinuousAffineEquiv
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Products.WholeEdgePrism
section
set_option maxHeartbeats 1200000
/-!
# One whole prism containing all contacts with an original edge

Closedness and endpoint avoidance leave two empty caps. Compactness of
the entire intervening axis gives one transverse width. See Prime030,
sections1--2, reconstructing Kneser1929 p254's position step.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76

/-- The whole longitudinal prism used for one original edge. Prime030. -/
def originalEdgePrism (l u r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc (-r) r ×ˢ Icc (-r) r) ×ˢ Icc l u

private theorem exists_axis_prism_in_open {l u : ℝ}
    {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (haxis : ∀ t ∈ Icc l u, ((0, 0), t) ∈ U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, originalEdgePrism l u r ⊆ U := by
  let C := originalEdgePrism l u 1
  let B := C \ U
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hB : IsCompact B := hC.inter_right hU.isClosed_compl
  let w (z : (ℝ × ℝ) × ℝ) : ℝ := max |z.1.1| |z.1.2|
  have hw : Continuous w :=
    (continuous_fst.fst.abs).max continuous_fst.snd.abs
  have hpos (z : (ℝ × ℝ) × ℝ) (hz : z ∈ B) : 0 < w z := by
    by_contra hn
    have hzle : max |z.1.1| |z.1.2| ≤ 0 := le_of_not_gt hn
    have hx : z.1.1 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hzle)
    have hy : z.1.2 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hzle)
    have he : z = ((0, 0), z.2) := Prod.ext (Prod.ext hx hy) rfl
    apply hz.2
    rw [he]
    exact haxis z.2 hz.1.2
  obtain ⟨m, hm, hbound⟩ := hB.exists_forall_le' hw.continuousOn hpos
  obtain ⟨r, hr, hrsmall⟩ := exists_between (lt_min zero_lt_one hm)
  have hr1 : r < 1 := hrsmall.trans_le (min_le_left _ _)
  have hrm : r < m := hrsmall.trans_le (min_le_right _ _)
  have hinterval : Icc (-r) r ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨(neg_le_neg hr1.le).trans hx.1, hx.2.trans hr1.le⟩
  refine ⟨r, ⟨hr, hr1⟩, ?_⟩
  intro z hz
  have hzC : z ∈ C := ⟨⟨hinterval hz.1.1, hinterval hz.1.2⟩, hz.2⟩
  have hwr : w z ≤ r := max_le (abs_le.mpr hz.1.1) (abs_le.mpr hz.1.2)
  by_contra hnot
  exact (not_le_of_gt hrm) ((hbound z ⟨hzC, hnot⟩).trans hwr)

/-- One constructed prism contains every contact with the entire original
axis segment, misses the closed surface on both full caps, and has the
exact two axis frontier points. No contact-finiteness or tube supplier
is assumed. See Prime030, sections1--2. -/
theorem exists_whole_original_edge_prism
    {S U : Set ((ℝ × ℝ) × ℝ)} (hS : IsClosed S) (hU : IsOpen U)
    (hzero : ((0, 0), (0 : ℝ)) ∉ S) (hone : ((0, 0), (1 : ℝ)) ∉ S)
    (haxis : ∀ t ∈ Ioo (0 : ℝ) 1, ((0, 0), t) ∈ U) :
    ∃ l u r : ℝ, 0 < l ∧ l < u ∧ u < 1 ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      originalEdgePrism l u r ⊆ U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ((0, 0), t) ∈ S → t ∈ Ioo l u) ∧
      Disjoint (originalEdgePrism l u r ∩ {z | z.2 = l ∨ z.2 = u}) S ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ((0, 0), t) ∈ S →
        ((0, 0), t) ∈ interior (originalEdgePrism l u r)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ((0, 0), t) ∈ frontier (originalEdgePrism l u r) ↔ t = l ∨ t = u := by
  have hc : Continuous (fun t : ℝ => (((0 : ℝ), (0 : ℝ)), t)) :=
    continuous_const.prodMk continuous_id
  have hO : IsOpen ((fun t : ℝ => (((0 : ℝ), (0 : ℝ)), t)) ⁻¹' Sᶜ) :=
    hS.isOpen_compl.preimage hc
  obtain ⟨d0, hd0, hball0⟩ := Metric.isOpen_iff.mp hO 0 hzero
  obtain ⟨d1, hd1, hball1⟩ := Metric.isOpen_iff.mp hO 1 hone
  obtain ⟨l, hl, hlsmall⟩ :=
    exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (lt_min hd0 hd1))
  have hlq : l < 1 / 4 := hlsmall.trans_le (min_le_left _ _)
  have hld0 : l < d0 :=
    hlsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hld1 : l < d1 :=
    hlsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let u : ℝ := 1 - l
  have hlu : l < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hl1 : l < 1 := hlq.trans (by norm_num)
  have hu0 : 0 < u := hl.trans hlu
  have hcontacts (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (htS : ((0, 0), t) ∈ S) : t ∈ Ioo l u := by
    constructor
    · by_contra hn
      have htball : t ∈ Metric.ball 0 d0 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact (le_of_not_gt hn).trans_lt hld0
      exact hball0 htball htS
    · by_contra hn
      have htball : t ∈ Metric.ball 1 d1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have htge : u ≤ t := le_of_not_gt hn
        dsimp [u] at htge
        linarith
      exact hball1 htball htS
  have hlS : ((0, 0), l) ∉ S :=
    fun h => (lt_irrefl l) (hcontacts l ⟨hl.le, hl1.le⟩ h).1
  have huS : ((0, 0), u) ∉ S :=
    fun h => (lt_irrefl u) (hcontacts u ⟨hu0.le, hu1.le⟩ h).2
  let W := U \ (S ∩ {z : (ℝ × ℝ) × ℝ | z.2 = l ∨ z.2 = u})
  have hbad : IsClosed (S ∩ {z : (ℝ × ℝ) × ℝ | z.2 = l ∨ z.2 = u}) :=
    hS.inter ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  have hW : IsOpen W := hU.sdiff hbad
  have hcore (t : ℝ) (ht : t ∈ Icc l u) : ((0, 0), t) ∈ W := by
    refine ⟨haxis t ⟨hl.trans_le ht.1, ht.2.trans_lt hu1⟩, ?_⟩
    rintro ⟨htS, ht | ht⟩
    · exact hlS (ht ▸ htS)
    · exact huS (ht ▸ htS)
  obtain ⟨r, hr, hJW⟩ := exists_axis_prism_in_open hW hcore
  have hJclosed : IsClosed (originalEdgePrism l u r) :=
    (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
  have hinterior (t : ℝ) :
      ((0, 0), t) ∈ interior (originalEdgePrism l u r) ↔ t ∈ Ioo l u := by
    simp only [originalEdgePrism, interior_prod_eq, interior_Icc, mem_prod,
      mem_Ioo, neg_lt_zero, hr.1, and_self, true_and]
  have hmem (t : ℝ) :
      ((0, 0), t) ∈ originalEdgePrism l u r ↔ t ∈ Icc l u := by
    simp only [originalEdgePrism, mem_prod, mem_Icc, neg_nonpos.mpr hr.1.le, hr.1.le,
      and_self, true_and]
  refine ⟨l, u, r, hl, hlu, hu1, hr, fun z hz => (hJW hz).1,
    hcontacts, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun z hz hzS => (hJW hz.1).2 ⟨hzS, hz.2⟩
  · intro t ht htS
    exact (hinterior t).mpr (hcontacts t ht htS)
  · intro t _
    rw [hJclosed.frontier_eq, mem_sdiff, hmem, hinterior]
    simp only [mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨hlt, htu⟩, hnot⟩
      by_cases htl : t = l
      · exact Or.inl htl
      · exact Or.inr (le_antisymm htu (le_of_not_gt (fun h =>
          hnot ⟨lt_of_le_of_ne hlt (Ne.symm htl), h⟩)))
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, hlu.le⟩, by simp⟩
      · exact ⟨⟨hlu.le, le_rfl⟩, by simp⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.Mathlib.FiniteBaseIntervalProducts
section
set_option maxHeartbeats 1200000
/-!
# Entire finite-base interval products

The actual finite base and closed interval construct a finite
triangulation of their whole product. See Hudson1969 pp.12--19
and rigidity055, section2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The entire finite base times a nondegenerate closed interval
has an actual finite triangulation, including both full ends.
See Hudson1969 pp.12--19 and rigidity055, section2. -/
theorem exists_finite_interval_product (L : SimplicialComplex ℝ E)
    (hL : L.faces.Finite) {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ (E × ℝ),
      K.faces.Finite ∧ K.space = L.space ×ˢ Icc a b := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_Icc hab
  obtain ⟨K, hK, hKs, _⟩ := L.exists_finite_triangulation_prod J hL hJ
  exact ⟨K, hK, hKs.trans (congrArg (fun t => L.space ×ˢ t) hJI)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.OriginalChartEdgePrism
section
set_option maxHeartbeats 1200000
/-!
# A finite whole-edge prism in the unchanged original chart

The globally closed representative agrees with the actual inverse chart
on its entire target. Normalized coordinates and finite interval products
then construct the whole original carrier. See Prime031, sections3--4,
reconstructing Kneser1929, p.254. No chart-image closedness is assumed.
-/

set_option autoImplicit false

open Set Geometry Module

namespace PoincareMT.M76

private theorem exists_finite_original_edge_prism {l u r : ℝ}
    (hlu : l < u) (hr : 0 < r) :
    ∃ K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ),
      K.faces.Finite ∧ K.space = originalEdgePrism l u r := by
  have hrr : -r < r := neg_lt_self hr
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hIs, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_Icc hrr
  obtain ⟨L, hL, hLs⟩ := I.exists_finite_interval_product hI hrr
  obtain ⟨K, hK, hKs⟩ := L.exists_finite_interval_product hL hlu
  exact ⟨K, hK, by simpa only [hLs, hIs, originalEdgePrism] using hKs⟩

/-- The actual chart and closed sphere set construct one finite convex
prism containing every original-edge contact in its ambient interior.
Both entire caps avoid the sphere, and the whole axis frontier is exact.
No coordinate, closed-image, finite-carrier or contact supplier is assumed.
See Prime031, sections2--4. -/
theorem exists_original_chart_edge_prism
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    (hdim : finrank ℝ E = 3) (B : OpenPartialHomeomorph X E)
    {S U : Set X} (hS : IsClosed S) (hU : IsOpen U)
    (p q : E) (hpq : p ≠ q)
    (htarget : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ B.target)
    (hpS : B.symm p ∉ S) (hqS : B.symm q ∉ S)
    (haxis : ∀ t ∈ Ioo (0 : ℝ) 1, B.symm (AffineMap.lineMap p q t) ∈ U) :
    ∃ (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (l u r : ℝ)
      (J : SimplicialComplex ℝ E),
      (∀ t : ℝ, F ((0, 0), t) = AffineMap.lineMap p q t) ∧
      0 < l ∧ l < u ∧ u < 1 ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      J.faces.Finite ∧ J.space = F '' originalEdgePrism l u r ∧
      Convex ℝ J.space ∧ J.space ⊆ B.target ∧ B.symm '' J.space ⊆ U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, B.symm (AffineMap.lineMap p q t) ∈ S →
        t ∈ Ioo l u ∧ AffineMap.lineMap p q t ∈ interior J.space) ∧
      (∀ z ∈ originalEdgePrism l u r, z.2 = l ∨ z.2 = u →
        B.symm (F z) ∉ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap p q t ∈ frontier J.space ↔ t = l ∨ t = u) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap p q t ∈ frontier J.space →
          B.symm (AffineMap.lineMap p q t) ∉ S := by
  obtain ⟨F, hF⟩ := ContinuousAffineEquiv.exists_normalized_edge_coordinates hdim p q hpq
  obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.mp B.symm.continuousOn S hS
  have hCiff {x : E} (hx : x ∈ B.target) : x ∈ C ↔ B.symm x ∈ S := by
    constructor
    · intro h
      exact (hCe.symm.subset ⟨h, hx⟩).1
    · intro h
      exact (hCe.subset ⟨h, hx⟩).1
  let Z := F ⁻¹' C
  let W := F ⁻¹' (B.target ∩ B.symm ⁻¹' U)
  have hZ : IsClosed Z := hC.preimage F.continuous
  have hW : IsOpen W := (B.isOpen_inter_preimage_symm hU).preimage F.continuous
  have hzero : ((0, 0), (0 : ℝ)) ∉ Z := by
    intro h
    have hc : B.symm (AffineMap.lineMap p q (0 : ℝ)) ∈ S :=
      (hCiff (htarget 0 (by simp))).mp (by simpa only [Z, mem_preimage, hF] using h)
    exact hpS (by simpa using hc)
  have hone : ((0, 0), (1 : ℝ)) ∉ Z := by
    intro h
    have hc : B.symm (AffineMap.lineMap p q (1 : ℝ)) ∈ S :=
      (hCiff (htarget 1 (by simp))).mp (by simpa only [Z, mem_preimage, hF] using h)
    exact hqS (by simpa using hc)
  have hWa (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ((0, 0), t) ∈ W := by
    change F ((0, 0), t) ∈ B.target ∩ B.symm ⁻¹' U
    rw [hF]
    exact ⟨htarget t ⟨ht.1.le, ht.2.le⟩, haxis t ht⟩
  obtain ⟨l, u, r, hl, hlu, hu, hr, hKW, hcontacts, hcaps, hint, hfront⟩ :=
    exists_whole_original_edge_prism hZ hW hzero hone hWa
  obtain ⟨K, hK, hKs⟩ := exists_finite_original_edge_prism hlu hr.1
  obtain ⟨J, hJ, hJs, _⟩ :=
    (K.affineOnFaces_affine F.toContinuousAffineMap).exists_finite_triangulation_image hK
  have hwhole : J.space = F '' originalEdgePrism l u r := by
    change J.space = F '' K.space at hJs
    simpa only [hKs] using hJs
  have hconv : Convex ℝ (originalEdgePrism l u r) :=
    ((convex_Icc (-r) r).prod (convex_Icc (-r) r)).prod (convex_Icc l u)
  have hJB : J.space ⊆ B.target := by
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := hwhole.subset hx
    exact (hKW hz).1
  have himageFront : F '' frontier (originalEdgePrism l u r) =
      frontier (F '' originalEdgePrism l u r) := F.toHomeomorph.image_frontier _
  have himageInt : F '' interior (originalEdgePrism l u r) =
      interior (F '' originalEdgePrism l u r) := F.toHomeomorph.image_interior _
  have hJfront (z : (ℝ × ℝ) × ℝ) :
      F z ∈ frontier J.space ↔ z ∈ frontier (originalEdgePrism l u r) := by
    rw [hwhole, ← himageFront]
    exact F.injective.mem_set_image
  have hlineZ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (htS : B.symm (AffineMap.lineMap p q t) ∈ S) : ((0, 0), t) ∈ Z := by
    change F ((0, 0), t) ∈ C
    rw [hF]
    exact (hCiff (htarget t ht)).mpr htS
  refine ⟨F, l, u, r, J, hF, hl, hlu, hu, hr, hJ, hwhole, ?_, hJB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwhole]
    exact Convex.affine_image F.toAffineEquiv.toAffineMap hconv
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hwhole.subset hy
    exact (hKW hz).2
  · intro t ht htS
    have hz := hlineZ t ht htS
    refine ⟨hcontacts t ht hz, ?_⟩
    rw [hwhole, ← himageInt, ← hF t]
    exact mem_image_of_mem F (hint t ht hz)
  · intro z hz hcap hzS
    apply disjoint_left.mp hcaps ⟨hz, hcap⟩
    exact (hCiff (hKW hz).1).mpr hzS
  · intro t ht
    rw [← hF t, hJfront]
    exact hfront t ht
  · intro t ht htfront htS
    have hlt := hcontacts t ht (hlineZ t ht htS)
    have hb : t = l ∨ t = u :=
      (hfront t ht).mp ((hJfront ((0, 0), t)).mp (by simpa only [hF] using htfront))
    rcases hb with rfl | rfl
    · exact (lt_irrefl _) hlt.1
    · exact (lt_irrefl _) hlt.2

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryStep
section
set_option maxHeartbeats 1200000
/-!
# Original protected branch operation inside double-arc surgery

The original embedded upper disk constructs its two-sheet chart. A finite
prism and a whole protected collar are then constructed in that chart,
before the parameter-compatible refinement and sign margin. The actual
motion is transported to only the chosen upper branch. The complete old
preimage, opposite branch and original marked rim are retained.

This is the interior regularization operation in Dehn039 sections2--4.
The ordinary boundary case, complete selected tube, the two resolution
words, component decrease and geometric descent remain separate parts of
the actual surgery construction; none is a premise or a conclusion here.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

private theorem exists_original_centered_prism
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (Q : OpenPartialHomeomorph X V3) (hzero : (0 : V3) ∈ Q.target) :
    ∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ Convex ℝ J.space ∧
      J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space := by
  obtain ⟨a, T, ha, _, hTs, hTQ, _, _⟩ :=
    SimplicialComplex.exists_nested_finite_coordinate_cubes Q.open_target hzero
  let p : V3 := fun _ => -a
  let q : V3 := fun _ => a
  have hp : p ∈ closedBall (0 : V3) (3 * a) := by
    simp only [mem_closedBall, dist_zero_right, p, pi_norm_const, Real.norm_eq_abs, abs_neg]
    rw [abs_of_pos ha]
    linarith
  have hq : q ∈ closedBall (0 : V3) (3 * a) := by
    simpa only [p, q, mem_closedBall, dist_zero_right, pi_norm_const,
      Real.norm_eq_abs, abs_neg] using hp
  have hline (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap p q v ∈ Q.target := by
    apply hTQ
    rw [hTs]
    exact (convex_closedBall (0 : V3) (3 * a)).segment_subset hp hq
      (lineMap_mem_segment ℝ p q hv)
  have hpq : p ≠ q := by
    intro h
    have he := congrFun h (0 : Fin 3)
    change -a = a at he
    linarith
  have hp0 : p ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 3)
    change -a = 0 at he
    linarith
  have hq0 : q ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 3)
    change a = 0 at he
    exact ha.ne' he
  have hpQ : p ∈ Q.target := by simpa using hline 0 (by simp)
  have hqQ : q ∈ Q.target := by simpa using hline 1 (by simp)
  have hnotp : Q.symm p ∉ ({Q.symm 0} : Set X) :=
    fun h => hp0 (Q.symm.injOn hpQ hzero h)
  have hnotq : Q.symm q ∉ ({Q.symm 0} : Set X) :=
    fun h => hq0 (Q.symm.injOn hqQ hzero h)
  obtain ⟨_, _, _, _, J, _, _, _, _, _, hJ, _, hcv, hJQ, _, hcontact, _, _, _⟩ :=
    PoincareMT.M76.exists_original_chart_edge_prism (by simp) Q
      isClosed_singleton Q.open_source p q hpq hline hnotp hnotq
      (fun v hv => Q.map_target (hline v ⟨hv.1.le, hv.2.le⟩))
  have hmid : AffineMap.lineMap p q (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    change (1 - (1 / 2 : ℝ)) * (-a) + (1 / 2 : ℝ) * a = 0
    ring
  refine ⟨J, hJ, hcv, hJQ, ?_⟩
  have h := (hcontact (1 / 2) (by norm_num) (by rw [hmid]; rfl)).2
  simpa only [hmid] using h

private theorem exists_finite_branch_collar
    (J P : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (hzero : (0 : V3) ∈ interior J.space) :
    ∃ (ρ : ℝ) (P₀ : SimplicialComplex ℝ V3), 0 < ρ ∧
      ball (0 : V3) ρ ⊆ interior J.space ∧
      closedBall (0 : V3) ρ ⊆ interior J.space ∧ P₀.faces.Finite ∧
      P₀.space = P.space \ ball (0 : V3) ρ ∧
      P.space ∩ frontier J.space ⊆ P₀.space := by
  classical
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hzero
  let ρ := r₀ / 2
  have hρ : 0 < ρ := half_pos hr₀
  have hclosed : closedBall (0 : V3) ρ ⊆ interior J.space :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  have hball : ball (0 : V3) ρ ⊆ interior J.space := ball_subset_closedBall.trans hclosed
  let A (i : Fin 3 × Bool) : V3 →ᵃ[ℝ] ℝ :=
    if i.2 then AffineMap.const ℝ V3 ρ - (LinearMap.proj i.1).toAffineMap
    else AffineMap.const ℝ V3 ρ + (LinearMap.proj i.1).toAffineMap
  choose L hL hLs using fun i : Fin 3 × Bool =>
    P.exists_finite_triangulation_inter_halfspaces hP {A i}
  obtain ⟨P₀, hP₀, hP₀s, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion L hL
  have hspace : P₀.space = P.space \ ball (0 : V3) ρ := by
    rw [hP₀s]
    ext x
    simp only [mem_iUnion, hLs, mem_inter_iff, mem_ofPred_eq,
      Finset.mem_singleton, forall_eq, mem_sdiff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨i, b⟩, hxP, hxA⟩
      refine ⟨hxP, fun hxnorm => ?_⟩
      have hi := (pi_norm_lt_iff hρ).mp hxnorm i
      rw [Real.norm_eq_abs, abs_lt] at hi
      cases b with
      | false =>
        have hxa : ρ + x i ≤ 0 := by
          simpa only [A, Bool.false_eq_true, if_false, AffineMap.coe_add, Pi.add_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
      | true =>
        have hxa : ρ - x i ≤ 0 := by
          simpa only [A, if_true, AffineMap.coe_sub, Pi.sub_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
    · rintro ⟨hxP, hxnorm⟩
      have hn : ¬ ∀ i : Fin 3, ‖x i‖ < ρ :=
        fun h => hxnorm ((pi_norm_lt_iff hρ).mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hi' : ¬ (-ρ < x i ∧ x i < ρ) := by
        simpa only [Real.norm_eq_abs, abs_lt] using hi
      by_cases hn : x i ≤ -ρ
      · refine ⟨(i, false), hxP, ?_⟩
        change ρ + x i ≤ 0
        linarith
      · refine ⟨(i, true), hxP, ?_⟩
        change ρ - x i ≤ 0
        have hp : ρ ≤ x i := le_of_not_gt (fun h => hi' ⟨lt_of_not_ge hn, h⟩)
        linarith
  refine ⟨ρ, P₀, hρ, hball, hclosed, hP₀, hspace, ?_⟩
  intro x hx
  rw [hspace]
  exact ⟨hx.1, fun h => hx.2.2 (hball h)⟩

private theorem whole_two_branch_chart_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (w : TwoBranchWindow p) (Q : OpenPartialHomeomorph Y V3)
    (hQw : Q.source ⊆ w.target) {A : Set V3} (hA : A ⊆ Q.target) :
    p ⁻¹' (Q.symm '' A) = (w.left.trans Q).symm '' A ∪
      (w.right.trans Q).symm '' A := by
  have hinverse (B : OpenPartialHomeomorph X Y) (hB : (B : X → Y) = p)
      (htarget : B.target = w.target) (z : V3) (hz : z ∈ A) :
      (B.trans Q).symm z ∈ B.source ∧
        p ((B.trans Q).symm z) = Q.symm z := by
    have hzQ := Q.map_target (hA hz)
    have hzB : Q.symm z ∈ B.target := htarget.symm.subset (hQw hzQ)
    refine ⟨B.map_target hzB, ?_⟩
    change p (B.symm (Q.symm z)) = Q.symm z
    exact (congrFun hB _).symm.trans (B.right_inv hzB)
  ext x
  constructor
  · rintro ⟨z, hz, heq⟩
    have hxw : p x ∈ w.target := heq ▸ hQw (Q.map_target (hA hz))
    have hx : x ∈ w.left.source ∪ w.right.source := w.whole_preimage.subset hxw
    have hside (B : OpenPartialHomeomorph X Y) (hB : (B : X → Y) = p)
        (hxB : x ∈ B.source) : x ∈ (B.trans Q).symm '' A := by
      refine ⟨z, hz, ?_⟩
      change B.symm (Q.symm z) = x
      rw [heq, ← congrFun hB x]
      exact B.left_inv hxB
    exact hx.elim (fun h => Or.inl (hside w.left w.left_eq h))
      (fun h => Or.inr (hside w.right w.right_eq h))
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, hz, (hinverse w.left w.left_eq w.left_target z hz).2.symm⟩
    · exact ⟨z, hz, (hinverse w.right w.right_eq w.right_target z hz).2.symm⟩

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

open Classical in
/-- Construct the original protected interior-branch operation used
inside double-arc surgery. The chart, compact prism, collar, refinement,
margin and actual upper motion are all constructed from the old marked
disk and selected interior double pair. The whole old support preimage
and unchanged opposite branch are exact. This operation alone does not
assert ordinary crossings, the selected tube or component decrease.
See Dehn039 sections2--4 and the concrete old-link calculation. -/
theorem Step.exists_original_protected_branch_operation_with_closed_support
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (a b : D) (hab : a ≠ b) (haint : (a : V2) ∉ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (old.map a)) ∈ W) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
      (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
      (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ W ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          (c (Q y)).2 = 0) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      closedBall (0 : V3) ρ ⊆ interior J.space ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = (w.right.trans Q) '' (old.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧ P₀.space = P.space \ ball (0 : V3) ρ ∧
      old.map b ∈ (w.right.trans Q).source ∧ (0 : V3) ∈ P.space ∧
      FinitePiecewiseAffineOn q P.space ∧ InjOn q P.space ∧
      (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
      R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧ K.space = P.space ∧
      K.AffineOnFaces q ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
      L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
      (∀ v ∈ K.vertices, v ∈ interior J.space →
        ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
          T.HasSimplicialEdges ∧ T.boundary ℝ = (K.link v).space) ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
        R₀.AffineOnFaces (H.map 1) ∧
        (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
          (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
          ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
        (∀ v ∈ K.vertices,
          (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
        (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
          face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
          affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
              (convexHull ℝ (other : Set V3))) ∧
        ∃ Kamb Knew : SimplicialComplex ℝ V3,
          Kamb.faces.Finite ∧ Kamb.space = J.space ∧ Knew ≤ Kamb ∧
          Knew.space = H.map 1 '' P.space ∧ K₀ ≤ Knew ∧
          Knew.AffineOnFaces (q ∘ (H.map 1).symm) ∧
          InjOn (q ∘ (H.map 1).symm) Knew.space ∧
          (∀ v ∈ K.vertices,
            (Knew.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
            (Knew.closedStar (H.map 1 v)).space = H.map 1 '' (K.closedStar v).space) ∧
          (∀ v ∈ K.vertices, v ∈ interior J.space →
            ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
              T.HasSimplicialEdges ∧ T.boundary ℝ = (Knew.link (H.map 1 v)).space) ∧
        ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (new : StageMarkedDisk t R Fmark base Jgroup),
          Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
          Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' P₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid V3) ∧
          (∀ x, new.map x = G 1 (old.map x)) ∧ new.rim = old.rim ∧
          HEq new.basepath old.basepath ∧
          (∀ x : Rim, new.map x = old.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
            (first : Z.space ≃ₜ E.space),
            Z.faces.Finite ∧ E.faces.Finite ∧
            Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
              step.projection (step.inclusion (new.map z.1)) =
                step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
            E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
              step.projection (step.inclusion (new.map x)) =
                step.projection (step.inclusion (new.map y))} ∧
            first.IsFinitePL ∧ first.symm.IsFinitePL ∧
            ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  let p := step.projection ∘ step.inclusion
  have hp : Continuous p := step.projection.continuous.comp step.inclusion.continuous
  have hregions : t.projection ⁻¹' R = p ⁻¹' (s.projection ⁻¹' R) :=
    step.region_preimage R
  have hay : p (old.map a) ∈ interior (s.projection ⁻¹' R) := by
    have haR : p (old.map a) ∈ s.projection ⁻¹' R :=
      hregions.subset (old.inside a.property)
    by_contra hn
    have hf : p (old.map a) ∈ frontier (s.projection ⁻¹' R) := ⟨subset_closure haR, hn⟩
    have hu : old.map a ∈ frontier (t.projection ⁻¹' R) :=
      (step.frontier_preimage R).symm.subset hf
    exact haint ((old.whole_boundary_iff a).mp hu)
  obtain ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, hQPL, hbranches, _, hmodel, _, hclip⟩ :=
    step.exists_original_double_branch_chart he old.piecewiseAffine old.embedding
      old.inside old.whole_boundary_iff a b hab hpair
      (hW.inter isOpen_interior) ⟨haW, hay⟩
  have hQinside : Q.source ⊆ W ∩ interior (s.projection ⁻¹' R) := fun _ hx => (hQW hx).1
  have hQw : Q.source ⊆ w.target := fun _ hx => (hQW hx).2
  have hplane : ∀ y ∈ Q.source,
      y ∈ p '' (old.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0 := by
    rcases hmodel with ⟨_, hplane⟩ | ⟨_, hfront, _⟩
    · exact hplane
    · have hf : p (old.map a) ∈ frontier (s.projection ⁻¹' R) :=
        (hfront _ haQ).mpr (by rw [hQzero, map_zero]; rfl)
      exact (hf.2 hay).elim
  have hzeroQ : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  obtain ⟨J, hJ, hcv, hJQ, hzeroJ⟩ := exists_original_centered_prism Q hzeroQ
  obtain ⟨P, q₀, hP, hPs, hq₀, hq₀i, hq₀D, hright, _, hparameter⟩ :=
    hclip J hJ hJQ
  obtain ⟨ρ, P₀, hρ, hball, hclosed, hP₀, hP₀s, hfront⟩ :=
    exists_finite_branch_collar J P hP hzeroJ
  have hP₀P : P₀.space ⊆ P.space := hP₀s.subset.trans sdiff_subset
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  let q : V3 → ℝ × ℝ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ∘ q₀
  have hq : FinitePiecewiseAffineOn q P.space :=
    (locallyPiecewiseAffineOn_affine
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
        isOpen_univ).comp_finitePiecewiseAffineOn hq₀ (mapsTo_univ _ _)
  have hqi : InjOn q P.space := fun x hx y hy h =>
    hq₀i hx hy ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).injective h)
  let B := w.right.trans Q
  have hBQ : B.target = Q.target := by
    apply inter_eq_left.mpr
    intro z hz
    exact w.right_target.symm.subset (hQw (Q.map_target hz))
  have hJB : J.space ⊆ B.target := fun z hz => hBQ.symm.subset (hJQ hz)
  have hBmaps : MapsTo p B.source Q.source := by
    intro x hx
    have heq : w.right x = p x := congrFun w.right_eq x
    exact (congrArg (fun y => y ∈ Q.source) heq).mp hx.2
  have hbB : old.map b ∈ B.source := by
    refine ⟨hb, ?_⟩
    have heq : w.right (old.map b) = p (old.map b) := congrFun w.right_eq (old.map b)
    apply (congrArg (fun y => y ∈ Q.source) heq).mpr
    change step.projection (step.inclusion (old.map b)) ∈ Q.source
    rw [← hpair]
    exact haQ
  have hzeroP : (0 : V3) ∈ P.space := by
    rw [hPs]
    refine ⟨⟨old.map b, ⟨mem_image_of_mem old.map b.property, hbB⟩, ?_⟩,
      interior_subset hzeroJ⟩
    change Q (w.right (old.map b)) = 0
    rw [congrFun w.right_eq (old.map b)]
    change Q (step.projection (step.inclusion (old.map b))) = 0
    rw [← hpair]
    exact hQzero
  have hBinside : B.source ⊆ interior (t.projection ⁻¹' R) := by
    intro x hx
    have h := preimage_interior_subset_interior_preimage hp ((hQinside (hBmaps hx)).2)
    exact interior_mono hregions.symm.subset h
  have hqint (z : V3) (hz : z ∈ P.space) (hzJ : z ∈ interior J.space) :
      q z ∈ interior (q '' P.space) := by
    have hzD := hq₀D hz
    have hn : q₀ z ∉ Rim := fun hr =>
      ((old.whole_boundary_iff ⟨q₀ z, hzD⟩).mpr hr).2 (hBinside (hright z hz).1)
    have hint : q₀ z ∈ interior D := by
      apply ball_subset_interior_closedBall
      apply mem_ball.mpr
      by_contra hlt
      exact hn (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzD) (le_of_not_gt hlt)))
    let A := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toHomeomorph
    change A (q₀ z) ∈ interior ((A ∘ q₀) '' P.space)
    have himage : A '' (q₀ '' P.space) = (A ∘ q₀) '' P.space := image_image A q₀ P.space
    exact interior_mono himage.subset
      ((A.image_interior _).subset (mem_image_of_mem A (hparameter z hz hzJ hint)))
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hell : ell ≠ 0 := by
    intro h
    have hv : ell (c.symm ((0, 0), 1)) = 1 := by
      change (c (c.symm ((0, 0), 1))).2 = 1
      rw [c.apply_symm_apply]
    rw [h, zero_apply] at hv
    exact zero_ne_one hv
  obtain ⟨R₀, K, K₀, L, hR₀, hR₀J, hKR, hKs, hqK, hK₀K, hK₀s, _,
      hL, hLs, hlinks, δ, hδ, hmargin, hmotions⟩ :=
    exists_parameterized_protected_branch_repair J P P₀ hJ hP hP₀ hcv hP₀P hPJ
      hfront q hq hqi ell hell
  have hFup : t.projection ⁻¹' Fmark ⊆ frontier (t.projection ⁻¹' R) := by
    rw [t.frontier_region R]
    exact preimage_mono hF
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQinside, hQw, hQPL, hbranches, hplane,
    hJ, hcv, hJQ, hzeroJ, hρ, hball, hclosed, hP, hP₀, hPs, hP₀s, hbB, hzeroP, hq, hqi, hqint,
    hR₀, hR₀J, hKR, hKs, hqK, hK₀K, hK₀s, hL, hLs,
    fun v hv hi => hlinks v hv (hqint v (hKs.subset (K.vertices_subset_space hv)) hi),
    whole_two_branch_chart_preimage w Q hQw hJQ, hδ, hmargin, ?_⟩
  intro ε hε
  obtain ⟨H, hHaff, hsign, hzero, hfaces, hposition,
    Kamb, Knew, hKamb, hKambs, hKnew, hKnews, hK₀new,
    hnewparam, hnewparami, hnewstars, hnewlinks⟩ := hmotions ε hε
  obtain ⟨G, hG, hGinv, hGzero, hGB, hGout, hGprotected, _, _, hGfront,
      hGregion, hGPL, _⟩ :=
    H.exists_interior_chart_motion J hJ B.symm hJB (hP₀P.trans (hPJ.trans hJB))
      t.charts t.compatible (fun k => (hbranches k).2) hFup (Or.inl hBinside)
  have hformula (u : I) : EqOn (G u) (B.symm ∘ H.map u ∘ B) B.source := hGB u
  have hGleft (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply hGout u
    rintro ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp w.disjoint hx (B.map_target (hJB hz)).1
  obtain ⟨_, _, hnewPL, hnewi, hnewR, hnewproper, _, _⟩ :=
    t.exists_moved_marked_disk G hG hGzero (hGPL 1)
      (fun u => (hGregion u).1) (fun u => (hGregion u).2)
      old.piecewiseAffine old.embedding old.inside old.whole_boundary_iff
      old.rim old.boundary_values old.basepath Jgroup old.outside
  have hrimfix (x : Rim) : G 1 (old.map x) = old.map x := by
    apply hGfront 1
    exact (old.whole_boundary_iff ⟨x, sphere_subset_closedBall x.property⟩).mpr x.property
  let new : StageMarkedDisk t R Fmark base Jgroup := {
    map := G 1 ∘ old.map
    rim := old.rim
    piecewiseAffine := hnewPL
    embedding := hnewi
    inside := hnewR
    boundary_values := fun x => by
      change t.projection (G 1 (old.map x)) = (old.rim x : M)
      rw [hrimfix x, old.boundary_values x]
    whole_boundary_iff := hnewproper
    basepath := old.basepath
    outside := old.outside }
  have hsource (u : I) (x : t.Carrier) : G u x ∈ B.source ↔ x ∈ B.source := by
    have hout (y : t.Carrier) (hy : y ∉ B.source) : G u y = y := by
      apply hGout u
      rintro ⟨z, hz, rfl⟩
      exact hy (B.map_target (hJB hz))
    constructor
    · intro hx
      by_contra hn
      exact hn (hout x hn ▸ hx)
    · intro hx
      by_contra hn
      have hfix := hout (G u x) hn
      have heq : G u x = x := (G u).injective hfix
      exact hn (heq.symm ▸ hx)
  have hcoord (u : I) (x : t.Carrier) (hx : x ∈ B.source) :
      B (G u x) = H.map u (B x) := by
    rw [hformula u hx]
    change B (B.symm (H.map u (B x))) = H.map u (B x)
    apply B.right_inv
    by_cases hz : B x ∈ J.space
    · exact hJB ((H.carrier u).subset (mem_image_of_mem (H.map u) hz))
    · rw [H.outside u (B x) (fun h => hz (interior_subset h))]
      exact B.map_source hx
  have hJiff (u : I) (z : V3) : H.map u z ∈ J.space ↔ z ∈ J.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (H.carrier u).symm.subset hz
      exact (H.map u).injective heq ▸ hy
    · intro hz
      exact (H.carrier u).subset (mem_image_of_mem (H.map u) hz)
  have himage : B '' (new.map '' D ∩ B.source) ∩ J.space = H.map 1 '' P.space := by
    apply Subset.antisymm
    · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyB⟩, hyz⟩, hzJ⟩
      have hxy' : G 1 (old.map x) = y := hxy
      have hxB : old.map x ∈ B.source :=
        (hsource 1 _).mp ((congrArg (fun v => v ∈ B.source) hxy').mpr hyB)
      have heq : H.map 1 (B (old.map x)) = z :=
        (hcoord 1 _ hxB).symm.trans ((congrArg B hxy).trans hyz)
      refine ⟨B (old.map x), ?_, heq⟩
      rw [hPs]
      exact ⟨⟨old.map x, ⟨mem_image_of_mem old.map hx, hxB⟩, rfl⟩,
        (hJiff 1 _).mp (heq.symm ▸ hzJ)⟩
    · rintro z ⟨y, hy, rfl⟩
      obtain ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvB⟩, hvy⟩, hyJ⟩ := hPs.subset hy
      have hxB : old.map x ∈ B.source := hxv.symm ▸ hvB
      have hxy : B (old.map x) = y := (congrArg B hxv).trans hvy
      refine ⟨⟨G 1 (old.map x), ⟨⟨x, hx, rfl⟩, (hsource 1 _).mpr hxB⟩, ?_⟩,
        (hJiff 1 _).mpr hyJ⟩
      rw [hcoord 1 _ hxB, hxy]
  obtain ⟨_, _, _, _, _, _, hmodelD, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨T, hT, hTD, _⟩, _⟩ := hmodelD
  have hnewT : PolyhedralPLInCharts t.charts new.map T.space := by
    rw [hTD]
    exact new.piecewiseAffine
  have hnewTi : IsEmbedding (fun x : T.space => new.map x) :=
    new.embedding.comp (Homeomorph.setCongr hTD).isEmbedding
  obtain ⟨Z, E, first, hZ, hE, hZs, hEs, hfirst, hfirstinv, hfirstval⟩ :=
    step.exists_finite_double_source_polyhedron T hT hnewT hnewTi
  refine ⟨H, hHaff, fun v hv hn u => (hsign v hv hn u).2,
    hzero, hfaces, hposition, Kamb, Knew, hKamb, hKambs, hKnew, hKnews,
    hK₀new, hnewparam, hnewparami, hnewstars,
    fun v hv hi => hnewlinks v hv (hqint v (hKs.subset (K.vertices_subset_space hv)) hi),
    G, new, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGfront, fun u => (hGregion u).1,
    hGPL, fun _ => rfl, rfl, HEq.rfl, hrimfix, himage,
    Z, E, first, hZ, hE, ?_, ?_, hfirst, hfirstinv, hfirstval⟩
  · simpa only [hTD] using hZs
  · simpa only [hTD] using hEs

open Classical in
/-- Construct the original protected interior-branch operation used
inside double-arc surgery. The chart, compact prism, collar, refinement,
margin and actual upper motion are all constructed from the old marked
disk and selected interior double pair. The whole old support preimage
and unchanged opposite branch are exact. This operation alone does not
assert ordinary crossings, the selected tube or component decrease.
See Dehn039 sections2--4 and the concrete old-link calculation. -/
theorem Step.exists_original_protected_branch_operation
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (a b : D) (hab : a ≠ b) (haint : (a : V2) ∉ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (old.map a)) ∈ W) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
      (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
      (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ W ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          (c (Q y)).2 = 0) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = (w.right.trans Q) '' (old.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧ P₀.space = P.space \ ball (0 : V3) ρ ∧
      old.map b ∈ (w.right.trans Q).source ∧ (0 : V3) ∈ P.space ∧
      FinitePiecewiseAffineOn q P.space ∧ InjOn q P.space ∧
      (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
      R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧ K.space = P.space ∧
      K.AffineOnFaces q ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
      L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
      (∀ v ∈ K.vertices, v ∈ interior J.space →
        ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
          T.HasSimplicialEdges ∧ T.boundary ℝ = (K.link v).space) ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
        R₀.AffineOnFaces (H.map 1) ∧
        (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
          (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
          ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
        (∀ v ∈ K.vertices,
          (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
        (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
          face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
          affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
              (convexHull ℝ (other : Set V3))) ∧
        ∃ Kamb Knew : SimplicialComplex ℝ V3,
          Kamb.faces.Finite ∧ Kamb.space = J.space ∧ Knew ≤ Kamb ∧
          Knew.space = H.map 1 '' P.space ∧ K₀ ≤ Knew ∧
          Knew.AffineOnFaces (q ∘ (H.map 1).symm) ∧
          InjOn (q ∘ (H.map 1).symm) Knew.space ∧
          (∀ v ∈ K.vertices,
            (Knew.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
            (Knew.closedStar (H.map 1 v)).space = H.map 1 '' (K.closedStar v).space) ∧
          (∀ v ∈ K.vertices, v ∈ interior J.space →
            ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
              T.HasSimplicialEdges ∧ T.boundary ℝ = (Knew.link (H.map 1 v)).space) ∧
        ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (new : StageMarkedDisk t R Fmark base Jgroup),
          Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
          Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' P₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid V3) ∧
          (∀ x, new.map x = G 1 (old.map x)) ∧ new.rim = old.rim ∧
          HEq new.basepath old.basepath ∧
          (∀ x : Rim, new.map x = old.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
            (first : Z.space ≃ₜ E.space),
            Z.faces.Finite ∧ E.faces.Finite ∧
            Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
              step.projection (step.inclusion (new.map z.1)) =
                step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
            E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
              step.projection (step.inclusion (new.map x)) =
                step.projection (step.inclusion (new.map y))} ∧
            first.IsFinitePL ∧ first.symm.IsFinitePL ∧
            ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, h⟩ :=
    step.exists_original_protected_branch_operation_with_closed_support
      he hF old a b hab haint hpair hW haW
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, ?_⟩
  rcases h with ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hcv, hJQ, hzeroJ, hρ, hball, _hclosed, hrest⟩
  exact ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hcv, hJQ, hzeroJ, hρ, hball, hrest⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.TwoCofaceCarrierGerm
section
set_option maxHeartbeats 1200000
/-!
# Complete carrier germs from two actual cofaces

The finite closed-star neighborhood retains every face through an
intrinsic-interior edge point. Exhaustion by the two actual cofaces
then identifies the complete local carrier with their whole hull union.
See Dehn032, section8, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

/-- Two exhaustive actual cofaces give the full local carrier at
an intrinsic-interior point of their common face. The neighborhood
is ambient open, and the equation includes every carrier point.
See Dehn032, section8. -/
theorem exists_open_two_coface_carrier_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s a b : Finset E} (hs : s ∈ K.faces) (ha : a ∈ K.faces) (hb : b ∈ K.faces)
    (hcofaces : ∀ t ∈ K.faces, s ⊆ t → t ⊆ a ∨ t ⊆ b)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ K.space ↔
        x ∈ convexHull ℝ (a : Set E) ∪ convexHull ℝ (b : Set E) := by
  classical
  have hpK : p ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hp)
  have hstar := K.closedFaceStar_mem_nhds_of_intrinsicInterior hK hs ⟨p, hpK⟩ hp
  obtain ⟨V, hVstar, hV, hpV⟩ := mem_nhds_iff.mp hstar
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hpU : p ∈ U := hUV.symm.subset hpV
  refine ⟨U, hU, hpU, ?_⟩
  intro x hxU
  constructor
  · intro hxK
    have hxstar : x ∈ (K.closedFaceStar s).space :=
      hVstar (hUV.subset (show (⟨x, hxK⟩ : K.space) ∈ Subtype.val ⁻¹' U from hxU))
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxstar
    have hstK : s ∪ t ∈ K.faces := ht.2
    rcases hcofaces (s ∪ t) hstK Finset.subset_union_left with h | h
    · exact Or.inl (convexHull_mono (Finset.subset_union_right.trans h) hxt)
    · exact Or.inr (convexHull_mono (Finset.subset_union_right.trans h) hxt)
  · rintro (hx | hx)
    · exact K.convexHull_subset_space ha hx
    · exact K.convexHull_subset_space hb hx

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.VerticalTriangleGerm
section
set_option maxHeartbeats 1200000
/-!
# The complete half-plane germ of a triangle at its vertical edge

The two edge-endpoint barycentric coefficients remain strictly positive
near the origin. The remaining coefficient is the actual ray parameter.
Thus the whole triangular carrier has precisely the stated half-plane
germ, including the edge itself. See Dehn032, section8.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- A triangle whose vertical edge straddles zero has exactly its
outgoing half-plane as its germ there. All three actual vertices and
the complete closed half-plane are retained. See Dehn032, section8. -/
theorem exists_open_vertical_triangle_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (c : ℝ) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (0 : E × ℝ) ∈ U ∧
      ∀ x ∈ U,
        x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set (E × ℝ)) ↔
          ∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u := by
  obtain ⟨phi, hphi⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  let psi := phi.toContinuousLinearMap
  let A : E × ℝ → ℝ := fun x =>
    (b * (1 - psi x.1) - x.2 + c * psi x.1) / (b - a)
  let B : E × ℝ → ℝ := fun x =>
    (x.2 - a * (1 - psi x.1) - c * psi x.1) / (b - a)
  have hcontA : Continuous A := by dsimp only [A]; fun_prop
  have hcontB : Continuous B := by dsimp only [B]; fun_prop
  have hab : 0 < b - a := sub_pos.mpr (ha.trans hb)
  let U := {x : E × ℝ | 0 < A x} ∩ {x : E × ℝ | 0 < B x}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hcontA).inter (isOpen_lt continuous_const hcontB)
  have hzero : (0 : E × ℝ) ∈ U := by
    constructor
    · simpa [A] using div_pos hb hab
    · simpa [B] using div_pos (neg_pos.mpr ha) hab
  let C : Set (E × ℝ) := {x | ∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u}
  have hcv : Convex ℝ C := by
    intro x hx y hy r s hr hs _
    obtain ⟨tx, htx, hx⟩ := hx
    obtain ⟨ty, hty, hy⟩ := hy
    refine ⟨r * tx + s * ty, add_nonneg (mul_nonneg hr htx) (mul_nonneg hs hty), ?_⟩
    change r • x.1 + s • y.1 = (r * tx + s * ty) • u
    rw [hx, hy, add_smul, mul_smul, mul_smul]
  have hverts : ({(0, a), (0, b), (u, c)} : Set (E × ℝ)) ⊆ C := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, le_rfl, (zero_smul ℝ u).symm⟩
    · exact ⟨0, le_rfl, (zero_smul ℝ u).symm⟩
    · exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
  refine ⟨U, hU, hzero, ?_⟩
  intro x hx
  constructor
  · exact fun h => convexHull_min hverts hcv h
  · rintro ⟨t, ht, hxt⟩
    have hpsi : psi x.1 = t := by
      rw [hxt, map_smul]
      change t * phi u = t
      rw [hphi, mul_one]
    have hsum : A x + B x + t = 1 := by
      dsimp only [A, B]
      rw [hpsi]
      field_simp [hab.ne']
      ring
    have hvalue : A x * a + B x * b + t * c = x.2 := by
      dsimp only [A, B]
      rw [hpsi]
      field_simp [hab.ne']
      ring
    apply mem_convexHull_of_exists_fintype ![A x, B x, t] ![(0, a), (0, b), (u, c)]
    · intro i
      fin_cases i
      · exact hx.1.le
      · exact hx.2.le
      · exact ht
    · simpa [Fin.sum_univ_succ, add_assoc] using hsum
    · intro i
      fin_cases i <;> simp
    · apply Prod.ext
      · simpa [Fin.sum_univ_succ] using hxt.symm
      · simpa [Fin.sum_univ_succ, add_assoc] using hvalue

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.Mathlib.TwoHalfspaceShear
section
set_option maxHeartbeats 1200000
/-!
# The literal two-halfspace PL shear and its inverse

The two displacement vectors lie in one linear height kernel. The
min/max formula is exactly the two closed-halfspace formulas from
Wall009, section5, including their entire common plane. Preserving
height makes the explicit opposite displacement its inverse.
-/

set_option autoImplicit false

open Set Geometry

namespace ContinuousLinearMap

/-- Two kernel-valued linear displacements on opposite closed
halfspaces give a global PL homeomorphism with the displayed inverse.
The actual height is unchanged everywhere. See Wall009, formula4. -/
theorem exists_two_halfspace_shear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ell : E →L[ℝ] ℝ) (a b : E) (ha : ell a = 0) (hb : ell b = 0) :
    ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E ∧
      (∀ x, H x = x - min (ell x) 0 • a - max (ell x) 0 • b) ∧
      (∀ x, H.symm x = x + min (ell x) 0 • a + max (ell x) 0 • b) ∧
      ∀ x, ell (H x) = ell x := by
  let F : E → E := fun x => x - min (ell x) 0 • a - max (ell x) 0 • b
  let G : E → E := fun x => x + min (ell x) 0 • a + max (ell x) 0 • b
  have hFell (x : E) : ell (F x) = ell x := by
    simp only [F, map_sub, map_smul, ha, hb, smul_zero, sub_zero]
  have hGell (x : E) : ell (G x) = ell x := by
    simp only [G, map_add, map_smul, ha, hb, smul_zero, add_zero]
  let H : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := by
        intro x
        change F x + min (ell (F x)) 0 • a + max (ell (F x)) 0 • b = x
        rw [hFell]
        dsimp only [F]
        abel
      right_inv := by
        intro x
        change G x - min (ell (G x)) 0 • a - max (ell (G x)) 0 • b = x
        rw [hGell]
        dsimp only [G]
        abel
      continuous_toFun :=
        (continuous_id.sub ((ell.continuous.min continuous_const).smul continuous_const)).sub
          ((ell.continuous.max continuous_const).smul continuous_const)
      continuous_invFun :=
        (continuous_id.add ((ell.continuous.min continuous_const).smul continuous_const)).add
          ((ell.continuous.max continuous_const).smul continuous_const) }
  have hfinite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
      FinitePiecewiseAffineOn F K.space := by
    have hid := (K.affineOnFaces_affine
      (ContinuousAffineMap.id ℝ E)).finitePiecewiseAffineOn hK
    have hl := (K.affineOnFaces_affine ell.toContinuousAffineMap).finitePiecewiseAffineOn hK
    have hz := (K.affineOnFaces_affine
      (ContinuousAffineMap.const ℝ E (0 : ℝ))).finitePiecewiseAffineOn hK
    have hm : FinitePiecewiseAffineOn (fun x => min (ell x) 0 • a) K.space :=
      ((hl.min hz).postcomp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight a).toContinuousAffineMap).congr (fun _ _ => rfl)
    have hp : FinitePiecewiseAffineOn (fun x => max (ell x) 0 • b) K.space :=
      ((hl.max hz).postcomp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight b).toContinuousAffineMap).congr (fun _ _ => rfl)
    exact (hid.sub hm).sub hp
  refine ⟨H, ?_, fun _ => rfl, fun _ => rfl, hFell⟩
  apply (mem_piecewiseAffineGroupoid_iff_forward H.toOpenPartialHomeomorph).mpr
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed isCompact_singleton
      isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
  obtain ⟨J, hJ, hJK, hPL⟩ := hfinite K hK
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, ?_⟩
  · rw [hJK]
    exact hxK (mem_singleton x)
  · exact hPL

end ContinuousLinearMap
end
