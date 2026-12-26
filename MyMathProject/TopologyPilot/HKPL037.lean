-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL030
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL033
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL036

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.Mathlib.TwoRayStraightening
section
set_option maxHeartbeats 1200000
/-!
# Original two-ray local PL coordinates

Normalize the positive ray by its actual nonzero height. The two
kernel corrections send the negative and positive rays to opposite
halves of that same axis, including the vertex. No collar or tube is
assumed. See the reviewed calculation in Wall009, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace ContinuousLinearMap

/-- A height with opposite strict signs on two outgoing rays produces
an actual global PL straightening, preserving that height and the
whole two rays. See Wall009, section5, formula4. -/
theorem exists_two_ray_straightening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ell : E →L[ℝ] ℝ) (u v : E) (hu : ell u < 0) (hv : 0 < ell v) :
    ∃ w : E, ell w = 1 ∧ ∃ H : E ≃ₜ E,
      H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E ∧ H 0 = 0 ∧
      (∀ x, ell (H x) = ell x) ∧
      (∀ t : ℝ, 0 ≤ t → H (t • u) = (t * ell u) • w) ∧
      ∀ t : ℝ, 0 ≤ t → H (t • v) = (t * ell v) • w := by
  let w : E := (ell v)⁻¹ • v
  have hu0 : ell u ≠ 0 := ne_of_lt hu
  have hv0 : ell v ≠ 0 := ne_of_gt hv
  have hw : ell w = 1 := by
    simp only [w, map_smul, smul_eq_mul, inv_mul_cancel₀ hv0]
  let a : E := (ell u)⁻¹ • u - w
  let b : E := (ell v)⁻¹ • v - w
  have ha : ell a = 0 := by
    simp only [a, map_sub, map_smul, smul_eq_mul, hw, inv_mul_cancel₀ hu0, sub_self]
  have hb : ell b = 0 := by
    simp only [b, map_sub, map_smul, smul_eq_mul, hw, inv_mul_cancel₀ hv0, sub_self]
  obtain ⟨H, hPL, hH, _, hheight⟩ := ell.exists_two_halfspace_shear a b ha hb
  refine ⟨w, hw, H, hPL, ?_, hheight, ?_, ?_⟩
  · simp only [hH, map_zero, min_self, max_self, zero_smul, sub_zero]
  · intro t ht
    have htu : ell (t • u) ≤ 0 := by
      simpa only [map_smul, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ht hu.le
    rw [hH, min_eq_left htu, max_eq_right htu, zero_smul, sub_zero]
    simp only [map_smul, smul_eq_mul]
    change t • u - (t * ell u) • ((ell u)⁻¹ • u - w) = (t * ell u) • w
    rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    abel
  · intro t ht
    have htv : 0 ≤ ell (t • v) := by
      simpa only [map_smul, smul_eq_mul] using mul_nonneg ht hv.le
    rw [hH, min_eq_right htv, max_eq_left htv, zero_smul, sub_zero]
    simp only [map_smul, smul_eq_mul]
    change t • v - (t * ell v) • ((ell v)⁻¹ • v - w) = (t * ell v) • w
    rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hv0, mul_one]
    abel

end ContinuousLinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.General.Mathlib.DistinctRayStraightening
section
set_option maxHeartbeats 1200000
/-!
# Produce the height separating two actual rays

A nonzero vector either lies in the other ray's span with negative
coefficient, or the quotient dual separates it from that span. The
constructed height feeds the checked two-halfspace PL straightener.
See Wall010, section1; no linear-height supplier is assumed.
-/

set_option autoImplicit false

open Set Geometry

namespace ContinuousLinearMap

/-- Two nonzero outgoing directions which are not positive multiples
have an actual continuous linear height, negative on the first and
equal to one on the second. See Wall010, section1. -/
theorem exists_height_of_distinct_rays
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ ell : E →L[ℝ] ℝ, ell u < 0 ∧ ell v = 1 := by
  obtain ⟨psi, hpsi⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let P : Submodule ℝ E := Submodule.span ℝ {v}
  have hvP : v ∈ P := Submodule.mem_span_singleton_self v
  by_cases huP : u ∈ P
  · obtain ⟨t, htu⟩ := Submodule.mem_span_singleton.mp huP
    have ht0 : t ≠ 0 := by
      intro ht
      exact hu (by simpa only [ht, zero_smul] using htu.symm)
    have ht : t < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun ht => hne t ht htu.symm)) ht0
    refine ⟨psi.toContinuousLinearMap, ?_, hpsi⟩
    change psi u < 0
    rw [← htu, map_smul, hpsi, smul_eq_mul, mul_one]
    exact ht
  · obtain ⟨phi, hphi, hphiP⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem huP inferInstance
    have hphiv : phi v = 0 := by
      have hm : phi v ∈ P.map phi := ⟨v, hvP, rfl⟩
      rw [hphiP] at hm
      exact hm
    let eta : E →ₗ[ℝ] ℝ := (phi u)⁻¹ • phi
    have hetau : eta u = 1 := by
      simp only [eta, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hphi]
    have hetav : eta v = 0 := by
      simp only [eta, LinearMap.smul_apply, hphiv, smul_zero]
    let ell : E →ₗ[ℝ] ℝ := psi - (psi u + 1) • eta
    refine ⟨ell.toContinuousLinearMap, ?_, ?_⟩
    · change ell u < 0
      simp only [ell, LinearMap.sub_apply, LinearMap.smul_apply, hetau,
        smul_eq_mul, mul_one]
      linarith
    · change ell v = 1
      simp only [ell, LinearMap.sub_apply, LinearMap.smul_apply, hetav,
        smul_zero, sub_zero, hpsi]

/-- Construct the actual global PL straightener directly from the
two ray directions. The full closed rays, their common vertex and
the produced linear height are retained. See Wall010, section1. -/
theorem exists_straightening_of_distinct_rays
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ (ell : E →L[ℝ] ℝ) (w : E), ell u < 0 ∧ ell v = 1 ∧ ell w = 1 ∧
      ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E ∧
        H 0 = 0 ∧ (∀ x, ell (H x) = ell x) ∧
        (∀ t : ℝ, 0 ≤ t → H (t • u) = (t * ell u) • w) ∧
        ∀ t : ℝ, 0 ≤ t → H (t • v) = t • w := by
  obtain ⟨ell, hellu, hellv⟩ := exists_height_of_distinct_rays hu hv hne
  obtain ⟨w, hw, H, hPL, hzero, hheight, hnegative, hpositive⟩ :=
    ell.exists_two_ray_straightening u v hellu (by rw [hellv]; exact zero_lt_one)
  refine ⟨ell, w, hellu, hellv, hw, H, hPL, hzero, hheight, hnegative, ?_⟩
  intro t ht
  simpa only [hellv, mul_one] using hpositive t ht

end ContinuousLinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Products.Mathlib.TwoRayProductStraightening
section
set_option maxHeartbeats 1200000
/-!
# Complete two-ray cylinder straightening

The actual two-halfspace shear sends the whole union of two distinct
closed rays onto one entire line. Its product with the identity fixes
the transverse coordinate, including its complete zero plane.
See Dehn032, section8, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace ContinuousLinearMap

/-- The two-ray straightener gives the exact whole-line inverse image,
not only the formulas on the two outgoing rays. See Dehn032, section8. -/
theorem exists_whole_two_ray_straightening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ (w : E) (H : E ≃ₜ E), w ≠ 0 ∧
      H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E ∧ H 0 = 0 ∧
      ∀ x : E,
        ((∃ t : ℝ, 0 ≤ t ∧ x = t • u) ∨ (∃ t : ℝ, 0 ≤ t ∧ x = t • v)) ↔
          ∃ t : ℝ, H x = t • w := by
  obtain ⟨ell, w, huell, hvell, hwell, H, hPL, hzero, _, hnegative, hpositive⟩ :=
    exists_straightening_of_distinct_rays hu hv hne
  have hw : w ≠ 0 := by
    intro h
    have h01 : (0 : ℝ) = 1 := by simpa only [h, map_zero] using hwell
    exact zero_ne_one h01
  refine ⟨w, H, hw, hPL, hzero, ?_⟩
  intro x
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t * ell u, hnegative t ht⟩
    · exact ⟨t, hpositive t ht⟩
  · rintro ⟨t, ht⟩
    by_cases ht0 : 0 ≤ t
    · exact Or.inr ⟨t, ht0, H.injective (ht.trans (hpositive t ht0).symm)⟩
    · have htneg : t < 0 := lt_of_not_ge ht0
      have hquot : 0 ≤ t / ell u := div_nonneg_of_nonpos htneg.le huell.le
      have heq : (t / ell u) * ell u = t := div_mul_cancel₀ t (ne_of_lt huell)
      refine Or.inl ⟨t / ell u, hquot, H.injective ?_⟩
      rw [ht, hnegative _ hquot, heq]

/-- The actual product straightener preserves every transverse level
and maps the full two-ray cylinder onto a plane. Both directions are
locally PL on the entire ambient product. See Dehn032, section8. -/
theorem exists_whole_two_ray_product_straightening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ (w : E) (H : (E × ℝ) ≃ₜ (E × ℝ)), w ≠ 0 ∧
      H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid (E × ℝ) ∧ H 0 = 0 ∧
      (∀ x : E × ℝ, (H x).2 = x.2) ∧
      ∀ x : E × ℝ,
        ((∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u) ∨
          (∃ t : ℝ, 0 ≤ t ∧ x.1 = t • v)) ↔
          ∃ t : ℝ, (H x).1 = t • w := by
  obtain ⟨w, F, hw, hFPL, hFzero, hwhole⟩ :=
    exists_whole_two_ray_straightening hu hv hne
  let H := F.prodCongr (Homeomorph.refl ℝ)
  refine ⟨w, H, hw, ?_, ?_, fun _ => rfl, fun x => hwhole x.1⟩
  · have hF : LocallyPiecewiseAffineOn F univ ∧
        LocallyPiecewiseAffineOn F.symm univ := hFPL
    have hid : LocallyPiecewiseAffineOn (id : ℝ → ℝ) univ :=
      locallyPiecewiseAffineOn_affine (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
    constructor
    · change LocallyPiecewiseAffineOn (Prod.map F id) univ
      simpa only [univ_prod_univ] using hF.1.prodMap hid
    · change LocallyPiecewiseAffineOn (Prod.map F.symm id) univ
      simpa only [univ_prod_univ] using hF.2.prodMap hid
  · change (F 0, (0 : ℝ)) = 0
    rw [hFzero]
    rfl

end ContinuousLinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.HeightPlaneAffineCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Affine coordinates retaining height and an actual plane

A subspace complement and an explicit coordinate shear put
the original affine height in the first coordinate while
retaining the entire given plane as the last-coordinate zero
set. See Hudson 1969, pp. 15--19, Alexander 1924, pp. 6--8
and M76 derivation 286.
-/

set_option autoImplicit false

open Set

namespace LinearMap

private theorem apply_three_coordinates (A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ)
    (x : (ℝ × ℝ) × ℝ) :
    A x = A ((1, 0), 0) * x.1.1 + A ((0, 1), 0) * x.1.2 +
      A ((0, 0), 1) * x.2 := by
  have hx : x = x.1.1 • (((1, 0), 0) : (ℝ × ℝ) × ℝ) +
      x.1.2 • (((0, 1), 0) : (ℝ × ℝ) × ℝ) +
      x.2 • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  change x.1.1 * A ((1, 0), 0) + x.1.2 * A ((0, 1), 0) +
    x.2 * A ((0, 0), 1) = _
  ring

private theorem exists_normalization_of_first_ne_zero
    (A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ) (ha : A ((1, 0), 0) ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ),
      (∀ x, A (e x) = x.1.1) ∧ ∀ x, (e x).2 = x.2 := by
  let a := A ((1, 0), 0)
  let b := A ((0, 1), 0)
  let c := A ((0, 0), 1)
  let X : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Y : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let F := ((a⁻¹ • (X - b • Y - c • Z)).prod Y).prod Z
  let G := ((a • X + b • Y + c • Z).prod Y).prod Z
  have hF (x : (ℝ × ℝ) × ℝ) :
      F x = ((a⁻¹ * (x.1.1 - b * x.1.2 - c * x.2), x.1.2), x.2) := rfl
  have hG (x : (ℝ × ℝ) × ℝ) :
      G x = ((a * x.1.1 + b * x.1.2 + c * x.2, x.1.2), x.2) := rfl
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    { F with
      invFun := G
      left_inv := by
        intro x
        change G (F x) = x
        rw [hG, hF]
        ext <;> dsimp
        field_simp [show a ≠ 0 from ha]
        <;> ring
      right_inv := by
        intro x
        change F (G x) = x
        rw [hF, hG]
        ext <;> dsimp
        field_simp [show a ≠ 0 from ha]
        <;> ring }
  refine ⟨e, ?_, fun _ => rfl⟩
  intro x
  rw [apply_three_coordinates]
  change a * (a⁻¹ * (x.1.1 - b * x.1.2 - c * x.2)) + b * x.1.2 + c * x.2 = x.1.1
  field_simp [show a ≠ 0 from ha]
  <;> ring

/-- A linear height nonconstant on the last-coordinate zero
plane can be made the first coordinate by an invertible
linear map retaining the last coordinate literally.
See Hudson pp. 15--19 and M76 derivation 286. -/
theorem exists_height_normalization_preserving_last
    (A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ)
    (hA : ∃ x : (ℝ × ℝ) × ℝ, x.2 = 0 ∧ A x ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ),
      (∀ x, A (e x) = x.1.1) ∧ ∀ x, (e x).2 = x.2 := by
  by_cases ha : A ((1, 0), 0) ≠ 0
  · exact exists_normalization_of_first_ne_zero A ha
  have ha0 : A ((1, 0), 0) = 0 := not_ne_iff.mp ha
  have hb : A ((0, 1), 0) ≠ 0 := by
    intro hb
    obtain ⟨x, hx, hAx⟩ := hA
    apply hAx
    rw [apply_three_coordinates, ha0, hb, hx]
    ring
  let S := (LinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
  let B := A.comp S.toLinearMap
  have hB : B ((1, 0), 0) ≠ 0 := hb
  obtain ⟨e, he, hz⟩ := exists_normalization_of_first_ne_zero B hB
  exact ⟨e.trans S, he, hz⟩

end LinearMap

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In dimension three a height nonconstant on an actual
two-plane admits complete ambient coordinates retaining
both numerical height and that entire plane. See Alexander
pp. 6--8 and M76 derivation 286. -/
theorem exists_height_plane_coordinates (L : Submodule ℝ E)
    (hdim : Module.finrank ℝ E = 3) (hL : Module.finrank ℝ L = 2)
    (A : E →ₗ[ℝ] ℝ) (hA : ∃ v ∈ L, A v ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] E,
      (∀ x, A (e x) = x.1.1) ∧ ∀ x, e x ∈ L ↔ x.2 = 0 := by
  classical
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  have hW : Module.finrank ℝ W = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hLW
    omega
  let eL : (ℝ × ℝ) ≃ₗ[ℝ] L := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hL])
  let eW : ℝ ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by simp [hW])
  let e0 := (eL.prodCongr eW).trans (L.prodEquivOfIsCompl W hLW)
  have he0 (x : (ℝ × ℝ) × ℝ) : e0 x ∈ L ↔ x.2 = 0 := by
    have h := (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero L W hLW
      (x := e0 x)).symm
    simpa only [e0, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, eW.map_eq_zero_iff] using h
  let B := A.comp e0.toLinearMap
  have hB : ∃ x : (ℝ × ℝ) × ℝ, x.2 = 0 ∧ B x ≠ 0 := by
    obtain ⟨v, hv, hAv⟩ := hA
    refine ⟨e0.symm v, (he0 _).mp ?_, ?_⟩
    · simpa only [e0.apply_symm_apply] using hv
    · change A (e0 (e0.symm v)) ≠ 0
      simpa only [e0.apply_symm_apply] using hAv
  obtain ⟨e, he, hz⟩ := B.exists_height_normalization_preserving_last hB
  refine ⟨(e.trans e0).toContinuousLinearEquiv, he, ?_⟩
  intro x
  change e0 (e x) ∈ L ↔ x.2 = 0
  rw [he0, hz]

end Submodule

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An affine plane with a nonconstant restricted height has
global affine coordinates centered at any selected point.
The full original plane is the exact last-coordinate zero
set. See Alexander pp. 6--8 and M76 derivation 286. -/
theorem exists_centered_height_plane_coordinates (P : AffineSubspace ℝ E)
    (hdim : Module.finrank ℝ E = 3) (hP : Module.finrank ℝ P.direction = 2)
    (A : E →ᵃ[ℝ] ℝ) (hA : ∃ u ∈ P, ∃ v ∈ P, A u ≠ A v)
    {p : E} (hp : p ∈ P) :
    ∃ f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      f 0 = p ∧ (∀ x, A (f x) = A p + x.1.1) ∧
      ∀ x, f x ∈ P ↔ x.2 = 0 := by
  have hdir : ∃ v ∈ P.direction, A.linear v ≠ 0 := by
    obtain ⟨u, hu, v, hv, huv⟩ := hA
    refine ⟨u - v, P.vsub_mem_direction hu hv, ?_⟩
    have h := A.linearMap_vsub u v
    change A.linear (u - v) = A u - A v at h
    rw [h]
    exact sub_ne_zero.mpr huv
  obtain ⟨e, he, hplane⟩ := P.direction.exists_height_plane_coordinates hdim hP A.linear hdir
  let f := e.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ E p)
  have hf (x : (ℝ × ℝ) × ℝ) : f x = e x + p := add_comm _ _
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hf, map_zero, zero_add]
  · intro x
    rw [hf]
    change A (e x +ᵥ p) = A p + x.1.1
    rw [A.map_vadd, he, add_comm]
    rfl
  · intro x
    rw [hf]
    change e x +ᵥ p ∈ P ↔ x.2 = 0
    rw [P.vadd_mem_iff_mem_direction _ hp, hplane]

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.LeafFields.Mathlib.TransverseAffinePlaneCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Whole affine coordinates for two transverse planes

A codimension-one affine subspace is the exact zero level of
an actual nonzero linear height based at any one of its points.
The checked height-and-plane coordinates then normalize two
planes with full affine join simultaneously. See Dehn032,
section8, and Hudson1969, pp.15--19 and Lemma4.6.
-/

set_option autoImplicit false

open Set

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A nonempty affine hyperplane has an exact nonzero linear
height after translation by an actual point of the plane.
The entire level set is retained. See Dehn032, section8. -/
theorem exists_direction_height_of_codim_one (P : AffineSubspace ℝ E)
    (hdim : Module.finrank ℝ P.direction + 1 = Module.finrank ℝ E)
    {p : E} (hp : p ∈ P) :
    ∃ ell : E →ₗ[ℝ] ℝ, ell ≠ 0 ∧ ∀ x, x ∈ P ↔ ell (x - p) = 0 := by
  have hproper : P.direction ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hdim
    omega
  obtain ⟨ell, hell, hle⟩ :=
    P.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hproper)
  have hker : P.direction = ell.ker := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    omega
  refine ⟨ell, hell, ?_⟩
  intro x
  rw [← vsub_right_mem_direction_iff_mem hp x, hker]
  rfl

/-- Two actual affine two-planes with full join in dimension
three have one global centered affine coordinate system taking
them to the two standard coordinate planes. Both complete plane
identities hold for every coordinate point. See Dehn032, section8. -/
theorem exists_centered_crossing_coordinates (P Q : AffineSubspace ℝ E)
    (hdim : Module.finrank ℝ E = 3)
    (hP : Module.finrank ℝ P.direction = 2)
    (hQ : Module.finrank ℝ Q.direction = 2) (hjoin : P ⊔ Q = ⊤)
    {p : E} (hpP : p ∈ P) (hpQ : p ∈ Q) :
    ∃ F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      F 0 = p ∧ (∀ z, F z ∈ P ↔ z.2 = 0) ∧
      ∀ z, F z ∈ Q ↔ z.1.1 = 0 := by
  have hnot : ¬(P : Set E) ⊆ Q := by
    intro hPQ
    have hPQ' : P ≤ Q := hPQ
    have hQtop : Q = ⊤ := by
      rw [sup_eq_right.mpr hPQ'] at hjoin
      exact hjoin
    rw [hQtop, direction_top, finrank_top] at hQ
    omega
  obtain ⟨u, huP, huQ⟩ := Set.not_subset.mp hnot
  obtain ⟨ell, _, hlevel⟩ := Q.exists_direction_height_of_codim_one (by omega) hpQ
  let A : E →ᵃ[ℝ] ℝ := ell.toAffineMap - AffineMap.const ℝ E (ell p)
  have hAx (x : E) : A x = ell (x - p) := by
    change ell x - ell p = ell (x - p)
    rw [map_sub]
  have hAp : A p = 0 := by rw [hAx, sub_self, map_zero]
  have huA : A u ≠ 0 := by
    intro hu
    exact huQ ((hlevel u).mpr ((hAx u).symm.trans hu))
  have hA : ∃ u ∈ P, ∃ v ∈ P, A u ≠ A v :=
    ⟨u, huP, p, hpP, fun h => huA (h.trans hAp)⟩
  obtain ⟨F, hFzero, hFA, hFP⟩ :=
    P.exists_centered_height_plane_coordinates hdim hP A hA hpP
  refine ⟨F, hFzero, hFP, ?_⟩
  intro z
  calc
    F z ∈ Q ↔ A (F z) = 0 := by rw [hAx]; exact hlevel (F z)
    _ ↔ z.1.1 = 0 := by rw [hFA, hAp, zero_add]

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.TwoRayCrossingCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Standard coordinates for the actual two-ray cylinder

After the explicit product shear, a linear normalization takes the
entire resulting line to the first-coordinate zero axis. It retains
the last coordinate, so the complete transverse plane is unchanged.
See Dehn032, section8, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace ContinuousLinearMap

local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- Two distinct planar rays give an actual global PL chart of their
entire cylinder and the transverse plane by the two standard planes.
The transverse coordinate is preserved numerically. See Dehn032, section8. -/
theorem exists_standard_two_ray_crossing_coordinates
    {u v : V2} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ H : C3 ≃ₜ C3,
      H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid C3 ∧ H 0 = 0 ∧
      (∀ x : C3, (H x).2 = x.2) ∧
      ∀ x : C3,
        ((∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u) ∨
          (∃ t : ℝ, 0 ≤ t ∧ x.1 = t • v)) ↔ (H x).1.1 = 0 := by
  obtain ⟨w, F, hw, hFPL, hFzero, hFlast, hFwhole⟩ :=
    exists_whole_two_ray_product_straightening hu hv hne
  let P := (Submodule.span ℝ ({w} : Set V2)).toAffineSubspace
  have hdim : Module.finrank ℝ P.direction + 1 = Module.finrank ℝ V2 := by
    have hdir : P.direction = Submodule.span ℝ ({w} : Set V2) :=
      Submodule.toAffineSubspace_direction _
    rw [hdir, finrank_span_singleton hw]
    simp only [Module.finrank_prod, Module.finrank_self]
  have hzero : (0 : V2) ∈ P := Submodule.zero_mem _
  obtain ⟨ell, hell, hlevel⟩ := P.exists_direction_height_of_codim_one hdim hzero
  have hline (x : V2) : (∃ t : ℝ, x = t • w) ↔ ell x = 0 := by
    have hx : x ∈ P ↔ ell x = 0 := by simpa only [sub_zero] using hlevel x
    rw [← hx]
    change (∃ t : ℝ, x = t • w) ↔ x ∈ Submodule.span ℝ {w}
    simp only [Submodule.mem_span_singleton, eq_comm]
  have hnonzero : ∃ x : V2, ell x ≠ 0 := by
    by_contra h
    apply hell
    apply LinearMap.ext
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  let B : C3 →ₗ[ℝ] ℝ := ell.comp (LinearMap.fst ℝ V2 ℝ)
  have hB : ∃ x : C3, x.2 = 0 ∧ B x ≠ 0 := by
    obtain ⟨x, hx⟩ := hnonzero
    exact ⟨(x, 0), rfl, hx⟩
  obtain ⟨e, hefirst, helast⟩ := B.exists_height_normalization_preserving_last hB
  let A := e.toAffineEquiv.toContinuousAffineEquiv
  let H := F.trans A.symm.toHomeomorph
  have hforward (x : C3) : H x = e.symm (F x) := rfl
  have hF : LocallyPiecewiseAffineOn F univ ∧
      LocallyPiecewiseAffineOn F.symm univ := hFPL
  have hHPL : H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid C3 := by
    constructor
    · change LocallyPiecewiseAffineOn (A.symm ∘ F) univ
      simpa only [preimage_univ, inter_univ,
        ContinuousAffineEquiv.coe_toContinuousAffineMap] using
        (locallyPiecewiseAffineOn_affine A.symm.toContinuousAffineMap isOpen_univ).comp hF.1
    · change LocallyPiecewiseAffineOn (F.symm ∘ A) univ
      simpa only [preimage_univ, inter_univ,
        ContinuousAffineEquiv.coe_toContinuousAffineMap] using hF.2.comp
        (locallyPiecewiseAffineOn_affine A.toContinuousAffineMap isOpen_univ)
  refine ⟨H, hHPL, ?_, ?_, ?_⟩
  · rw [hforward, hFzero, map_zero]
  · intro x
    have h := helast (e.symm (F x))
    rw [e.apply_symm_apply] at h
    exact h.symm.trans (hFlast x)
  · intro x
    have h : ell (F x).1 = (H x).1.1 := by
      rw [hforward]
      have h := hefirst (e.symm (F x))
      rw [e.apply_symm_apply] at h
      exact h
    exact (hFwhole x).trans ((hline (F x).1).trans (by rw [h]))

end ContinuousLinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialSegmentGerms
section
set_option maxHeartbeats 1200000
/-!
# Radial link sections determined by their actual local segments

A two-segment germ at a vertex determines exactly two zero-height
link directions. The argument uses the actual carrier neighborhood
and injectivity of link normalization; link vertex heights need not
be generic. See Alexander 1924, pp. 6--8 and M76 derivation 268.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every vector has an arbitrarily short positive multiple in a
given neighborhood of zero. The multiplier is at most one.
See the local radial argument in M76 derivation 268. -/
theorem Set.exists_pos_smul_mem_of_mem_nhds {U : Set E}
    (hU : U ∈ 𝓝 (0 : E)) (x : E) :
    ∃ r : ℝ, r ∈ Ioc 0 1 ∧ r • x ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have hden : 0 < 2 * (‖x‖ + 1) := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε hden)
  have hbound : r * (2 * (‖x‖ + 1)) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨r, ⟨hr, (min_le_left _ _).trans (by norm_num)⟩, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith [norm_nonneg x]

namespace NormedSpace

/-- A nonzero point of a segment from zero has the direction of
its other endpoint. See M76 derivation 268. -/
theorem normalize_eq_of_mem_segment_zero {x u : E}
    (hx : x ∈ segment ℝ 0 u) (hx0 : x ≠ 0) : normalize x = normalize u := by
  obtain ⟨a, b, _, hb, _, heq⟩ := hx
  simp only [smul_zero, zero_add] at heq
  have hb0 : b ≠ 0 := by
    intro h
    exact hx0 (by simpa only [h, zero_smul] using heq.symm)
  rw [← heq]
  exact normalize_smul_of_pos (lt_of_le_of_ne hb hb0.symm) u

/-- Two nondegenerate radial segments meeting only at zero have
distinct normalized directions. Collinearity is allowed.
See M76 derivation 268. -/
theorem normalize_ne_of_segment_inter {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0}) :
    normalize u ≠ normalize v := by
  have hcase (x y : E) (hx : x ≠ 0) (hy : y ≠ 0)
      (hxy : normalize x = normalize y) (hle : ‖x‖ ≤ ‖y‖) :
      x ∈ segment ℝ 0 y := by
    have hr : ‖x‖ / ‖y‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).le,
        (div_le_one (norm_pos_iff.mpr hy)).mpr hle⟩
    have heq : (‖x‖ / ‖y‖) • y = x := by
      calc
        (‖x‖ / ‖y‖) • y = ‖x‖ • normalize y := by
          rw [NormedSpace.normalize, smul_smul, div_eq_mul_inv]
        _ = ‖x‖ • normalize x := by rw [hxy]
        _ = x := norm_smul_normalize x
    exact heq ▸ (convex_segment (0 : E) y).smul_mem_of_zero_mem
      (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y) hr
  intro h
  rcases le_total ‖u‖ ‖v‖ with hle | hle
  · exact hu (hinter ⟨right_mem_segment ℝ 0 u, hcase u v hu hv h hle⟩)
  · exact hv (hinter ⟨hcase v u hv hu h.symm hle, right_mem_segment ℝ 0 v⟩)

end NormedSpace

namespace Geometry.SimplicialComplex

variable [DecidableEq E]

/-- The actual two-segment germ of a linear zero section gives its
complete pair of normalized link directions. No condition on link
vertex heights is required. See Alexander pp. 6--8 and derivation 268. -/
theorem normalize_image_link_zero_of_local_segments
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | L y = 0} ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v) :
    NormedSpace.normalize '' ((K.link 0).space ∩ {x | L x = 0}) =
      {NormedSpace.normalize u, NormedSpace.normalize v} := by
  obtain ⟨ε, hε, hball⟩ := K.exists_ball_inter_space_subset_closedStar hK hzero
  have hN : {x | x ∈ K.space ∩ {y | L y = 0} ↔
      x ∈ segment ℝ 0 u ∪ segment ℝ 0 v} ∩ Metric.ball 0 ε ∈ 𝓝 (0 : E) :=
    inter_mem hlocal (Metric.ball_mem_nhds 0 hε)
  have hsmul (y : E) (hy : y ∈ (K.link 0).space) {r : ℝ} (hr : r ∈ Icc 0 1) :
      r • y ∈ K.space := by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    apply K.convexHull_subset_space hs.2.2
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
      (convexHull_mono (Finset.subset_insert _ _) hys) hr
  apply Subset.antisymm
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hNry⟩ := Set.exists_pos_smul_mem_of_mem_nhds hN y
    have hy0 : y ≠ 0 := fun h => K.zero_notMem_link_space (h ▸ hy.1)
    have hry : r • y ∈ K.space ∩ {x | L x = 0} :=
      ⟨hsmul y hy.1 ⟨hr.1.le, hr.2⟩, by
        change L (r • y) = 0
        rw [map_smul, hy.2, smul_zero]⟩
    rcases hNry.1.mp hry with hru | hrv
    · exact Or.inl ((NormedSpace.normalize_smul_of_pos hr.1 y).symm.trans
        (NormedSpace.normalize_eq_of_mem_segment_zero hru (smul_ne_zero hr.1.ne' hy0)))
    · exact Or.inr ((NormedSpace.normalize_smul_of_pos hr.1 y).symm.trans
        (NormedSpace.normalize_eq_of_mem_segment_zero hrv (smul_ne_zero hr.1.ne' hy0)))
  · have hdir (w : E) (hw : w ≠ 0)
        (hseg : segment ℝ 0 w ⊆ segment ℝ 0 u ∪ segment ℝ 0 v) :
        NormedSpace.normalize w ∈
          NormedSpace.normalize '' ((K.link 0).space ∩ {x | L x = 0}) := by
      obtain ⟨r, hr, hNrw⟩ := Set.exists_pos_smul_mem_of_mem_nhds hN w
      have hrseg : r • w ∈ segment ℝ 0 w :=
        (convex_segment (0 : E) w).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w) ⟨hr.1.le, hr.2⟩
      have hrw := hNrw.1.mpr (hseg hrseg)
      obtain ⟨y, hy, a, ha, hya⟩ := exists_linkPoint_smul
        (hball ⟨hrw.1, hNrw.2⟩) (smul_ne_zero hr.1.ne' hw)
      have hLy : L y = 0 := by
        have hLrw : L (r • w) = 0 := hrw.2
        rw [hya, map_smul, smul_eq_mul] at hLrw
        exact (mul_eq_zero.mp hLrw).resolve_left ha.1.ne'
      refine ⟨y, ⟨hy, hLy⟩, ?_⟩
      calc
        NormedSpace.normalize y = NormedSpace.normalize (a • y) :=
          (NormedSpace.normalize_smul_of_pos ha.1 y).symm
        _ = NormedSpace.normalize (r • w) := congrArg NormedSpace.normalize hya.symm
        _ = NormedSpace.normalize w := NormedSpace.normalize_smul_of_pos hr.1 w
    intro z hz
    rcases hz with rfl | rfl
    · exact hdir u hu subset_union_left
    · exact hdir v hv subset_union_right

/-- A two-segment zero-section germ gives exactly two points in the
actual local-link zero section. This includes zero-height link vertices.
See Alexander pp. 6--8 and M76 derivation 268. -/
theorem ncard_link_zero_of_local_segments
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0})
    (hlocal : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | L y = 0} ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v) :
    ((K.link 0).space ∩ {x | L x = 0}).ncard = 2 := by
  have hinj : InjOn (NormedSpace.normalize : E → E)
      ((K.link 0).space ∩ {x | L x = 0}) := K.injOn_normalize_link.mono inter_subset_left
  rw [← hinj.ncard_image, K.normalize_image_link_zero_of_local_segments hK hzero L hu hv hlocal]
  exact ncard_pair (NormedSpace.normalize_ne_of_segment_inter hu hv hinter)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.VerticalTrianglePairCrossing
section
set_option maxHeartbeats 1200000
/-!
# Actual crossings of two joined triangles with a transverse plane

The literal triangle intersection forces distinct outgoing rays.
Their complete half-plane germs and the explicit product shear give
one ambient PL crossing chart for the whole triangle union.
See Dehn032, section8, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

/-- If two actual triangles sharing a vertical edge meet only on
that edge's axis, their outgoing ray directions are distinct.
No separate ray-separation hypothesis is needed. See Dehn032, section8. -/
theorem distinct_rays_of_vertical_triangle_intersection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (c d : ℝ)
    (hinter : ∀ x : E × ℝ,
      x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set (E × ℝ)) →
      x ∈ convexHull ℝ ({(0, a), (0, b), (v, d)} : Set (E × ℝ)) → x.1 = 0) :
    ∀ t : ℝ, 0 < t → u ≠ t • v := by
  obtain ⟨U, hU, hzeroU, htriU⟩ := exists_open_vertical_triangle_germ hu ha hb c
  obtain ⟨V, hV, hzeroV, htriV⟩ := exists_open_vertical_triangle_germ hv ha hb d
  intro t ht heq
  obtain ⟨r, hr, hrUV⟩ := Set.exists_pos_smul_mem_of_mem_nhds
    ((hU.inter hV).mem_nhds ⟨hzeroU, hzeroV⟩) ((u, 0) : E × ℝ)
  have hfirst := (htriU _ hrUV.1).mpr ⟨r, hr.1.le, rfl⟩
  have hsecond := (htriV _ hrUV.2).mpr
    ⟨r * t, mul_nonneg hr.1.le ht.le, by
      change r • u = (r * t) • v
      rw [heq, mul_smul]⟩
  exact smul_ne_zero hr.1.ne' hu (hinter _ hfirst hsecond)

local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The complete union of two actual nonoverlapping triangles
along a transverse vertical edge has a PL crossing chart with the
entire horizontal plane. Its source fits the requested neighborhood.
See Dehn032, section8. -/
theorem exists_vertical_triangle_pair_crossing_chart
    {u v : V2} (hu : u ≠ 0) (hv : v ≠ 0) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (c d : ℝ)
    (hinter : ∀ x : C3,
      x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set C3) →
      x ∈ convexHull ℝ ({(0, a), (0, b), (v, d)} : Set C3) → x.1 = 0)
    {O : Set C3} (hO : IsOpen O) (hzeroO : (0 : C3) ∈ O) :
    ∃ H : OpenPartialHomeomorph C3 C3,
      (0 : C3) ∈ H.source ∧ H.source ⊆ O ∧ H 0 = 0 ∧
      H ∈ piecewiseAffineGroupoid C3 ∧
      (∀ x ∈ H.source, (H x).2 = x.2) ∧
      ∀ x ∈ H.source,
        (x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set C3) ∪
          convexHull ℝ ({(0, a), (0, b), (v, d)} : Set C3)) ↔ (H x).1.1 = 0 := by
  have hrays := distinct_rays_of_vertical_triangle_intersection hu hv ha hb c d hinter
  obtain ⟨F, hFPL, hFzero, hFlast, hFwhole⟩ :=
    ContinuousLinearMap.exists_standard_two_ray_crossing_coordinates hu hv hrays
  obtain ⟨V, hV, hzeroV, htriV⟩ := exists_open_vertical_triangle_germ hu ha hb c
  obtain ⟨W, hW, hzeroW, htriW⟩ := exists_open_vertical_triangle_germ hv ha hb d
  let U := O ∩ (V ∩ W)
  have hU : IsOpen U := hO.inter (hV.inter hW)
  let H := F.toOpenPartialHomeomorphOfImageEq U hU (F '' U) rfl
  have hsource : H.source = U := rfl
  have hforward (x : C3) : H x = F x := rfl
  have hF : LocallyPiecewiseAffineOn F univ ∧
      LocallyPiecewiseAffineOn F.symm univ := hFPL
  refine ⟨H, ⟨hzeroO, hzeroV, hzeroW⟩, fun _ hx => hx.1, hFzero, ?_,
    fun x _ => hFlast x, ?_⟩
  · exact ⟨hF.1.mono H.open_source (subset_univ _),
      hF.2.mono H.open_target (subset_univ _)⟩
  · intro x hx
    have hxU := hsource.subset hx
    rw [hforward]
    exact (or_congr (htriV x hxU.2.1) (htriW x hxU.2.2)).trans (hFwhole x)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.IntrinsicAffineGerms
section
set_option maxHeartbeats 1200000
/-!
# Whole local affine germs at maximal simplex interiors

Intrinsic interior supplies an actual ambient open neighborhood
on which a set fills its affine span. Finiteness excludes every
other face near a relative-interior point of a maximal simplex.
Both directions of the whole carrier equation are retained.
See Dehn032, section8, and Hudson1969, pp.15--19.
-/

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near an intrinsic-interior point the entire set agrees with
its actual affine span on an ambient open neighborhood. This
uses the definition of intrinsic interior and adds no convexity
or ambient dimension hypothesis. See Dehn032, section8. -/
theorem Set.exists_open_affine_germ_of_mem_intrinsicInterior
    {S : Set E} {p : E} (hp : p ∈ intrinsicInterior ℝ S) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, x ∈ S ↔ x ∈ affineSpan ℝ S := by
  obtain ⟨q, hq, hqp⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨U, hU, hUs⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((↑) ⁻¹' S : Set (affineSpan ℝ S))))
  have hpU : p ∈ U := by
    rw [← hqp]
    exact hUs.symm.subset hq
  refine ⟨U, hU, hpU, ?_⟩
  intro x hx
  refine ⟨(fun hxS => subset_affineSpan ℝ S hxS), ?_⟩
  intro hxS
  have hint : (⟨x, hxS⟩ : affineSpan ℝ S) ∈ interior ((↑) ⁻¹' S) := hUs.subset hx
  have hmem : (⟨x, hxS⟩ : affineSpan ℝ S) ∈ (Subtype.val ⁻¹' S) :=
    interior_subset hint
  exact hmem

namespace Geometry.SimplicialComplex

/-- At an intrinsic-interior point of an actual maximal face,
the whole finite carrier agrees locally with that face's affine
span. Every other face is excluded by one closed finite union.
See Dehn032, section8. -/
theorem exists_open_maximal_face_affine_germ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {a : Finset E} (ha : a ∈ K.faces)
    (hmax : ∀ b ∈ K.faces, a ⊆ b → b = a)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ K.space ↔ x ∈ affineSpan ℝ (a : Set E) := by
  classical
  let bad := hK.toFinset.filter (fun b => b ≠ a)
  let Z := ⋃ b ∈ bad, convexHull ℝ (b : Set E)
  have hZ : IsClosed Z :=
    (bad.finite_toSet.isCompact_biUnion
      (fun b _ => b.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hpZ : p ∉ Z := by
    intro hp'
    obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.mp hp'
    obtain ⟨hbK, hbne⟩ := Finset.mem_filter.mp hb
    have hbK' := hK.mem_toFinset.mp hbK
    exact hbne (hmax b hbK' (K.subset_of_mem_intrinsicInterior_face ha hbK' hp hpb))
  obtain ⟨V, hV, hpV, hVaff⟩ := Set.exists_open_affine_germ_of_mem_intrinsicInterior hp
  refine ⟨V ∩ Zᶜ, hV.inter hZ.isOpen_compl, ⟨hpV, hpZ⟩, ?_⟩
  intro x hx
  have hcarrier : x ∈ K.space ↔ x ∈ convexHull ℝ (a : Set E) := by
    refine ⟨?_, fun hxa => K.convexHull_subset_space ha hxa⟩
    intro hxK
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp hxK
    have hba : b = a := by
      by_contra hne
      exact hx.2 (mem_iUnion₂.mpr ⟨b,
        Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hb, hne⟩, hxb⟩)
    exact hba ▸ hxb
  exact hcarrier.trans (by simpa only [affineSpan_convexHull] using hVaff x hx.1)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.EmbeddedFaceDimension
section
set_option maxHeartbeats 1200000
/-!
# Face dimensions through actual face-affine embeddings

An injective finite vertex image preserves cardinality and pulls back
whole cofaces. Dimension bounds belong to the actual target space.
See Hudson1969, pp.15--19 and rigidity017, sections1--2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- The actual target dimension bounds each original face of a
carrier-injective face-affine map. See rigidity017, section1. -/
theorem AffineOnFaces.face_card_le_of_injOn [FiniteDimensional ℝ F]
    (hf : K.AffineOnFaces f) (hi : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ Module.finrank ℝ F + 1 := by
  classical
  let L := hf.embeddedImage hi
  have hsL : s.image f ∈ L.faces :=
    (hf.image_mem_embeddedImage_iff hi (K.subset_space hs)).mpr hs
  have hcard := (L.indep hsL).card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have himage : (s.image f).card = s.card :=
    Finset.card_image_iff.mpr (hi.mono (K.subset_space hs))
  simpa only [Fintype.card_coe, himage] using hcard

/-- A whole image coface pulls back to an original coface with the
same vertex count and literal vertex image. See rigidity017, section1. -/
theorem AffineOnFaces.pullback_embeddedImage_coface [DecidableEq F]
    (hf : K.AffineOnFaces f) (hi : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    {t : Finset F} (ht : t ∈ (hf.embeddedImage hi).faces)
    (hst : s.image f ⊆ t) {n : ℕ} (htcard : t.card = n) :
    ∃ u ∈ K.faces, s ⊆ u ∧ u.card = n ∧ u.image f = t := by
  rw [hf.embeddedImage_faces] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu, ?_, ?_, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ :=
      Finset.mem_image.mp (hst (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    exact hi (K.subset_space hu hy) (K.subset_space hs hx) hyx ▸ hy
  · exact (Finset.card_image_iff.mpr (hi.mono (K.subset_space hu))).symm.trans htcard

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryCrossings
section
set_option maxHeartbeats 1200000
/-!
# Actual free crossings after the original branch operation

The literal face-affine planar parameter bounds each actual face and
constructs both exhaustive edge cofaces through its planar image. Whole
zero-face exclusion then gives a transverse triangle or a transverse
edge. Explicit affine coordinates and the checked two-ray map construct
the ambient crossing. Protected and boundary contacts remain separate.
See Dehn039 sections3--4.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open scoped BigOperators

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

private theorem actual_edge_cofaces
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : V3} (hps : p ∈ convexHull ℝ (s : Set V3))
    (hint : q p ∈ interior (q '' K.space)) :
    ∃ a b : Finset V3, a ∈ K.faces ∧ b ∈ K.faces ∧
      a.card = 3 ∧ b.card = 3 ∧ s ⊆ a ∧ s ⊆ b ∧ a ≠ b ∧
      ∀ t ∈ K.faces, s ⊆ t → t ⊆ a ∨ t ⊆ b := by
  classical
  let N := hq.embeddedImage hi
  have hN : N.faces.Finite := hq.embeddedImage_finite hi hK
  have hsN : s.image q ∈ N.faces :=
    (hq.image_mem_embeddedImage_iff hi (K.subset_space hs)).mpr hs
  have hcard : (s.image q).card = Module.finrank ℝ V2 := by
    rw [Finset.card_image_iff.mpr (hi.mono (K.subset_space hs)), hs2]
    simp [Module.finrank_prod]
  have hqp : q p ∈ convexHull ℝ (s.image q : Set V2) := by
    rw [Finset.coe_image, ← hq.image_convexHull hs]
    exact mem_image_of_mem q hps
  have hqpint : q p ∈ interior N.space := by
    rw [hq.embeddedImage_space hi]
    exact hint
  have hcount := N.faceLink_ncard_eq_two_of_hull_meets_interior
    hN hsN hcard ⟨q p, hqp, hqpint⟩
  rw [hq.ncard_embeddedImage_faceLink hi hs,
    K.ncard_faceLink_vertices_eq_cofaces, hs2] at hcount
  obtain ⟨a, b, hab, hset⟩ := ncard_eq_two.mp hcount
  have ha : a ∈ K.faces ∧ a.card = 3 ∧ s ⊆ a := by
    change a ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
    rw [hset]
    exact Or.inl rfl
  have hb : b ∈ K.faces ∧ b.card = 3 ∧ s ⊆ b := by
    change b ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
    rw [hset]
    exact Or.inr rfl
  refine ⟨a, b, ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2, hab, ?_⟩
  intro t ht hst
  have ht3 : t.card ≤ 3 := by
    simpa [Module.finrank_prod] using hq.face_card_le_of_injOn hi ht
  have ht2 := Finset.card_le_card hst
  by_cases he : t.card = 2
  · have hst' : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    exact Or.inl (hst' ▸ ha.2.2)
  · have hmem : t ∈ {u | u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} := ⟨ht, by omega, hst⟩
    rw [hset] at hmem
    exact hmem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
      (fun h => Or.inr (h ▸ Finset.Subset.rfl))

private theorem signed_edge_vertices
    (K : SimplicialComplex ℝ V3) {s : Finset V3} (hs : s ∈ K.faces)
    (hs2 : s.card = 2) (ell : V3 →L[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : ell p = 0) (hne : ∃ v ∈ s, ell v ≠ 0) :
    ∃ u v : V3, u ≠ v ∧ s = {u, v} ∧ ell u < 0 ∧ 0 < ell v ∧
      p ∈ segment ℝ u v := by
  classical
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  obtain ⟨w, hw, _hsum, hval⟩ :=
    (K.indep hs).exists_positive_weights_of_mem_intrinsicInterior hp
  have hwu := hw u (hsuv.symm ▸ Finset.mem_insert_self _ _)
  have hwv := hw v (hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hbalance : w u * ell u + w v * ell v = 0 := by
    have h := congrArg ell hval
    simpa only [hsuv, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul, hpzero] using h
  have hn : ell u ≠ 0 ∨ ell v ≠ 0 := by
    obtain ⟨z, hz, hzero⟩ := hne
    simp only [hsuv, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun h => Or.inl (h ▸ hzero)) (fun h => Or.inr (h ▸ hzero))
  have hpseg : p ∈ segment ℝ u v := by
    simpa only [hsuv, Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hp
  by_cases hu : ell u < 0
  · have hv : 0 < ell v := by
      by_contra h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hwv.le (le_of_not_gt h)
      have h1 := mul_neg_of_pos_of_neg hwu hu
      linarith
    exact ⟨u, v, huv, hsuv, hu, hv, hpseg⟩
  · have hv : ell v < 0 := by
      by_contra h
      have hu0 : 0 ≤ ell u := le_of_not_gt hu
      have hv0 : 0 ≤ ell v := le_of_not_gt h
      rcases hn with hn | hn
      · have h1 := mul_pos hwu (lt_of_le_of_ne hu0 (Ne.symm hn))
        have h0 := mul_nonneg hwv.le hv0
        linarith
      · have h1 := mul_pos hwv (lt_of_le_of_ne hv0 (Ne.symm hn))
        have h0 := mul_nonneg hwu.le hu0
        linarith
    have hu' : 0 < ell u := by
      by_contra h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hwu.le (le_of_not_gt h)
      have h1 := mul_neg_of_pos_of_neg hwv hv
      linarith
    exact ⟨v, u, huv.symm, hsuv.trans (Finset.pair_comm _ _), hv, hu',
      (segment_symm ℝ u v) ▸ hpseg⟩

private theorem height_edge_coordinates
    (ell : V3 →L[ℝ] ℝ) {u v p : V3} (hu : ell u < 0) (hv : 0 < ell v)
    (hp : p ∈ segment ℝ u v) (hpzero : ell p = 0) :
    ∃ F : C3 ≃ᴬ[ℝ] V3, F 0 = p ∧
      (∀ z, ell (F z) = z.2) ∧ F.symm u = ((0, 0), ell u) ∧
      F.symm v = ((0, 0), ell v) := by
  have hgap : ell v - ell u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
  let d : V3 := (ell v - ell u)⁻¹ • (v - u)
  have hd : ell d = 1 := by
    simp only [d, map_smul, map_sub, smul_eq_mul, inv_mul_cancel₀ hgap]
  have hell : ell.toLinearMap ≠ 0 := by
    intro h
    have h0 : ell d = 0 := by
      change ell.toLinearMap d = 0
      rw [h]
      rfl
    linarith
  have hker : Module.finrank ℝ ell.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    have hdim : Module.finrank ℝ V3 = 3 := by simp
    change Module.finrank ℝ ell.ker + 1 = Module.finrank ℝ V3 at h
    omega
  let e : V2 ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hker])
  let L : C3 →ₗ[ℝ] V3 :=
    (ell.ker.subtype.comp e.toLinearMap).comp (LinearMap.fst ℝ V2 ℝ) +
      (LinearMap.snd ℝ V2 ℝ).smulRight d
  have hL (z : C3) : L z = (e z.1 : V3) + z.2 • d := rfl
  have hheight (z : C3) : ell (L z) = z.2 := by
    have he0 : ell (e z.1 : V3) = 0 := (e z.1).property
    rw [hL, map_add, map_smul, he0, hd]
    simp
  have hi : Function.Injective L := by
    intro x y hxy
    have hlast : x.2 = y.2 := (hheight x).symm.trans ((congrArg ell hxy).trans (hheight y))
    have hfirst : (e x.1 : V3) = e y.1 := by
      have heq : (e x.1 : V3) + y.2 • d = (e y.1 : V3) + y.2 • d := by
        simpa only [hL, hlast] using hxy
      exact add_right_cancel heq
    exact Prod.ext (e.injective (Subtype.ext hfirst)) hlast
  have hsurj : Function.Surjective L := by
    intro x
    let y : ell.ker := ⟨x - ell x • d, by
      change ell (x - ell x • d) = 0
      rw [map_sub, map_smul, hd]
      simp⟩
    refine ⟨(e.symm y, ell x), ?_⟩
    rw [hL, e.apply_symm_apply]
    change x - ell x • d + ell x • d = x
    abel
  let A := (LinearEquiv.ofBijective L ⟨hi, hsurj⟩).toContinuousLinearEquiv
  let F := A.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 p)
  have hF (z : C3) : F z = L z + p := add_comm _ _
  have hFp : F 0 = p := by rw [hF, map_zero, zero_add]
  have hFpheight (z : C3) : ell (F z) = z.2 := by
    rw [hF, map_add, hpzero, add_zero, hheight]
  obtain ⟨t, _ht, htp⟩ := (segment_eq_image_lineMap ℝ u v).subset hp
  have hvalue : u + t • (v - u) = p := by
    rw [AffineMap.lineMap_apply_module] at htp
    calc
      u + t • (v - u) = (1 - t) • u + t • v := by module
      _ = p := htp
  have htvalue : t * (ell v - ell u) = -ell u := by
    have h := congrArg ell hvalue
    rw [map_add, map_smul, map_sub, hpzero] at h
    change ell u + t * (ell v - ell u) = 0 at h
    linarith
  have htdiv : t = -ell u * (ell v - ell u)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff hgap).mpr htvalue
  have haxis (r : ℝ) : F ((0, 0), r) = r • d + p := by
    rw [hF, hL]
    change (e (0 : V2) : V3) + r • d + p = r • d + p
    rw [map_zero]
    change (0 : V3) + r • d + p = r • d + p
    rw [zero_add]
  have haxisu : F ((0, 0), ell u) = u := by
    rw [haxis, ← hvalue, htdiv]
    dsimp only [d]
    module
  have haxisv : F ((0, 0), ell v) = v := by
    calc
      F ((0, 0), ell v) = F ((0, 0), ell u) + (ell v - ell u) • d := by
        rw [haxis, haxis]
        module
      _ = u + (v - u) := by
        rw [haxisu]
        dsimp only [d]
        rw [smul_smul, mul_inv_cancel₀ hgap, one_smul]
      _ = v := by abel
  refine ⟨F, hFp, hFpheight, ?_, ?_⟩
  · exact (congrArg F.symm haxisu).symm.trans (F.symm_apply_apply _)
  · exact (congrArg F.symm haxisv).symm.trans (F.symm_apply_apply _)

private theorem triangle_height_crossing
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset V3} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (ell : V3 →L[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : ell p = 0) (hne : ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : OpenPartialHomeomorph V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  have hmax : ∀ t ∈ K.faces, s ⊆ t → t = s := by
    intro t ht hst
    exact (Finset.eq_of_subset_of_card_le hst (by simpa only [hs3] using hbound t ht)).symm
  obtain ⟨U, hU, hpU, hKU⟩ := K.exists_open_maximal_face_affine_germ hK hs hmax hp
  have hpP : p ∈ affineSpan ℝ (s : Set V3) :=
    convexHull_subset_affineSpan (s := (s : Set V3)) (intrinsicInterior_subset hp)
  obtain ⟨v, hv, hvzero⟩ := hne
  obtain ⟨F, hFzero, hFell, hFplane⟩ :=
    (affineSpan ℝ (s : Set V3)).exists_centered_height_plane_coordinates (by simp)
      (K.finrank_faceDirection_of_card hs hs3) ell.toAffineMap
      ⟨v, subset_affineSpan ℝ _ hv, p, hpP, by
        change ell v ≠ ell p
        rwa [hpzero]⟩ hpP
  let S : C3 ≃L[ℝ] C3 := {
    toFun := fun z => ((z.2, z.1.2), z.1.1)
    invFun := fun z => ((z.2, z.1.2), z.1.1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let A := F.symm.trans S.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let H := A.toHomeomorph.toOpenPartialHomeomorphOfImageEq
    (O ∩ U) (hO.inter hU) (A '' (O ∩ U)) rfl
  refine ⟨H, ⟨hpO, hpU⟩, fun _ hx => hx.1, ?_,
    locallyPiecewiseAffineOn_affine A.toContinuousAffineMap H.open_source,
    locallyPiecewiseAffineOn_affine A.symm.toContinuousAffineMap H.open_target, ?_, ?_⟩
  · change S (F.symm p) = 0
    rw [← hFzero, F.symm_apply_apply, map_zero]
  · intro x hx
    change x ∈ K.space ↔ (F.symm x).2 = 0
    exact (hKU x hx.2).trans (by simpa only [F.apply_symm_apply] using hFplane (F.symm x))
  · intro x _
    change ell x = (F.symm x).1.1
    have hh := hFell (F.symm x)
    change ell (F (F.symm x)) = ell p + (F.symm x).1.1 at hh
    simpa only [F.apply_symm_apply, hpzero, zero_add] using hh

private theorem edge_height_crossing
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (ell : V3 →L[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : ell p = 0) (hne : ∃ v ∈ s, ell v ≠ 0)
    (hint : q p ∈ interior (q '' K.space))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : OpenPartialHomeomorph V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  classical
  obtain ⟨u, v, _huv, hsuv, hu, hv, hpseg⟩ :=
    signed_edge_vertices K hs hs2 ell hp hpzero hne
  obtain ⟨a, b, ha, hb, ha3, hb3, hsa, hsb, hab, hcofaces⟩ :=
    actual_edge_cofaces K hK hq hi hs hs2 (intrinsicInterior_subset hp) hint
  obtain ⟨U, hU, hpU, hKU⟩ :=
    K.exists_open_two_coface_carrier_germ hK hs ha hb hcofaces hp
  obtain ⟨F, hFzero, hFell, hFu, hFv⟩ := height_edge_coordinates ell hu hv hpseg hpzero
  obtain ⟨w, hws, hwa⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsa, by omega⟩
  obtain ⟨z, hzs, hzb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsb, by omega⟩
  have haxis (r : ℝ) : F ((0, 0), r) ∈ affineSpan ℝ (s : Set V3) := by
    rw [hsuv, Finset.coe_pair]
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(r - ell u) / (ell v - ell u), ?_⟩
    apply F.symm.injective
    have hline : F.symm (AffineMap.lineMap u v ((r - ell u) / (ell v - ell u))) =
        AffineMap.lineMap (F.symm u) (F.symm v) ((r - ell u) / (ell v - ell u)) :=
      F.symm.toAffineEquiv.apply_lineMap _ _ _
    rw [hline, hFu, hFv, F.symm_apply_apply]
    have hgap : ell v - ell u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
    ext <;> simp only [AffineMap.lineMap_apply_module, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero]
    field_simp [hgap]
    ring
  have hnonzero {t : Finset V3} (ht : t ∈ K.faces) {r : V3}
      (hrs : r ∉ s) (hrt : insert r s = t) : (F.symm r).1 ≠ 0 := by
    intro hr
    have hrspan : r ∈ affineSpan ℝ (s : Set V3) := by
      have he : F ((0, 0), (F.symm r).2) = r := by
        change F ((0 : V2), (F.symm r).2) = r
        rw [← hr]
        exact F.apply_symm_apply r
      exact he ▸ haxis (F.symm r).2
    have hrt' : r ∈ t := hrt ▸ Finset.mem_insert_self r s
    have hst : s ⊆ t := hrt ▸ Finset.subset_insert r s
    have himage : Subtype.val '' {x : t | (x : V3) ∈ s} = (s : Set V3) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hst hx⟩, hx, rfl⟩
    exact hrs ((K.indep ht).mem_affineSpan_iff ⟨r, hrt'⟩
      {x : t | (x : V3) ∈ s} |>.mp (himage.symm ▸ hrspan))
  have hw := hnonzero ha hws hwa
  have hz := hnonzero hb hzs hzb
  have hFhull (S : Set V3) : F.symm '' convexHull ℝ S =
      convexHull ℝ (F.symm '' S) := F.symm.toAffineEquiv.toAffineMap.image_convexHull S
  have hcoord (r : V3) : F.symm '' convexHull ℝ (↑(insert r s) : Set V3) =
      convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v), F.symm r} : Set C3) := by
    rw [hFhull]
    simp only [Finset.coe_insert, hsuv, Finset.coe_singleton, image_insert_eq,
      image_singleton, hFu, hFv]
    congr 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have habs : a ∩ b = s := by
    have hle : (a ∩ b).card ≤ 2 := by
      by_contra hn
      have he : a ∩ b = a :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hab' : a ⊆ b := he ▸ Finset.inter_subset_right
      exact hab (Finset.eq_of_subset_of_card_le hab' (by omega))
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hsa hsb) (by omega)).symm
  have haxisHull : F.symm '' convexHull ℝ (s : Set V3) ⊆ {x : C3 | x.1 = 0} := by
    rw [hFhull]
    simp only [hsuv, Finset.coe_pair, image_insert_eq, image_singleton, hFu, hFv]
    apply convexHull_min
    · rintro x (rfl | rfl) <;> rfl
    · exact (convex_singleton (0 : V2)).linear_preimage (LinearMap.fst ℝ V2 ℝ)
  have hback {t : Finset V3} {x : C3}
      (hx : x ∈ F.symm '' convexHull ℝ (t : Set V3)) :
      F x ∈ convexHull ℝ (t : Set V3) := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [F.apply_symm_apply] using hy
  have hinter (x : C3)
      (hxa : x ∈ convexHull ℝ ({(0, ell u), (0, ell v), F.symm w} : Set C3))
      (hxb : x ∈ convexHull ℝ ({(0, ell u), (0, ell v), F.symm z} : Set C3)) :
      x.1 = 0 := by
    have hxA : F x ∈ convexHull ℝ (a : Set V3) := hwa ▸ hback ((hcoord w).symm.subset hxa)
    have hxB : F x ∈ convexHull ℝ (b : Set V3) := hzb ▸ hback ((hcoord z).symm.subset hxb)
    have hxS : F x ∈ convexHull ℝ (s : Set V3) := by
      rw [← habs, Finset.coe_inter, ← K.convexHull_inter_convexHull ha hb]
      exact ⟨hxA, hxB⟩
    exact haxisHull ⟨F x, hxS, F.symm_apply_apply x⟩
  obtain ⟨T, hTzero, hTO, hT0, hTPL, hTlast, hTwhole⟩ :=
    exists_vertical_triangle_pair_crossing_chart hw hz hu hv
      (F.symm w).2 (F.symm z).2 hinter
      (F.symm.toHomeomorph.isOpenMap _ (hO.inter hU))
      ⟨p, ⟨hpO, hpU⟩, by
        change F.symm p = 0
        rw [← hFzero, F.symm_apply_apply]⟩
  let H := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans T
  have hsource (x : V3) : x ∈ H.source ↔ F.symm x ∈ T.source := by
    change x ∈ univ ∩ F.symm ⁻¹' T.source ↔ _
    exact and_iff_right (mem_univ x)
  have hOsource {x : V3} (hx : x ∈ H.source) : x ∈ O ∩ U := by
    obtain ⟨y, hy, he⟩ := hTO ((hsource x).mp hx)
    exact F.symm.injective he ▸ hy
  refine ⟨H, (hsource p).mpr (by rw [← hFzero, F.symm_apply_apply]; exact hTzero),
    fun _ hx => (hOsource hx).1, ?_, ?_, ?_, ?_, ?_⟩
  · change T (F.symm p) = 0
    rw [← hFzero, F.symm_apply_apply, hT0]
  · exact hTPL.1.comp
      (locallyPiecewiseAffineOn_affine F.symm.toContinuousAffineMap isOpen_univ)
  · exact ((locallyPiecewiseAffineOn_affine F.toContinuousAffineMap isOpen_univ).comp
      hTPL.2).mono H.open_target (fun _ hx => ⟨hx.1, mem_univ _⟩)
  · intro x hx
    change x ∈ K.space ↔ (T (F.symm x)).1.1 = 0
    rw [hKU x (hOsource hx).2, ← hTwhole _ ((hsource x).mp hx)]
    have hmem (t : Finset V3) :
        F.symm x ∈ F.symm '' convexHull ℝ (t : Set V3) ↔
          x ∈ convexHull ℝ (t : Set V3) := F.symm.injective.mem_set_image
    change x ∈ convexHull ℝ (a : Set V3) ∪ convexHull ℝ (b : Set V3) ↔
      F.symm x ∈ convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v), F.symm w} : Set C3) ∪
        convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v), F.symm z} : Set C3)
    rw [← hcoord w, ← hcoord z, hwa, hzb]
    exact (or_congr (hmem a) (hmem b)).symm
  · intro x hx
    change ell x = (T (F.symm x)).2
    rw [hTlast _ ((hsource x).mp hx)]
    simpa only [F.apply_symm_apply] using hFell (F.symm x)

private theorem free_point_height_crossing
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {p : V3} (hp : p ∈ K.space)
    (hpzero : ell p = 0) (hint : q p ∈ interior (q '' K.space))
    (hfaces : ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set V3) →
      ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : OpenPartialHomeomorph V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  classical
  obtain ⟨s, hs, hps⟩ := K.exists_face_intrinsicInterior_of_finite hK hp
  have hbound (t : Finset V3) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    simpa [Module.finrank_prod] using hq.face_card_le_of_injOn hi ht
  have hspos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hne := hfaces s hs (intrinsicInterior_subset hps)
  have hs1 : s.card ≠ 1 := by
    intro he
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he
    have hpv : p = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hps
    obtain ⟨x, hx, hnx⟩ := hne
    apply hnx
    rw [Finset.mem_singleton.mp hx, ← hpv]
    exact hpzero
  by_cases hs2 : s.card = 2
  · exact edge_height_crossing K hK hq hi hs hs2 ell hps hpzero hne hint hO hpO
  · exact triangle_height_crossing K hK hbound hs (by have := hbound s hs; omega)
      ell hps hpzero hne hO hpO

/- Public facade for the finite-scheduling consumer.  The imported private
constructor remains unchanged; this declaration only exposes its exact
crossing certificate to the released DoubleArc applications. -/
theorem exists_free_point_height_crossing
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {p : V3} (hp : p ∈ K.space)
    (hpzero : ell p = 0) (hint : q p ∈ interior (q '' K.space))
    (hfaces : ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set V3) →
      ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : OpenPartialHomeomorph V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  exact free_point_height_crossing K hK hq hi ell hp hpzero hint hfaces hO hpO

/-- A whole finite planar carrier has an ambient height-preserving crossing
at every interior zero point whose incident faces have a nonzero-height vertex.
The condition is geometric and does not require the point to lie in a free ball. -/
theorem exists_carrier_height_crossing
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {p : V3} (hp : p ∈ K.space)
    (hpzero : ell p = 0) (hint : q p ∈ interior (q '' K.space))
    (hfaces : ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set V3) →
      ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : OpenPartialHomeomorph V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 :=
  exists_free_point_height_crossing K hK hq hi ell hp hpzero hint hfaces hO hpO

open Classical in
/-- Construct whole ambient crossings on the canonical endpoint image
of the actual protected branch motion. Every face through a free zero
point, including singleton faces, has a nonzero-height vertex. Its
literal planar parameter then constructs the required exhaustive local
cofaces. The protected and boundary cases are not asserted.
See Dehn039 sections3--4. -/
theorem exists_repaired_free_branch_crossings
    (J K K₀ : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {P₀ : Set V3} {ρ ε : ℝ} (hball : ball (0 : V3) ρ ⊆ interior J.space)
    (hprotected : K₀.space = P₀) (hcollar : P₀ = K.space \ ball (0 : V3) ρ)
    (q : V3 → V2) (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (hint : ∀ x ∈ K.space, x ∈ interior J.space → q x ∈ interior (q '' K.space))
    (ell : V3 →L[ℝ] ℝ) (H : PLCarrierMotion J.space P₀ ε)
    (hH : K.AffineOnFaces (H.map 1))
    (hzero : ∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) → s ∈ K₀.faces) :
    ∃ A : SimplicialComplex ℝ V3,
      A.faces.Finite ∧ A.faces = (fun s => s.image (H.map 1)) '' K.faces ∧
      A.space = H.map 1 '' K.space ∧
      A.AffineOnFaces (q ∘ (H.map 1).symm) ∧
      InjOn (q ∘ (H.map 1).symm) A.space ∧
      ∀ p ∈ A.space, p ∈ ball (0 : V3) ρ → ell p = 0 →
        ∀ O : Set V3, IsOpen O → p ∈ O →
          ∃ T : OpenPartialHomeomorph V3 C3,
            p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
            LocallyPiecewiseAffineOn T T.source ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ x ∈ T.source, x ∈ A.space ↔ (T x).1.1 = 0) ∧
            ∀ x ∈ T.source, ell x = (T x).2 := by
  classical
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hH.embeddedImage hHi
  have hA : A.faces.Finite := hH.embeddedImage_finite hHi hK
  have hAs : A.space = H.map 1 '' K.space := hH.embeddedImage_space hHi
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ => (H.map 1).symm_apply_apply x
  have hparam := hH.comp_inverse_on_embeddedImage hq hHi hleft
  have hparami := hH.injOn_comp_inverse_on_embeddedImage hHi hi hleft
  have hparamimage : (q ∘ (H.map 1).symm) '' A.space = q '' K.space := by
    rw [hAs, image_image]
    congr 1
    funext x
    exact congrArg q ((H.map 1).symm_apply_apply x)
  have hinterior : H.map 1 '' interior J.space = interior J.space :=
    ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
  refine ⟨A, hA, hH.embeddedImage_faces hHi, hAs, hparam, hparami, ?_⟩
  intro p hp hpball hpzero O hO hpO
  have hpinv : (H.map 1).symm p ∈ K.space := by
    obtain ⟨x, hx, rfl⟩ := hAs.subset hp
    simpa only [(H.map 1).symm_apply_apply] using hx
  have hpint : (H.map 1).symm p ∈ interior J.space := by
    obtain ⟨x, hx, rfl⟩ := hinterior.symm.subset (hball hpball)
    simpa only [(H.map 1).symm_apply_apply] using hx
  have hparamint : (q ∘ (H.map 1).symm) p ∈
      interior ((q ∘ (H.map 1).symm) '' A.space) := by
    rw [hparamimage]
    exact hint _ hpinv hpint
  have hfree (s : Finset V3) (hs : s ∈ A.faces)
      (hps : p ∈ convexHull ℝ (s : Set V3)) : ∃ v ∈ s, ell v ≠ 0 := by
    by_contra hn
    have hz : ∀ v ∈ s, ell v = 0 := by
      intro v hv
      by_contra h
      exact hn ⟨v, hv, h⟩
    change s ∈ (hH.embeddedImage hHi).faces at hs
    rw [hH.embeddedImage_faces hHi] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have ht₀ : t ∈ K₀.faces := hzero t ht
      (fun v hv => hz _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
    rw [Finset.coe_image, ← hH.image_convexHull ht] at hps
    obtain ⟨x, hx, hxp⟩ := hps
    have hxP₀ : x ∈ P₀ := hprotected.subset (K₀.convexHull_subset_space ht₀ hx)
    have hxp' : x = p := (H.fixed_protected 1 x hxP₀).symm.trans hxp
    exact (hcollar.subset hxP₀).2 (hxp'.symm ▸ hpball)
  exact free_point_height_crossing A hA hparam hparami ell hp hpzero hparamint hfree hO hpO

end PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

open PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual original interior branch operation has ordinary ambient
crossings at every free zero point. The same endpoint complex supplies
all face incidences, and the current double relation is reconstructed
from the moved disk. The entire opposite branch, old support preimage,
marked rim and excluded class remain those of the original operation.
Protected contacts, boundary contacts, the selected tube and the surgery
words/count are separate. See Dehn039 sections3--4. -/
theorem Step.exists_original_free_branch_crossings
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (a b : D) (hab : a ≠ b) (haint : (a : V2) ∉ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (old.map a)) ∈ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
      (J A : SimplicialComplex ℝ V3) (ρ : ℝ)
      (G : I → t.Carrier ≃ₜ t.Carrier) (new : StageMarkedDisk t R Fmark base Jgroup),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ W ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      J.faces.Finite ∧ J.space ⊆ Q.target ∧ 0 < ρ ∧
      ball (0 : V3) ρ ⊆ interior J.space ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
      Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
      (∀ u, EqOn (G u) id w.left.source) ∧
      (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
      (∀ u k l, (t.charts k).symm.trans
        ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ x, new.map x = G 1 (old.map x)) ∧ new.rim = old.rim ∧
      HEq new.basepath old.basepath ∧ (∀ x : Rim, new.map x = old.map x) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
          (c (Q y)).2 = 0) ∧
      A.faces.Finite ∧
      A.space = (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧
      (∀ p ∈ A.space, p ∈ ball (0 : V3) ρ → (c p).2 = 0 →
        ∀ O : Set V3, IsOpen O → p ∈ O →
          ∃ T : OpenPartialHomeomorph V3 C3,
            p ∈ T.source ∧ T.source ⊆ O ∩ ball (0 : V3) ρ ∧ T p = 0 ∧
            LocallyPiecewiseAffineOn T T.source ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ x ∈ T.source, x ∈ A.space ↔ (T x).1.1 = 0) ∧
            ∀ x ∈ T.source, (c x).2 = (T x).2) ∧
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
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQinside, hQw, hQPL, hbranches, hplane,
    hJ, _hcv, hJQ, _hzeroJ, hρ, hball, _hP, _hP₀, _hPs, hP₀s,
    _hbB, _hzeroP, _hq, hqi, hqint, hR₀, _hR₀J, hKR, hKs, hqK,
    _hK₀K, hK₀s, _hL, _hLs, _hlinks, hwhole, _hδ, _hmargin, hmotions⟩ :=
    step.exists_original_protected_branch_operation he hF old a b hab haint hpair hW haW
  obtain ⟨H, hHaff, _hsign, _hzero, hfaces, _hposition,
    Kamb, Knew, _hKamb, _hKambs, _hKnew, _hKnews, _hK₀new,
    _hnewparam, _hnewparami, _hnewstars, _hnewlinks,
    G, new, hG, hGinv, hGzero, _hGB, hGout, _hGprotected, hGleft,
    hGfront, hGregion, hGPL, hnewmap, hrim, hpath, hrimvalues, himage,
    Z, E, first, hZ, hE, hZs, hEs, hfirst, hfirstinv, hfirstval⟩ := hmotions ε hε
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hK : K.faces.Finite := hR₀.subset hKR
  have hHi : K.AffineOnFaces (H.map 1) := fun s hs => hHaff s (hKR hs)
  have hcollar : P₀.space = K.space \ ball (0 : V3) ρ := by
    rw [hKs]
    exact hP₀s
  have hint (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space) :
      q x ∈ interior (q '' K.space) := by
    rw [hKs]
    exact hqint x (hKs.subset hx) hxJ
  obtain ⟨A, hA, _hAfaces, hAs, _hAparam, _hAparami, hcross⟩ :=
    exists_repaired_free_branch_crossings J K K₀ hK hball
    hK₀s hcollar q hqK (hqi.mono hKs.subset) hint ell H hHi
      (fun face hface hz => ((hfaces face hface).mp hz).1)
  have hleftimage : new.map '' D ∩ w.left.source = old.map '' D ∩ w.left.source := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have he : G 1 (old.map y) = x := (hnewmap y).symm.trans hyx
      have he' : old.map y = x := (G 1).injective (he.trans (hGleft 1 hx).symm)
      exact ⟨⟨y, hy, he'⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      refine ⟨⟨y, hy, ?_⟩, hx⟩
      exact (hnewmap y).trans (hGleft 1 hx)
  refine ⟨w, c, Q, J, A, ρ, G, new,
    ha, hb, haQ, hQzero, hQinside, hQw, hQPL, hbranches,
    hJ, hJQ, hρ, hball, hwhole, hG, hGinv, hGzero, hGout, hGleft,
    hGfront, hGregion, hGPL, hnewmap, hrim, hpath, hrimvalues, ?_, hA, ?_, ?_,
    Z, E, first, hZ, hE, hZs, hEs, hfirst, hfirstinv, hfirstval⟩
  · intro y hy
    rw [hleftimage]
    exact hplane y hy
  · rw [hAs, hKs, himage]
  · intro p hp hpball hpzero O hO hpO
    exact hcross p hp hpball hpzero (O ∩ ball 0 ρ) (hO.inter isOpen_ball) ⟨hpO, hpball⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.FaceData
section
set_option maxHeartbeats 1200000
/-!
# Geometric data of one marked surface face motion

Package the polyhedra, coordinate motion and original ambient family
constructed by the two original phase producers. The finite history
keeps these particular witnesses at every index. No record-producing
supplier is assumed by the actual assembly theorem.
See Hudson1969, Lemma4.6, Dehn032, sections4--6, and its reviewed
finite-assembly data supplement, sections1--4.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Actual output of one original boundary/interior face motion.
The literal current map, old prefix, successor, unchanged Step,
paired charts and retained open neighborhoods index all fields.
The two concrete phase producers construct this record; it is not
an additional geometric input. See Dehn032 finite-assembly supplement,
sections1--4. -/
structure MarkedSurfaceMotionData {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (j : V → t.Carrier)
    (Q : OpenPartialHomeomorph t.Carrier E)
    (B : OpenPartialHomeomorph s.Carrier E) (J : SimplicialComplex ℝ E)
    (U : K.faces → Set t.Carrier) (R Fmark : Set M) (boundary : Bool) where
  support : SimplicialComplex ℝ E
  source : SimplicialComplex ℝ E
  fixedSource : SimplicialComplex ℝ E
  targets : K₀.faces → SimplicialComplex ℝ E
  plane : AffineSubspace ℝ E
  support_finite : support.faces.Finite
  support_convex : Convex ℝ support.space
  support_subset : support.space ⊆ J.space
  support_upper : support.space ⊆ Q.target
  support_lower : support.space ⊆ B.target
  source_finite : source.faces.Finite
  protected_finite : fixedSource.faces.Finite
  source_space : source.space = Q '' (j '' K₁.space ∩ Q.source) ∩ support.space
  protected_space : fixedSource.space = Q '' (j '' K₀.space ∩ Q.source) ∩ support.space
  protected_subset : fixedSource.space ⊆ source.space
  source_subset : source.space ⊆ support.space
  active_supported : ∀ x ∈ K₁.space,
    x ∉ K₀.space → Q (j x) ∈ interior support.space
  frontier_protected : source.space ∩ frontier support.space ⊆ fixedSource.space
  targets_finite : ∀ a, (targets a).faces.Finite
  targets_space : ∀ a : K₀.faces,
    (targets a).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
      convexHull ℝ (a.val : Set V) ∩ B.source) ∩ support.space
  targets_card : ∀ a b, b ∈ (targets a).faces → b.card ≤ a.val.card
  subdivision : SimplicialComplex ℝ E
  freeComplex : SimplicialComplex ℝ E
  fixedComplex : SimplicialComplex ℝ E
  subdivision_finite : subdivision.faces.Finite
  subdivides : subdivision.IsSubdivision support
  free_le : freeComplex ≤ subdivision
  free_space : freeComplex.space = source.space
  fixed_le : fixedComplex ≤ freeComplex
  fixed_space : fixedComplex.space = fixedSource.space
  fixed_full : ∀ a ∈ freeComplex.faces,
    (∀ v ∈ a, v ∈ fixedComplex.vertices) → a ∈ fixedComplex.faces
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  coordinates : PLCarrierMotion support.space fixedSource.space epsilon
  endpoint_affine : subdivision.AffineOnFaces (coordinates.map 1)
  endpointImage : SimplicialComplex ℝ E
  endpointImage_finite : endpointImage.faces.Finite
  endpointImage_space : endpointImage.space = coordinates.map 1 '' source.space
  position : ∀ a b, b ∈ freeComplex.faces → b ∉ fixedComplex.faces →
    ∀ c, c ∈ (targets a).faces →
      affineSpan ℝ (coordinates.map 1 '' (b : Set E) ∪ (c : Set E)) = plane ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (coordinates.map 1 '' (b : Set E))))
          (convexHull ℝ (c : Set E))
  boundary_support : boundary = true → support.space = J.space
  boundary_plane : boundary = true →
    ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
      (plane : Set E) = {z | ell z = 0} ∧ plane.direction = ell.toAffineMap.linear.ker ∧
      source.space ⊆ plane ∧ (∀ a, (targets a).space ⊆ plane) ∧
      ∀ a z, ell (coordinates.map a z) = ell z
  interior_plane : boundary = false → plane = ⊤
  ambient : I → t.Carrier ≃ₜ t.Carrier
  continuous_ambient : Continuous (fun z : I × t.Carrier => ambient z.1 z.2)
  continuous_inverse : Continuous (fun z : I × t.Carrier => (ambient z.1).symm z.2)
  zero : ∀ x, ambient 0 x = x
  chart_formula : ∀ a, EqOn (ambient a) (Q.symm ∘ coordinates.map a ∘ Q) Q.source
  exterior : ∀ a, EqOn (ambient a) id (Q.symm '' support.space)ᶜ
  prefix_fixed : ∀ a, EqOn (ambient a) id (j '' K₀.space)
  region : ∀ a, (ambient a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  mark : ∀ a, (ambient a) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark
  frontier_fixed : boundary = false →
    ∀ a, EqOn (ambient a) id (frontier (t.projection ⁻¹' R))
  original_PL : ∀ a k l, (t.charts k).symm.trans
    ((ambient a).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid E
  original_inverse_PL : ∀ a k l, (t.charts k).symm.trans
    ((ambient a).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid E
  retained : ∀ a b, MapsTo (ambient a ∘ j) (convexHull ℝ (b.val : Set V)) (U b)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalFaceMotionData
section
set_option maxHeartbeats 1200000
/-!
# The actual geometric data retained at one original face step

Package the polyhedra, coordinate motion and original ambient family
constructed by the two original phase producers. The finite history
keeps these particular witnesses at every index. No record-producing
supplier is assumed by the actual assembly theorem.
See Hudson1969, Lemma4.6, Dehn032, sections4--6, and its reviewed
finite-assembly data supplement, sections1--4.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Actual output of one original boundary/interior face motion.
The literal current map, old prefix, successor, unchanged Step,
paired charts and retained open neighborhoods index all fields.
The two concrete phase producers construct this record; it is not
an additional geometric input. See Dehn032 finite-assembly supplement,
sections1--4. -/
abbrev FaceMotionData {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V2) (j : V2 → t.Carrier)
    (Q : OpenPartialHomeomorph t.Carrier V3)
    (B : OpenPartialHomeomorph s.Carrier V3) (J : SimplicialComplex ℝ V3)
    (U : K.faces → Set t.Carrier) (R Fmark : Set M) (boundary : Bool) :=
  MarkedSurfaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteChartFaceImage
section
set_option maxHeartbeats 1200000
/-!
# Exact clipped face images with their original dimension bounds

Construct the valid-chart image of an entire original source face
inside the closed coordinate carrier. Every target simplex has no
more vertices than that original source face, even when the chartwise
PL image overlaps or collapses. See Hudson1969, Lemma4.6, and Dehn032,
sections3 and6.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- The subcomplex induced by one actual face has exactly its whole
closed simplex as carrier. See Dehn032, section3. -/
theorem vertexSubcomplex_face_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) {σ : Finset E} (hσ : σ ∈ K.faces) :
    (K.vertexSubcomplex (σ : Set E)).space = convexHull ℝ (σ : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_space_iff.mp hx
    exact convexHull_mono (fun v hv => hτ.2 v hv) hxτ
  · intro hx
    exact mem_space_iff.mpr ⟨σ, ⟨hσ, fun _ hv => hv⟩, hx⟩

end Geometry.SimplicialComplex

namespace Geometry

/-- Construct the exact finite valid-chart image of an original
closed face in the retained coordinate carrier. All image faces
retain the original source-face cardinality bound. No image embedding
or dimension supplier is assumed. See Dehn032, sections3 and6. -/
theorem PolyhedralPLInCharts.exists_finite_face_chart_image
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    {σ : Finset E} (hσ : σ ∈ K.faces)
    (Q : OpenPartialHomeomorph X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ L : SimplicialComplex ℝ F, L.faces.Finite ∧
      L.space = Q '' (f '' convexHull ℝ (σ : Set E) ∩ Q.source) ∩ J.space ∧
      ∀ τ ∈ L.faces, τ.card ≤ σ.card := by
  classical
  let Kσ := K.vertexSubcomplex (σ : Set E)
  have hKσ : Kσ.faces.Finite := K.vertexSubcomplex_finite (σ : Set E) hK
  have hKσs : Kσ.space = convexHull ℝ (σ : Set E) := K.vertexSubcomplex_face_space hσ
  have hKσK : Kσ.space ⊆ K.space :=
    SimplicialComplex.space_subset_of_le (K.vertexSubcomplex_le (σ : Set E))
  have hfσ := hf.restrict_finite Kσ hKσ hKσK
  let : CompactSpace Kσ.space := isCompact_iff_compactSpace.mp
    (Kσ.isCompact_space_of_finite hKσ)
  let A : Set Kσ.space := (fun x => f x) ⁻¹' (Q.symm '' J.space)
  let O : Set Kσ.space := (fun x => f x) ⁻¹' Q.source
  have hcompact : IsCompact (Q.symm '' J.space) :=
    (J.isCompact_space_of_finite hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)
  have hA : IsCompact A :=
    (hcompact.isClosed.preimage hfσ.continuousOn.domRestrict).isCompact
  have hO : IsOpen O := Q.open_source.preimage hfσ.continuousOn.domRestrict
  have hAO : A ⊆ O := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hx
    change Q.symm y = f x at heq
    change f x ∈ Q.source
    rw [← heq]
    exact Q.map_target (hJQ hy)
  obtain ⟨N, V, hN, hNKσ, _, hAV, hVN, hNO⟩ :=
    Kσ.exists_relative_compact_polyhedral_neighborhood hKσ hA hO hAO
  have hNQ : MapsTo f N.space Q.source := by
    intro x hx
    exact hNO (show (⟨x, hNKσ hx⟩ : Kσ.space) ∈ Subtype.val ⁻¹' N.space from hx)
  have hfN := hf.restrict_finite N hN (hNKσ.trans hKσK)
  obtain ⟨T, hT, hTs, hcoords⟩ :=
    hfN.finitePiecewiseAffineOn_compatible_chart_finite_source N hN Q hQ hNQ
  have hTdim (τ : Finset E) (hτ : τ ∈ T.faces) : τ.card ≤ σ.card := by
    apply (T.indep hτ).card_le_card_of_subset_affineSpan
    intro x hx
    have hxN : x ∈ N.space := hTs.subset (T.subset_space hτ hx)
    exact convexHull_subset_affineSpan (s := (σ : Set E)) (hKσs.subset (hNKσ hxN))
  obtain ⟨B, hB, hBs, hBfaces⟩ := hcoords.exists_finite_triangulation_image hT
  have hBdim (τ : Finset F) (hτ : τ ∈ B.faces) : τ.card ≤ σ.card := by
    obtain ⟨s, hs, _, hcard⟩ := hBfaces τ hτ
    exact hcard.trans (hTdim s hs)
  obtain ⟨L, hL, hLs⟩ := B.exists_finite_triangulation_inter J hB hJ
  have hLexact : L.space =
      Q '' (f '' convexHull ℝ (σ : Set E) ∩ Q.source) ∩ J.space := by
    rw [hLs, hBs, hTs]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨⟨f x, ⟨mem_image_of_mem f (hKσs.subset (hNKσ hx)), hNQ hx⟩, rfl⟩, hz⟩
    · rintro ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hz⟩
      have hxKσ : x ∈ Kσ.space := hKσs.symm.subset hx
      have hxA : (⟨x, hxKσ⟩ : Kσ.space) ∈ A :=
        ⟨Q (f x), hz, Q.left_inv hfx⟩
      have hxN : x ∈ N.space :=
        hVN (mem_image_of_mem Subtype.val (hAV hxA))
      exact ⟨⟨x, hxN, rfl⟩, hz⟩
  have hLB : L.space ⊆ B.space := hLs.subset.trans inter_subset_left
  obtain ⟨R, P, hR, hRB, hP⟩ :=
    B.exists_subdivision_with_finite_full_polyhedra hB (fun _ : Unit => L)
      (fun _ => hL) (fun _ => hLB)
  refine ⟨P (), hR.subset (hP ()).1, (hP ()).2.1.trans hLexact, ?_⟩
  intro τ hτ
  obtain ⟨s, hs, hτs⟩ := hRB.face_subset τ ((hP ()).1 hτ)
  have hspan : (τ : Set F) ⊆ affineSpan ℝ (s : Set F) :=
    (subset_convexHull ℝ _).trans (hτs.trans (convexHull_subset_affineSpan _))
  exact (((P ()).indep hτ).card_le_card_of_subset_affineSpan hspan).trans (hBdim s hs)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FreeFaceCarrierBounds
section
set_option maxHeartbeats 1200000
/-!
# Bound produced free faces using their actual complete carriers

A face outside the protected subcomplex has its intrinsic interior
outside that entire carrier. If the remaining carrier lies in a closed
active image, density puts the whole free face in that image. A finite
affine cover then gives the actual source-face cardinality bound.
See Hudson1969, Lemma4.6, and Dehn032, section6.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- If the full carrier is covered by a subcomplex and a closed
active set, every face outside that subcomplex lies wholly in the
active set. No purity or fullness premise is needed.
See Dehn032, section6. -/
theorem free_face_hull_subset_closed_active
    (K P : SimplicialComplex ℝ E) (hPK : P ≤ K)
    {C : Set E} (hC : IsClosed C) (hcover : K.space ⊆ P.space ∪ C)
    {a : Finset E} (ha : a ∈ K.faces) (haP : a ∉ P.faces) :
    convexHull ℝ (a : Set E) ⊆ C := by
  have hrel : intrinsicInterior ℝ (convexHull ℝ (a : Set E)) ⊆ C := by
    intro x hx
    rcases hcover (K.convexHull_subset_space ha (intrinsicInterior_subset hx)) with hxP | hxC
    · obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp hxP
      exact False.elim (haP (P.down_closed hb
        (K.subset_of_mem_intrinsicInterior_face ha (hPK hb) hx hxb)
        (K.nonempty_of_mem_faces ha)))
    · exact hxC
  exact (convex_convexHull ℝ (a : Set E)).subset_closure_intrinsicInterior.trans
    (closure_minimal hrel hC)

/-- A whole simplex contained in a finite complex has cardinality
bounded by the largest face of that actual complex. The finite affine
cover argument works inside the simplex's own affine span.
See Dehn032, section6. -/
theorem face_card_le_of_hull_subset_finite_carrier
    (K L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {a : Finset E} (ha : a ∈ K.faces)
    (hsub : convexHull ℝ (a : Set E) ⊆ L.space)
    {n : ℕ} (hbound : ∀ b ∈ L.faces, b.card ≤ n) : a.card ≤ n := by
  let : Finite L.faces := hL.to_subtype
  have hcover : convexHull ℝ (a : Set E) ⊆
      ⋃ b : L.faces, (affineSpan ℝ (b.val : Set E) : Set E) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp (hsub hx)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, convexHull_subset_affineSpan (s := (b : Set E)) hxb⟩
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ha
  have hne : (convexHull ℝ (a : Set E)).Nonempty :=
    ⟨v, subset_convexHull ℝ (a : Set E) hv⟩
  obtain ⟨b, hb⟩ := Convex.exists_subset_affineSubspace_of_subset_iUnion
    (convex_convexHull ℝ (a : Set E)) hne
    (fun b : L.faces => affineSpan ℝ (b.val : Set E)) hcover
  exact ((K.indep ha).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ (a : Set E)).trans hb)).trans (hbound b.val b.property)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalFreeFaceBounds
section
set_option maxHeartbeats 1200000
/-!
# Bound every produced free face by the original active source face

Construct the exact finite clipped image of the actual active face.
The recorded successor is the whole prefix union that face, so every
produced free face lies in this closed image. Its cardinality is bounded
by the original source face using the finite affine cover theorem.
The actual produced faces and their position alternatives are unchanged.
See Hudson1969, Lemma4.6, and Dehn032, section6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual motion data and original current disk construct a
finite active image containing every whole free face. Each such face
has at most the original active face's number of vertices, without
changing the produced subdivision or its position alternatives.
See Dehn032, section6. -/
theorem FaceMotionData.exists_active_face_bound
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary) :
    ∃ L : SimplicialComplex ℝ V3,
      L.faces.Finite ∧
      L.space = Q '' (j '' convexHull ℝ (face : Set V2) ∩ Q.source) ∩
        motion.support.space ∧
      (∀ a ∈ L.faces, a.card ≤ face.card) ∧
      ∀ a ∈ motion.freeComplex.faces, a ∉ motion.fixedComplex.faces →
        convexHull ℝ (a : Set V3) ⊆ L.space ∧ a.card ≤ face.card := by
  obtain ⟨L, hL, hLs, hbound⟩ := hj.exists_finite_face_chart_image K hK hface Q hQ
    motion.support motion.support_finite motion.support_upper
  have hcover : motion.freeComplex.space ⊆ motion.fixedComplex.space ∪ L.space := by
    intro z hz
    have hzsource : z ∈ Q '' (j '' K₁.space ∩ Q.source) ∩ motion.support.space := by
      rw [← motion.source_space, ← motion.free_space]
      exact hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hjxQ⟩, hvalue⟩, hzsupport⟩ := hzsource
    rcases hsucc.subset hx with hxold | hxactive
    · left
      rw [motion.fixed_space, motion.protected_space]
      exact ⟨⟨j x, ⟨mem_image_of_mem j hxold, hjxQ⟩, hvalue⟩, hzsupport⟩
    · right
      rw [hLs]
      exact ⟨⟨j x, ⟨mem_image_of_mem j hxactive, hjxQ⟩, hvalue⟩, hzsupport⟩
  refine ⟨L, hL, hLs, hbound, ?_⟩
  intro a ha hnot
  have hsub := motion.freeComplex.free_face_hull_subset_closed_active
    motion.fixedComplex motion.fixed_le (L.isCompact_space_of_finite hL).isClosed
    hcover ha hnot
  exact ⟨hsub, motion.freeComplex.face_card_le_of_hull_subset_finite_carrier
    L hL ha hsub hbound⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalFaceComparisonTransport
section
set_option maxHeartbeats 1200000
/-!
# Retain the actual face comparison at the final endpoint

Whole-prefix agreement makes each entire original lower comparison
image literally unchanged. Whole-successor agreement carries the
actual coordinate motion formula to the final disk at every valid
source point in its support. No perturbation stability is used.
See Hudson1969, Lemma4.6, and Dehn032, sections4--7.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
  {Q : OpenPartialHomeomorph t.Carrier V3}
  {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
  {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}

/-- Whole-prefix agreement retains the complete clipped image of
every unchanged lower source face, including its chart-domain
restriction. See Dehn032, section4, and the finite-assembly
supplement, section5. -/
theorem FaceMotionData.targets_space_of_prefix_agreement
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    {jfinal : V2 → t.Carrier} (heq : EqOn jfinal j K₀.space)
    (a : K₀.faces) :
    (motion.targets a).space = B ''
      (((step.projection ∘ step.inclusion) ∘ jfinal) ''
        convexHull ℝ (a.val : Set V2) ∩ B.source) ∩ motion.support.space := by
  have himage : ((step.projection ∘ step.inclusion) ∘ jfinal) ''
      convexHull ℝ (a.val : Set V2) =
      ((step.projection ∘ step.inclusion) ∘ j) '' convexHull ℝ (a.val : Set V2) :=
    image_congr (fun x hx => congrArg (step.projection ∘ step.inclusion)
      (heq (K₀.convexHull_subset_space a.property hx)))
  rw [himage]
  exact motion.targets_space a

/-- At a valid original source point in the actual support,
whole-successor agreement retains the literal produced coordinate
motion in the final disk. All chart inverse identities are used
inside their full domains. See Dehn032, sections4--7. -/
theorem FaceMotionData.coordinate_of_successor_agreement
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    {jfinal : V2 → t.Carrier}
    (heq : EqOn jfinal (motion.ambient 1 ∘ j) K₁.space)
    {x : V2} (hx : x ∈ K₁.space) (hxQ : j x ∈ Q.source)
    (hxC : Q (j x) ∈ motion.support.space) :
    Q (jfinal x) = motion.coordinates.map 1 (Q (j x)) := by
  have hinside : motion.coordinates.map 1 (Q (j x)) ∈ motion.support.space :=
    (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  rw [heq hx]
  change Q (motion.ambient 1 (j x)) = motion.coordinates.map 1 (Q (j x))
  rw [motion.chart_formula 1 hxQ]
  exact Q.right_inv (motion.support_upper hinside)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FreeEndpointImageFace
section
set_option maxHeartbeats 1200000
/-!
# A free minimal face in the actual endpoint image

Use the embedded image of the unchanged produced complex, without
refining its faces. A point outside the fixed carrier lies in the
intrinsic interior of the image of a free original face. Affine
independence and exact vertex cardinality come from that image complex.
See Hudson1969, Lemma4.6, and Dehn032, sections6--7.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A point of the actual embedded affine image outside the entire
fixed carrier selects an unchanged free face whose image contains it
in intrinsic interior. Both affine independence and the exact vertex
count are retained. See Dehn032, sections6--7. -/
theorem AffineOnFaces.exists_free_endpoint_image_face
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {f : E → E} (hf : K.AffineOnFaces f) (hinj : InjOn f K.space)
    (P : SimplicialComplex ℝ E) (hfix : EqOn f id P.space)
    {w : E} (hw : w ∈ f '' K.space) (hnot : w ∉ P.space) :
    ∃ a : Finset E, a ∈ K.faces ∧ a ∉ P.faces ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (f '' (a : Set E))) ∧
      ∃ b : Finset E, (b : Set E) = f '' (a : Set E) ∧ b.card = a.card ∧
        AffineIndependent ℝ ((↑) : b → E) := by
  classical
  let L := hf.embeddedImage hinj
  have hwL : w ∈ L.space := by
    rw [hf.embeddedImage_space hinj]
    exact hw
  obtain ⟨b, hb, hwb⟩ := L.exists_face_intrinsicInterior_of_finite
    (hf.embeddedImage_finite hinj hK) hwL
  have hbind := L.indep hb
  rw [hf.embeddedImage_faces hinj] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have hwface : w ∈ intrinsicInterior ℝ (convexHull ℝ (f '' (a : Set E))) := by
    simpa only [Finset.coe_image] using hwb
  refine ⟨a, ha, ?_, hwface, a.image f, Finset.coe_image,
    Finset.card_image_iff.mpr (hinj.mono (K.subset_space ha)), hbind⟩
  intro haP
  have hwhull := intrinsicInterior_subset hwface
  rw [← hf.image_convexHull ha] at hwhull
  obtain ⟨x, hx, hfx⟩ := hwhull
  have hxP := P.convexHull_subset_space haP hx
  have hxw : x = w := (hfix hxP).symm.trans hfx
  exact hnot (hxw ▸ hxP)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineIntersectionRanks
section
set_option maxHeartbeats 1200000
/-!
# Rank consequences only at actual affine intersections

A real common point identifies the direction of an affine
intersection and removes the extra joining direction in the
affine union. Rank-nullity then gives the crossing dimension.
See Hudson1969, general position on p.90 and Lemma4.5;
Dehn029, section4, retains this nonemptiness requirement.
-/

set_option autoImplicit false

open Set Module

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- At a common point the ranks of the actual intersection
and affine join add to the two direction ranks. This statement
does not assign a dimension to an empty intersection.
See Dehn029, section4. -/
theorem finrank_inf_add_finrank_sup_of_mem
    (A B : AffineSubspace ℝ E) {x : E} (hxA : x ∈ A) (hxB : x ∈ B) :
    finrank ℝ (A ⊓ B).direction + finrank ℝ (A ⊔ B).direction =
      finrank ℝ A.direction + finrank ℝ B.direction := by
  rw [direction_inf_of_mem hxA hxB, direction_sup_eq_sup_direction hxA hxB, add_comm]
  exact Submodule.finrank_sup_add_finrank_inf_eq A.direction B.direction

/-- Full affine span at an actual intersection gives the exact
ambient rank equation used for PL crossings. See Dehn029,
section4. -/
  theorem finrank_inf_add_ambient_of_mem_of_sup_top
    (A B : AffineSubspace ℝ E) {x : E} (hxA : x ∈ A) (hxB : x ∈ B)
  (hAB : A ⊔ B = ⊤) :
    finrank ℝ (A ⊓ B).direction + finrank ℝ E =
      finrank ℝ A.direction + finrank ℝ B.direction := by
  have h := A.finrank_inf_add_finrank_sup_of_mem B hxA hxB
  rw [hAB] at h
  rw [direction_top] at h
  simpa only [finrank_top] using h

/-- If the directions are too small to meet with full affine
span, the whole convex hulls are disjoint. This conclusion is
derived by assuming a real common point, not by subtracting
natural-number dimensions. See Dehn029, section4. -/
theorem disjoint_convexHulls_of_span_top_of_rank_lt
    {s t : Set E} (hspan : affineSpan ℝ (s ∪ t) = ⊤)
    (hrank : finrank ℝ (affineSpan ℝ s).direction +
      finrank ℝ (affineSpan ℝ t).direction < finrank ℝ E) :
    Disjoint (convexHull ℝ s) (convexHull ℝ t) := by
  apply Set.disjoint_left.mpr
  intro x hxs hxt
  have hxA := convexHull_subset_affineSpan (s := s) hxs
  have hxB := convexHull_subset_affineSpan (s := t) hxt
  have hAB : affineSpan ℝ s ⊔ affineSpan ℝ t = ⊤ := by
    rw [← span_union]
    exact hspan
  have h := (affineSpan ℝ s).finrank_inf_add_ambient_of_mem_of_sup_top
    (affineSpan ℝ t) hxA hxB hAB
  omega

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalPositionIntersectionFaces
section
set_option maxHeartbeats 1200000
/-!
# Actual faces and the exact rank equation at a free intersection

The actual endpoint image selects an unchanged free source face.
The actual old comparison complex selects its target face. At their
common point the retained position alternative forces the full affine
join, so the nonempty-intersection rank equation applies literally.
See Hudson1969, Lemma4.6, and Dehn032, sections6--7.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- An actual free point common to the endpoint source and an old
comparison image produces two actual intrinsic-interior faces, the
full affine join and its exact nonempty-intersection rank equation.
No dimension is assigned to an empty intersection and no source
refinement changes the retained position alternatives.
See Dehn032, sections6--7. -/
theorem FaceMotionData.exists_position_faces_at_intersection
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (old : K₀.faces) {w : V3}
    (hsource : w ∈ motion.coordinates.map 1 '' motion.source.space)
    (hfree : w ∉ motion.fixedSource.space)
    (htarget : w ∈ (motion.targets old).space) :
    ∃ a b : Finset V3,
      a ∈ motion.freeComplex.faces ∧ a ∉ motion.fixedComplex.faces ∧
      b ∈ (motion.targets old).faces ∧
      w ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set V3))) ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) =
        motion.plane ∧
      b.card ≤ old.val.card ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
        (a.card - 1) + (b.card - 1) := by
  have hfinite : motion.freeComplex.faces.Finite :=
    motion.subdivision_finite.subset motion.free_le
  have haff : motion.freeComplex.AffineOnFaces (motion.coordinates.map 1) :=
    fun a ha => motion.endpoint_affine a (motion.free_le ha)
  have hfix : EqOn (motion.coordinates.map 1) id motion.fixedComplex.space :=
    fun z hz => motion.coordinates.fixed_protected 1 z (motion.fixed_space.subset hz)
  have hwimage : w ∈ motion.coordinates.map 1 '' motion.freeComplex.space := by
    rw [motion.free_space]
    exact hsource
  have hwfree : w ∉ motion.fixedComplex.space :=
    fun hw => hfree (motion.fixed_space.subset hw)
  obtain ⟨a, ha, ha0, hwa, aimage, haimage, hcard, hind⟩ :=
    SimplicialComplex.AffineOnFaces.exists_free_endpoint_image_face hfinite haff
      (motion.coordinates.map 1).injective.injOn motion.fixedComplex hfix hwimage hwfree
  obtain ⟨b, hb, hwb⟩ := (motion.targets old).exists_face_intrinsicInterior_of_finite
    (motion.targets_finite old) htarget
  have hspan : affineSpan ℝ
      (motion.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = motion.plane := by
    rcases motion.position old a ha ha0 b hb with hspan | hdis
    · exact hspan
    · exact False.elim (Set.disjoint_left.mp hdis hwa (intrinsicInterior_subset hwb))
  have hacard : a.card = (a.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr (motion.freeComplex.nonempty_of_mem_faces ha)
    omega
  have hbcard : b.card = (b.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr ((motion.targets old).nonempty_of_mem_faces hb)
    omega
  have hrange : range ((↑) : aimage → V3) =
      motion.coordinates.map 1 '' (a : Set V3) := Subtype.range_coe.trans haimage
  have harank : Module.finrank ℝ
      (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3))).direction = a.card - 1 := by
    rw [direction_affineSpan]
    have h := hind.finrank_vectorSpan (n := a.card - 1)
      (show Fintype.card aimage = (a.card - 1) + 1 by
        simpa only [Fintype.card_coe] using hcard.trans hacard)
    rw [hrange] at h
    exact h
  have hbrank : Module.finrank ℝ (affineSpan ℝ (b : Set V3)).direction = b.card - 1 :=
    (motion.targets old).finrank_faceDirection_of_card hb hbcard
  have hjoin : affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊔
      affineSpan ℝ (b : Set V3) = motion.plane := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have hrank := AffineSubspace.finrank_inf_add_finrank_sup_of_mem
    (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)))
    (affineSpan ℝ (b : Set V3))
      (convexHull_subset_affineSpan (s := motion.coordinates.map 1 '' (a : Set V3))
        (intrinsicInterior_subset hwa))
      (convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hwb))
  rw [hjoin, harank, hbrank] at hrank
  exact ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, motion.targets_card old b hb, hrank⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalFinalFaceIntersection
section
set_option maxHeartbeats 1200000
/-!
# Actual final source points supply the retained intersection ranks

The active point lies outside the whole old prefix. Upper injectivity
and fixed coordinate protection keep its endpoint outside the complete
protected carrier. Whole-prefix and successor agreement identify the
actual final lower pair with the retained coordinate comparison.
Both source-face cardinality bounds are constructed from those images.
See Hudson1969, Lemma4.6, and Dehn032, sections4--7.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- A pair of actual final projected points, with the active point
outside the complete earlier prefix, supplies the retained two-face
comparison and exact rank equation. The motion and its images are the
particular witnesses already constructed in the finite history.
See Dehn032, sections4--7. -/
theorem FaceMotionData.exists_final_intersection_faces
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j jfinal : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hji : InjOn j K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    {B : OpenPartialHomeomorph s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (hold : EqOn jfinal j K₀.space)
    (hnext : EqOn jfinal (motion.ambient 1 ∘ j) K₁.space)
    {x y : V2} (hx : x ∈ convexHull ℝ (face : Set V2)) (hxold : x ∉ K₀.space)
    (hxQ : j x ∈ Q.source)
    (old : K₀.faces) (hy : y ∈ convexHull ℝ (old.val : Set V2))
    (hxy : step.projection (step.inclusion (jfinal x)) =
      step.projection (step.inclusion (jfinal y))) :
    ∃ a b : Finset V3,
      a ∈ motion.freeComplex.faces ∧ a ∉ motion.fixedComplex.faces ∧
      b ∈ (motion.targets old).faces ∧
      Q (jfinal x) ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set V3))) ∧
      B (step.projection (step.inclusion (jfinal y))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      a.card ≤ face.card ∧ b.card ≤ old.val.card ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) =
        motion.plane ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
        (a.card - 1) + (b.card - 1) := by
  have hxnext : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxC : Q (j x) ∈ motion.support.space :=
    interior_subset (motion.active_supported x hxnext hxold)
  have hxK : x ∈ K.space := K.convexHull_subset_space hface hx
  let w := Q (jfinal x)
  have hwcoord : w = motion.coordinates.map 1 (Q (j x)) :=
    motion.coordinate_of_successor_agreement hnext hxnext hxQ hxC
  have hwC : w ∈ motion.support.space := by
    rw [hwcoord]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have hfinalpoint : jfinal x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext hxnext).trans (motion.chart_formula 1 hxQ)
  have hfinalQ : jfinal x ∈ Q.source := by
    rw [hfinalpoint]
    apply Q.map_target
    apply motion.support_upper
    rw [← hwcoord]
    exact hwC
  have hsource : w ∈ motion.coordinates.map 1 '' motion.source.space := by
    refine ⟨Q (j x), ?_, hwcoord.symm⟩
    rw [motion.source_space]
    exact ⟨⟨j x, ⟨mem_image_of_mem j hxnext, hxQ⟩, rfl⟩, hxC⟩
  have hfree : w ∉ motion.fixedSource.space := by
    intro hwfixed
    have hfixed : motion.coordinates.map 1 w = w :=
      motion.coordinates.fixed_protected 1 w hwfixed
    have hsame : Q (j x) = w := (motion.coordinates.map 1).injective
      (hwcoord.symm.trans hfixed.symm)
    rw [motion.protected_space] at hwfixed
    obtain ⟨⟨z, ⟨⟨xold, hxoldK, rfl⟩, hjoldQ⟩, hvalue⟩, _⟩ := hwfixed
    have hjx : j x = j xold := Q.injOn hxQ hjoldQ (hsame.trans hvalue.symm)
    have hxx : x = xold := hji hxK
      (SimplicialComplex.space_subset_of_le hK₀ hxoldK) hjx
    exact hxold (hxx.symm ▸ hxoldK)
  have hcommon : w = B (step.projection (step.inclusion (jfinal y))) := by
    change Q (jfinal x) = B (step.projection (step.inclusion (jfinal y)))
    rw [hval, hxy]
  have htarget : w ∈ (motion.targets old).space := by
    rw [motion.targets_space_of_prefix_agreement hold old]
    refine ⟨⟨step.projection (step.inclusion (jfinal y)), ?_, hcommon.symm⟩, hwC⟩
    refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ jfinal) hy, ?_⟩
    have hyB := hmaps hfinalQ
    change step.projection (step.inclusion (jfinal x)) ∈ B.source at hyB
    rwa [hxy] at hyB
  obtain ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, hbcard, hrank⟩ :=
    motion.exists_position_faces_at_intersection old hsource hfree htarget
  obtain ⟨L, _, _, _, hbound⟩ :=
    motion.exists_active_face_bound hK hface hsucc hj hQ
  refine ⟨a, b, ha, ha0, hb, hwa, ?_, (hbound a ha ha0).2, hbcard, hspan, hrank⟩
  rw [← hcommon]
  exact hwb

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.SurfaceState
section
set_option maxHeartbeats 1200000
/-!
# The actual proper surface retained at every finite face stage

The state records only the current original-atlas surface and its full
embedding, region, rim, mark and retained-neighborhood properties.
Applying an actually constructed face motion proves each property
for its literal endpoint composite. See Dehn032 finite-assembly
supplement, section4.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- An actual current surface on the fixed full source complex.
Initial data construct the first state; the actual face motion below
constructs every successor. No position assertion is a state field.
See Dehn032 finite-assembly supplement, section4. -/
structure MarkedSurfaceState (t : Stage e S f r C) (K : SimplicialComplex ℝ V)
    (U : K.faces → Set t.Carrier) (R Fmark : Set M) (rimSet : Set V) where
  map : V → t.Carrier
  original_PL : PolyhedralPLInCharts t.charts map K.space
  embedding : IsEmbedding (fun x : K.space => map x)
  region : MapsTo map K.space (t.projection ⁻¹' R)
  proper : ∀ x ∈ K.space,
    map x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ rimSet
  mark : MapsTo map (rimSet) (t.projection ⁻¹' Fmark)
  retained : ∀ a : K.faces, MapsTo map (convexHull ℝ (a.val : Set V)) (U a)

/-- The next state is the literal composite with the actual ambient
endpoint. Each whole-source and whole-rim property follows from that
same motion, including original PL regularity and every retained
neighborhood. See Dehn032 finite-assembly supplement, section4. -/
def MarkedSurfaceState.move {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {rimSet : Set V}
    (state : MarkedSurfaceState t K U R Fmark rimSet)
    {Q : OpenPartialHomeomorph t.Carrier E}
    {B : OpenPartialHomeomorph s.Carrier E} {J : SimplicialComplex ℝ E}
    {boundary : Bool}
    (motion : MarkedSurfaceMotionData step K K₀ K₁ state.map Q B J U R Fmark boundary) :
    MarkedSurfaceState t K U R Fmark rimSet where
  map := motion.ambient 1 ∘ state.map
  original_PL := state.original_PL.comp_chart_homeomorph K hK (motion.ambient 1)
    t.cover (motion.original_PL 1)
  embedding := (motion.ambient 1).isEmbedding.comp state.embedding
  region := by
    intro x hx
    change state.map x ∈ (motion.ambient 1) ⁻¹' (t.projection ⁻¹' R)
    rw [motion.region]
    exact state.region hx
  proper := by
    intro x hx
    have hfront : (motion.ambient 1) ⁻¹' frontier (t.projection ⁻¹' R) =
        frontier (t.projection ⁻¹' R) := by
      rw [(motion.ambient 1).preimage_frontier, motion.region]
    exact (Set.ext_iff.mp hfront (state.map x)).trans (state.proper x hx)
  mark := by
    intro x hx
    change state.map x ∈ (motion.ambient 1) ⁻¹' (t.projection ⁻¹' Fmark)
    rw [motion.mark]
    exact state.mark hx
  retained := motion.retained 1

/-- The complete source map, including values outside the source
carrier, is the actual endpoint composite. See Dehn032 finite-assembly
supplement, section4. -/
theorem MarkedSurfaceState.move_map {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {rimSet : Set V}
    (state : MarkedSurfaceState t K U R Fmark rimSet)
    {Q : OpenPartialHomeomorph t.Carrier E}
    {B : OpenPartialHomeomorph s.Carrier E} {J : SimplicialComplex ℝ E}
    {boundary : Bool}
    (motion : MarkedSurfaceMotionData step K K₀ K₁ state.map Q B J U R Fmark boundary) :
    (state.move hK motion).map = motion.ambient 1 ∘ state.map := rfl

end Geometry.OriginalPLTower
end
