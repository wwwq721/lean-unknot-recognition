-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.SphereConnectivity
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02

export Poincare.Topology (exists_contDiff_approx_preserving_value exists_sphere_point_not_normalized_range sphere_genLoop_homotopic_const_of_avoids sphere_genLoop_homotopic_const_of_dim_lt sphere_homotopyGroup_subsingleton_of_dim_lt sphere_simplyConnectedSpace_of_two_lt_finrank)

end PoincareMT.Proofs.M02
end

-- PoincareLib.Topology.Homotopy.Sphere.SphereDiskExtension
section
/-!
# Disk fillings from vanishing homotopy groups

Collapse the boundary of a cube to obtain a sphere, descend a based
nullhomotopy, and descend its cone to a closed disk. The cube quotient
argument was reviewed against the same-task `M02/CubeSphere` construction;
the disk filling and its boundary equation are constructed here independently.
-/

set_option autoImplicit false

open Set Metric
open scoped Topology unitInterval

universe u v

namespace Poincare.Topology

noncomputable section

theorem exists_cube_ball_coordinates (n : Nat) :
    ∃ e : (Fin n → unitInterval) ≃ₜ closedBall (0 : Fin n → ℝ) 1,
      ∀ t, t ∈ Cube.boundary (Fin n) ↔ ‖(e t : Fin n → ℝ)‖ = 1 := by
  let a (t : Fin n → unitInterval) : Fin n → ℝ := fun i => 2 * (t i : ℝ) - 1
  have ha (t : Fin n → unitInterval) : a t ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> dsimp [a] <;> linarith [(t i).property.1, (t i).property.2]
  have hb (z : closedBall (0 : Fin n → ℝ) 1) (i : Fin n) :
      ((z.val i + 1) / 2) ∈ Icc (0 : ℝ) 1 := by
    have hzi := (norm_le_pi_norm z.val i).trans (mem_closedBall_zero_iff.mp z.property)
    rw [Real.norm_eq_abs, abs_le] at hzi
    constructor <;> linarith [hzi.1, hzi.2]
  let e : (Fin n → unitInterval) ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
    { toFun := fun t => ⟨a t, ha t⟩
      invFun := fun z i => ⟨(z.val i + 1) / 2, hb z i⟩
      left_inv := by intro t; funext i; apply Subtype.ext; dsimp [a]; ring
      right_inv := by intro z; apply Subtype.ext; funext i; dsimp [a]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i =>
        ((((continuous_apply i).comp continuous_subtype_val).add
          continuous_const).div_const 2).subtype_mk _ }
  refine ⟨e, fun t => ?_⟩
  have hle : ‖(e t : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (e t).property
  constructor
  · rintro ⟨i, hi | hi⟩ <;> apply le_antisymm hle
    · have h := norm_le_pi_norm (e t : Fin n → ℝ) i
      change ‖2 * (t i : ℝ) - 1‖ ≤ _ at h
      simpa [hi] using h
    · have h := norm_le_pi_norm (e t : Fin n → ℝ) i
      change ‖2 * (t i : ℝ) - 1‖ ≤ _ at h
      norm_num [hi] at h ⊢
      exact h
  · intro hnorm
    by_contra h
    have hlt : ‖(e t : Fin n → ℝ)‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i
      have h0 : (t i : ℝ) ≠ 0 := fun hi => h ⟨i, Or.inl (Subtype.ext hi)⟩
      have h1 : (t i : ℝ) ≠ 1 := fun hi => h ⟨i, Or.inr (Subtype.ext hi)⟩
      change ‖2 * (t i : ℝ) - 1‖ < 1
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [lt_of_le_of_ne (t i).property.1 h0.symm,
        lt_of_le_of_ne (t i).property.2 h1]
    exact hlt.ne hnorm

theorem exists_open_complement_quotient
    {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (U : Set K) (hU : IsOpen U) (hne : Uᶜ.Nonempty) :
    ∃ q : C(K, OnePoint U), _root_.Topology.IsQuotientMap q ∧
      ∀ a b, q a = q b ↔ a = b ∨ (a ∉ U ∧ b ∉ U) := by
  classical
  let q (x : K) : OnePoint U := if h : x ∈ U then (⟨x, h⟩ : U) else OnePoint.infty
  have hcont : Continuous q := by
    apply continuous_def.mpr
    intro V hV
    by_cases hv : OnePoint.infty ∈ V
    · have heq : q ⁻¹' V = (Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' V)ᶜ)ᶜ := by
        ext x
        by_cases hx : x ∈ U <;> simp [q, hx, hv]
      rw [heq]
      exact (((OnePoint.isOpen_def.mp hV).1 hv).image continuous_subtype_val).isClosed.isOpen_compl
    · have heq : q ⁻¹' V = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' V) := by
        ext x
        by_cases hx : x ∈ U <;> simp [q, hx, hv]
      rw [heq]
      exact hU.isOpenMap_subtype_val _ (OnePoint.isOpen_def.mp hV).2
  have hsurj : Function.Surjective q := by
    intro z
    induction z using OnePoint.rec with
    | infty => obtain ⟨x, hx⟩ := hne; exact ⟨x, by simp [q, show x ∉ U from hx]⟩
    | coe x => exact ⟨x.val, by simp [q, x.property]⟩
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  refine ⟨⟨q, hcont⟩, .of_surjective_continuous hsurj hcont, ?_⟩
  intro a b
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · simp [q, ha, hb]
  · have hab : a ≠ b := fun h => hb (h ▸ ha)
    simp [q, ha, hb, hab]
  · have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
    simp [q, ha, hb, hab]
  · simp [q, ha, hb]

theorem exists_cube_boundary_sphere_quotient (n : Nat) :
    ∃ q : C((Fin (n + 1) → unitInterval),
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      _root_.Topology.IsQuotientMap q ∧
      ∀ a b, q a = q b ↔ a = b ∨
        (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))) := by
  let E := Fin (n + 1) → ℝ
  obtain ⟨e, he⟩ := exists_cube_ball_coordinates (n + 1)
  let U : Set (closedBall (0 : E) 1) := {z | (z : E) ∈ ball 0 1}
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have hboundary (t : Fin (n + 1) → unitInterval) : e t ∉ U ↔ t ∈ Cube.boundary _ := by
    change ¬ (e t : E) ∈ ball 0 1 ↔ _
    rw [mem_ball_zero_iff]
    rw [not_lt, he t]
    exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.mp (e t).property) h,
      fun h => h.ge⟩
  have hne : Uᶜ.Nonempty :=
    ⟨e (fun _ => 0), (hboundary _).mpr ⟨0, Or.inl rfl⟩⟩
  obtain ⟨q, hq, hfiber⟩ := exists_open_complement_quotient U hU hne
  let hball : U ≃ₜ ball (0 : E) 1 :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, ball_subset_closedBall z.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let hspace : U ≃ₜ E := hball.trans (Homeomorph.unitBall (E := E)).symm
  let hsphere : OnePoint U ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    hspace.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp [E]))
  let Q : C((Fin (n + 1) → unitInterval),
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    (hsphere : C(_, _)).comp (q.comp (e : C(_, _)))
  refine ⟨Q, .of_surjective_continuous
    (hsphere.surjective.comp (hq.surjective.comp e.surjective)) Q.continuous, ?_⟩
  intro a b
  change hsphere (q (e a)) = hsphere (q (e b)) ↔ _
  rw [hsphere.injective.eq_iff, hfiber, e.injective.eq_iff, hboundary, hboundary]

theorem sphere_map_nullhomotopic_of_pi_trivial
    {Y : Type v} [TopologicalSpace Y] (n : Nat)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y))
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Y)) :
    f.Nullhomotopic := by
  obtain ⟨q, hq, hfiber⟩ := exists_cube_boundary_sphere_quotient n
  let zero : Fin (n + 1) → unitInterval := fun _ => 0
  have hz : zero ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  let y := f (q zero)
  let p : GenLoop (Fin (n + 1)) Y y :=
    ⟨f.comp q, fun z h => congrArg f ((hfiber z zero).mpr (Or.inr ⟨h, hz⟩))⟩
  obtain ⟨H⟩ : GenLoop.Homotopic p (GenLoop.const : GenLoop (Fin (n + 1)) Y y) :=
    Quotient.exact ((hpi y).elim (⟦p⟧ : HomotopyGroup.Pi (n + 1) Y y) ⟦GenLoop.const⟧)
  let Q : C(unitInterval × (Fin (n + 1) → unitInterval),
      unitInterval × sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    ⟨fun z => (z.1, q z.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : _root_.Topology.IsQuotientMap Q := by
    apply _root_.Topology.IsQuotientMap.of_surjective_continuous _ Q.continuous
    rintro ⟨t, x⟩
    obtain ⟨z, rfl⟩ := hq.surjective x
    exact ⟨(t, z), rfl⟩
  have hfactor : Function.FactorsThrough H.toHomotopy.toContinuousMap Q := by
    rintro ⟨t, a⟩ ⟨s, b⟩ h
    have htime : t = s := congrArg Prod.fst h
    have hab : q a = q b := congrArg Prod.snd h
    subst s
    rcases (hfiber a b).mp hab with rfl | ⟨ha, hb⟩
    · rfl
    · exact (H.eq_fst t ha).trans ((GenLoop.boundary p a ha).trans
        ((GenLoop.boundary p b hb).symm.trans (H.eq_fst t hb).symm))
  let G := hQ.lift H.toHomotopy.toContinuousMap hfactor
  have hG (t : unitInterval) (a : Fin (n + 1) → unitInterval) : G (t, q a) = H (t, a) :=
    DFunLike.congr_fun (hQ.lift_comp H.toHomotopy.toContinuousMap hfactor) (t, a)
  refine ⟨y, ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro x
    obtain ⟨a, rfl⟩ := hq.surjective x
    exact (hG 0 a).trans (H.apply_zero a)
  · intro x
    obtain ⟨a, rfl⟩ := hq.surjective x
    exact (hG 1 a).trans (H.apply_one a)

/-- Radial normalization transports unit spheres along a linear homeomorphism. -/
def unitSphereHomeomorph
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 := by
  have hn (x : sphere (0 : E) 1) : ‖e x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, e.map_eq_zero_iff]
    exact ne_zero_of_mem_sphere one_ne_zero x
  have hm (x : sphere (0 : F) 1) : ‖e.symm x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, e.symm.map_eq_zero_iff]
    exact ne_zero_of_mem_sphere one_ne_zero x
  refine
    { toFun := fun x => ⟨‖e x‖⁻¹ • e x, ?_⟩
      invFun := fun x => ⟨‖e.symm x‖⁻¹ • e.symm x, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · simp [norm_smul, hn x]
  · simp [norm_smul, hm x]
  · intro x
    apply Subtype.ext
    simp [map_smul, norm_smul, smul_smul, mem_sphere_zero_iff_norm.mp x.property, hn x]
  · intro x
    apply Subtype.ext
    simp [map_smul, norm_smul, smul_smul, mem_sphere_zero_iff_norm.mp x.property, hm x]
  · apply Continuous.subtype_mk
    exact ((e.continuous.comp continuous_subtype_val).norm.inv₀ hn).smul
      (e.continuous.comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact ((e.symm.continuous.comp continuous_subtype_val).norm.inv₀ hm).smul
      (e.symm.continuous.comp continuous_subtype_val)

/-- A nullhomotopy on a unit sphere descends to its closed disk. -/
theorem exists_disk_extension_of_nullhomotopic
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {Y : Type v} [TopologicalSpace Y]
    (f : C(sphere (0 : E) 1, Y)) (hf : f.Nullhomotopic) :
    ∃ F : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, F ⟨x.val, sphere_subset_closedBall x.property⟩ = f x := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  let Q : C(unitInterval × sphere (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun z => ⟨(z.1 : ℝ) • z.2.val, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1,
        mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
      exact z.1.property.2⟩, by fun_prop⟩
  have hnorm (z : unitInterval × sphere (0 : E) 1) : ‖(Q z : E)‖ = z.1 := by
    simp only [Q, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1, mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
  have hsurj : Function.Surjective Q := by
    intro z
    by_cases hz : (z : E) = 0
    · obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := E).mpr zero_le_one
      refine ⟨(0, ⟨x, hx⟩), Subtype.ext ?_⟩
      simpa [Q] using hz.symm
    · have hn : ‖(z : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let t : unitInterval := ⟨‖(z : E)‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
      let x : sphere (0 : E) 1 := ⟨‖(z : E)‖⁻¹ • z.val, by
        simp [norm_smul, hn]⟩
      refine ⟨(t, x), Subtype.ext ?_⟩
      simp [Q, t, x, smul_smul, hn]
  have hQ : _root_.Topology.IsQuotientMap Q :=
    .of_surjective_continuous hsurj Q.continuous
  have hfactor : Function.FactorsThrough H.symm.toContinuousMap Q := by
    rintro ⟨t, a⟩ ⟨s, b⟩ hab
    have htime : t = s := Subtype.ext
      ((hnorm (t, a)).symm.trans ((congrArg (fun z : closedBall (0 : E) 1 => ‖z.val‖) hab).trans
        (hnorm (s, b))))
    subst s
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht
      subst t
      exact (H.symm.apply_zero a).trans (H.symm.apply_zero b).symm
    · have hsmul : (t : ℝ) • a.val = (t : ℝ) • b.val := congrArg Subtype.val hab
      have heq : a = b := Subtype.ext ((smul_right_injective E ht) hsmul)
      subst b
      rfl
  let F := hQ.lift H.symm.toContinuousMap hfactor
  refine ⟨F, fun x => ?_⟩
  have h := DFunLike.congr_fun (hQ.lift_comp H.symm.toContinuousMap hfactor) (1, x)
  change F (Q (1, x)) = H.symm (1, x) at h
  have hx : Q (1, x) = ⟨x.val, sphere_subset_closedBall x.property⟩ :=
    Subtype.ext (by simp [Q])
  rw [hx] at h
  exact h.trans (H.symm.apply_one x)

/-- Vanishing of the appropriate homotopy group fills every characteristic sphere. -/
theorem exists_characteristic_disk_extension
    {Y : Type v} [TopologicalSpace Y] (n : Nat)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y))
    (f : C(sphere (0 : Fin (n + 2) → ℝ) 1, Y)) :
    ∃ F : C(closedBall (0 : Fin (n + 2) → ℝ) 1, Y),
      ∀ x : sphere (0 : Fin (n + 2) → ℝ) 1,
        F ⟨x.val, sphere_subset_closedBall x.property⟩ = f x := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ≃ₜ
      sphere (0 : Fin (n + 2) → ℝ) 1 := unitSphereHomeomorph
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 2) => ℝ))
  have hf := sphere_map_nullhomotopic_of_pi_trivial n hpi (f.comp (e : C(_, _)))
  let einv : C(sphere (0 : Fin (n + 2) → ℝ) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := ⟨e.symm, e.symm.continuous⟩
  have h := hf.comp_left einv
  have heq : (f.comp (e : C(_, _))).comp einv = f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)
  rw [heq] at h
  exact exists_disk_extension_of_nullhomotopic f h

end

end Poincare.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.SphereDiskExtension
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (exists_cube_ball_coordinates exists_open_complement_quotient exists_cube_boundary_sphere_quotient sphere_map_nullhomotopic_of_pi_trivial unitSphereHomeomorph exists_disk_extension_of_nullhomotopic exists_characteristic_disk_extension)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Spheres.Mathlib.InteriorSphereLinks
section
/-!
# The complete interior vertex link has its actual sphere model

Restrict the constructed closed-star PL ball model to its whole marked
rim, then use the compatible convex-frontier model. M02 supplies the
proved sphere connectivity and radial norm change. See Cairns
pp. 801--802, Hudson pp. 58--63 and Dehn derivation 015.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry

local notation "V3" => (Fin 3 → ℝ)

/-- The actual unit sphere in the original supremum norm has the
cover-lifting properties transported from M02's Euclidean sphere.
See Dehn derivation 015. -/
theorem unitThreeSphere_lifting_properties :
    SimplyConnectedSpace (sphere (0 : V3) 1) ∧
      LocallyPathConnectedSpace (sphere (0 : V3) 1) := by
  let c : V3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := PoincareMT.Proofs.M02.Topology.unitSphereHomeomorph c
  let : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    PoincareMT.Proofs.M02.sphere_simplyConnectedSpace_of_two_lt_finrank (by simp)
  let : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin 2))
      (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact ⟨H.toHomotopyEquiv.simplyConnectedSpace,
    H.isOpenEmbedding.locallyPathConnectedSpace⟩

namespace SimplicialComplex

/-- An actual interior vertex has a sphere model on its entire link.
The marked-rim equation of the constructed closed-star ball is retained
through restriction. See Dehn derivation 015. -/
theorem exists_faceLink_singleton_sphere_homeomorph_of_interior
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {p : V3} (hp : p ∈ K.vertices) (hint : p ∈ interior K.space) :
    Nonempty ((K.faceLink {p}).space ≃ₜ sphere (0 : V3) 1) := by
  classical
  obtain ⟨hrim, C, hC, hcv, hne, e, _, heb⟩ :=
    K.isFinitePLBallPair_closedStar_of_interior hK hp hint (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_, hb, _⟩ := hC.exists_compatible_unitBall_models hcv hne
  let H := (e.restrictSubsets hrim hC.isClosed.frontier_subset heb).trans hb
  rw [faceLink_singleton_eq_link]
  exact ⟨H⟩

/-- The complete actual interior vertex link has both hypotheses for
based lifting through an arbitrary actual cover. See derivation 015. -/
theorem faceLink_singleton_lifting_properties_of_interior
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {p : V3} (hp : p ∈ K.vertices) (hint : p ∈ interior K.space) :
    SimplyConnectedSpace (K.faceLink {p}).space ∧
      LocallyPathConnectedSpace (K.faceLink {p}).space := by
  obtain ⟨H⟩ := K.exists_faceLink_singleton_sphere_homeomorph_of_interior hK hp hint
  let : SimplyConnectedSpace (sphere (0 : V3) 1) := unitThreeSphere_lifting_properties.1
  let : LocallyPathConnectedSpace (sphere (0 : V3) 1) := unitThreeSphere_lifting_properties.2
  exact ⟨H.toHomotopyEquiv.simplyConnectedSpace,
    H.isOpenEmbedding.locallyPathConnectedSpace⟩

end SimplicialComplex

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Spheres.OriginalInteriorLinkSphere
section
/-!
# A sphere model of the full original interior vertex link

The literal original inverse model locates the chart image in the
ambient interior. The actual closed-star ball and complete link
homeomorphism then give the sphere model back on the original complex.
See Cairns pp. 801--802, Hudson pp. 58--63 and Dehn derivation 015.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The entire original interior vertex link has an actual sphere
homeomorphism. The ambient dimension is that of the original chart,
independently of the finite graph model's dimension. See derivation 015. -/
theorem exists_faceLink_sphere_homeomorph_of_original_interior_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpfront : (g p : X) ∉ frontier R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    Nonempty ((K.faceLink {p}).space ≃ₜ Metric.sphere (0 : V3) 1) := by
  classical
  let a : E → V3 := fun z => B (g z)
  let S := K.closedStar p
  have hpface : {p} ∈ K.faces := K.mem_vertices.mp hp
  have hsS : {p} ∈ S.faces := ⟨hpface, by simpa using hpface⟩
  have hpS : p ∈ S.space := S.subset_space hsS (Finset.mem_singleton_self p)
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
  have hpJ : a p ∈ J.vertices := by
    apply J.mem_vertices.mpr
    have hsJ := (hface.image_mem_embeddedImage_iff hinj (S.subset_space hsS)).mpr hsS
    simpa only [Finset.image_singleton] using hsJ
  have hintJ : a p ∈ interior J.space := by
    rw [hface.embeddedImage_space hinj]
    exact hint
  have hmodelJ : Nonempty
      ((J.faceLink (({p} : Finset E).image a)).space ≃ₜ Metric.sphere (0 : V3) 1) := by
    rw [Finset.image_singleton]
    exact J.exists_faceLink_singleton_sphere_homeomorph_of_interior hJ hpJ hintJ
  obtain ⟨hmodel⟩ := hmodelJ
  have hmodelS : Nonempty ((S.faceLink {p}).space ≃ₜ Metric.sphere (0 : V3) 1) :=
    ⟨(hface.faceLinkHomeomorphEmbeddedImage hinj hS hsS).trans hmodel⟩
  have hSl : S.faceLink {p} = K.faceLink {p} := by
    change (K.closedStar p).faceLink {p} = K.faceLink {p}
    rw [← K.closedFaceStar_singleton_eq_closedStar]
    exact K.closedFaceStar_faceLink_of_subset (Finset.Subset.refl _)
  rwa [hSl] at hmodelS

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalVertexLinkModels
section
/-!
# Original frontier marks select actual full vertex-link models

The unchanged marked model and whole original chart stars produce
boundary-link contractions and interior-link sphere homeomorphisms.
See Dehn derivation 015.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The literal original boundary criterion selects an actual
contraction or sphere model on each complete original vertex link.
Both constructions consume the original charts. See derivation 015. -/
theorem original_chart_stars_vertex_link_models
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : SimplicialComplex ℝ E)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ p ∈ K.vertices,
      (p ∈ A.space → ContractibleSpace (K.faceLink {p}).space) ∧
      (p ∉ A.space →
        Nonempty ((K.faceLink {p}).space ≃ₜ Metric.sphere (0 : V3) 1)) := by
  intro p hp
  obtain ⟨B, hsource, hface, hregion⟩ := hstars p hp
  constructor
  · intro hpA
    exact contractibleSpace_faceLink_of_original_boundary_chart K hK H g hg hp
      ((hboundary p (K.vertices_subset_space hp)).mpr hpA) B hsource hface hregion
  · intro hpA
    exact exists_faceLink_sphere_homeomorph_of_original_interior_chart K hK H g hg hp
      (fun h => hpA ((hboundary p (K.vertices_subset_space hp)).mp h)) B hsource hface hregion

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coverings.Mathlib.CoverSections
section
/-!
# Actual sections and injectivity of connected coverings

Lift an actual contraction or the identity on a simply connected base.
Uniqueness of lifts makes a connected covering with a section injective.
See Hatcher, Algebraic Topology, Proposition 1.30 p. 60 and pp. 68--70,
and Dehn derivation 015.
-/

set_option autoImplicit false

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Lift the reversed actual contraction from a chosen fiber point.
No local path connectedness of the contractible base is required.
See Hatcher Proposition 1.30 and Dehn derivation 015. -/
theorem exists_continuous_section_of_contractible [ContractibleSpace X]
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    ∃ s : C(X, E), ∀ x, p (s x) = x := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  let f : C(X, E) := ContinuousMap.const X y₀
  have hzero : ∀ x, H.symm (0, x) = p (f x) :=
    fun x => (H.symm.apply_zero x).trans hy₀.symm
  let G := hp.liftHomotopy H.symm.toContinuousMap f hzero
  let s : C(X, E) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨s, fun x => ?_⟩
  exact (congrFun (hp.liftHomotopy_lifts H.symm.toContinuousMap f hzero) (1, x)).trans
    (H.symm.apply_one x)

/-- Lift the actual identity of a simply connected, locally path
connected base with a chosen fiber point. See Dehn derivation 015. -/
theorem exists_continuous_section_of_simplyConnected
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    ∃ s : C(X, E), ∀ x, p (s x) = x := by
  classical
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  obtain ⟨s, ⟨_, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ y₀ hy₀
  exact ⟨s, fun x => congrFun hs x⟩

/-- Two actual lifts of the covering projection agree on the whole
connected total space once a continuous section supplies a common
point. The projection is therefore injective. See derivation 015. -/
theorem injective_of_continuous_section [PreconnectedSpace E]
    (hp : IsCoveringMap p) (s : C(X, E)) (hs : ∀ x, p (s x) = x) (x₀ : X) :
    Function.Injective p := by
  have heq : (fun y => s (p y)) = id := by
    apply hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (a := s x₀)
    · exact funext fun y => hs (p y)
    · exact congrArg s (hs x₀)
  have hinverse : Function.LeftInverse s p := fun y => congrFun heq y
  exact hinverse.injective

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.SimplicialCocycleConnected
section
/-!
# Connectedness of the actual nontrivial cocycle cover

A continuous Boolean labeling has a locally constant false-sheet count
on the original connected base. A nonconstant labeling therefore picks
exactly one sheet in every fiber. Constancy along the full open stars
turns these sheets into a vertex potential for the original cocycle.
See Hatcher, Algebraic Topology, pp. 68--70, and Dehn derivation 005.
-/

set_option autoImplicit false

open Set

namespace PreAbstractSimplicialComplex.ModTwoEdgeCocycle

variable {ι : Type*} [Fintype ι] {A : PreAbstractSimplicialComplex ι}

private def falseCount (a b : Bool) : ℕ :=
  (if a = false then 1 else 0) + (if b = false then 1 else 0)

private theorem falseCount_zero {a b : Bool} :
    falseCount a b = 0 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem falseCount_one {a b : Bool} :
    falseCount a b = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem falseCount_two {a b : Bool} :
    falseCount a b = 2 ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

private theorem zmodTwo_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem falseCount_add (f : ZMod 2 → Bool) (a : ZMod 2) :
    falseCount (f (0 + a)) (f (1 + a)) = falseCount (f 0) (f 1) := by
  rcases zmodTwo_cases a with rfl | rfl
  · simp only [add_zero]
  · rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
    exact Nat.add_comm _ _

private theorem constant_of_count_zero (f : ZMod 2 → Bool)
    (h : falseCount (f 0) (f 1) = 0) (b : ZMod 2) : f b = true := by
  rcases zmodTwo_cases b with rfl | rfl
  · exact (falseCount_zero.mp h).1
  · exact (falseCount_zero.mp h).2

private theorem constant_of_count_two (f : ZMod 2 → Bool)
    (h : falseCount (f 0) (f 1) = 2) (b : ZMod 2) : f b = false := by
  rcases zmodTwo_cases b with rfl | rfl
  · exact (falseCount_two.mp h).1
  · exact (falseCount_two.mp h).2

private theorem existsUnique_false_of_count_one (f : ZMod 2 → Bool)
    (h : falseCount (f 0) (f 1) = 1) : ∃! b, f b = false := by
  have hne := falseCount_one.mp h
  cases h0 : f 0 with
  | false =>
    refine ⟨0, h0, ?_⟩
    intro b hb
    rcases zmodTwo_cases b with rfl | rfl
    · rfl
    · exact (hne (h0.trans hb.symm)).elim
  | true =>
    have h1 : f 1 = false := by
      cases hval : f 1 with
      | false => rfl
      | true => exact (hne (h0.trans hval.symm)).elim
    refine ⟨1, h1, ?_⟩
    intro b hb
    rcases zmodTwo_cases b with rfl | rfl
    · cases h0.symm.trans hb
    · rfl

/-- One entire actual sheet over a vertex star, using the original
bundle trivialization and subspace topology. See Dehn derivation 005. -/
noncomputable def sheet (c : A.ModTwoEdgeCocycle) (i : ι) (b : ZMod 2) :
    C(A.openVertexStar i, c.bundle.TotalSpace) where
  toFun q := (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, b)
  continuous_toFun := continuous_subtype_val.comp
    ((c.bundle.localTriv i).sourceHomeomorphBaseSetProd.symm.continuous.comp
      (continuous_id.prodMk continuous_const))

private def fiberFalseCount (c : A.ModTwoEdgeCocycle)
    (h : c.bundle.TotalSpace → Bool) (q : A.barycentricSpace) : ℕ :=
  falseCount (h ⟨q, (0 : ZMod 2)⟩) (h ⟨q, (1 : ZMod 2)⟩)

private theorem fiberFalseCount_eq_local (c : A.ModTwoEdgeCocycle)
    (h : c.bundle.TotalSpace → Bool) (i : ι) (q : A.barycentricSpace) :
    fiberFalseCount c h q =
      falseCount (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 0)))
        (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 1))) := by
  exact (falseCount_add (fun b => h ⟨q, b⟩) (c.value i (c.bundle.indexAt q))).symm

private theorem continuous_fiberFalseCount (c : A.ModTwoEdgeCocycle)
    {h : c.bundle.TotalSpace → Bool} (hh : Continuous h) :
    Continuous (fiberFalseCount c h) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i, hi⟩ := A.exists_mem_openVertexStar q
  have hlocal : ContinuousOn (fiberFalseCount c h) (A.openVertexStar i) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcount : Continuous (fun z : Bool × Bool => falseCount z.1 z.2) :=
      continuous_of_discreteTopology
    exact (hcount.comp ((hh.comp (c.sheet i 0).continuous).prodMk
      (hh.comp (c.sheet i 1).continuous))).congr
      (fun x => (fiberFalseCount_eq_local c h i x).symm)
  exact hlocal.continuousAt ((A.isOpen_openVertexStar i).mem_nhds hi)

private theorem fiberFalseCount_eq_one (c : A.ModTwoEdgeCocycle)
    [ConnectedSpace A.barycentricSpace] {h : c.bundle.TotalSpace → Bool}
    (hh : Continuous h) {x y : c.bundle.TotalSpace} (hne : h x ≠ h y)
    (q : A.barycentricSpace) : fiberFalseCount c h q = 1 := by
  have hconstant (a b : A.barycentricSpace) :
      fiberFalseCount c h a = fiberFalseCount c h b :=
    PreconnectedSpace.constant inferInstance (continuous_fiberFalseCount c hh)
  have hvalues : fiberFalseCount c h q = 0 ∨ fiberFalseCount c h q = 1 ∨
      fiberFalseCount c h q = 2 := by
    unfold fiberFalseCount
    cases h ⟨q, (0 : ZMod 2)⟩ <;> cases h ⟨q, (1 : ZMod 2)⟩ <;> decide
  rcases hvalues with hzero | hone | htwo
  · have hx : h x = true := constant_of_count_zero (fun b => h ⟨x.1, b⟩)
      ((hconstant x.1 q).trans hzero) x.2
    have hy : h y = true := constant_of_count_zero (fun b => h ⟨y.1, b⟩)
      ((hconstant y.1 q).trans hzero) y.2
    exact (hne (hx.trans hy.symm)).elim
  · exact hone
  · have hx : h x = false := constant_of_count_two (fun b => h ⟨x.1, b⟩)
      ((hconstant x.1 q).trans htwo) x.2
    have hy : h y = false := constant_of_count_two (fun b => h ⟨y.1, b⟩)
      ((hconstant y.1 q).trans htwo) y.2
    exact (hne (hx.trans hy.symm)).elim

/-- A nonconstant continuous Boolean labeling of the actual cover
constructs a vertex potential on every original edge. The entire open
stars, their actual midpoints, and their actual transition maps are
used; connectedness of the total space is not assumed.
See Hatcher pp. 68--70 and Dehn derivation 005. -/
theorem isCoboundary_of_nonconstant_labeling (c : A.ModTwoEdgeCocycle)
    (hvertex : ∀ i : ι, {i} ∈ A.faces) [ConnectedSpace A.barycentricSpace]
    {h : c.bundle.TotalSpace → Bool} (hh : Continuous h)
    {x y : c.bundle.TotalSpace} (hne : h x ≠ h y) : c.IsCoboundary := by
  classical
  have hone (q : A.barycentricSpace) : fiberFalseCount c h q = 1 :=
    fiberFalseCount_eq_one c hh hne q
  have hlocalone (i : ι) (q : A.barycentricSpace) :
      falseCount (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 0)))
        (h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, 1))) = 1 :=
    (fiberFalseCount_eq_local c h i q).symm.trans (hone q)
  let vertex (i : ι) := A.barycentricVertex i (hvertex i)
  choose a ha using fun i => existsUnique_false_of_count_one
    (fun b => h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (vertex i, b)))
      (hlocalone i (vertex i))
  have hafalse (i : ι) {q : A.barycentricSpace} (hq : q ∈ A.openVertexStar i) :
      h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, a i)) = false := by
    have hcont : ContinuousOn
        (fun z => h ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (z, a i)))
        (A.openVertexStar i) :=
      continuousOn_iff_continuous_domRestrict.mpr (hh.comp (c.sheet i (a i)).continuous)
    have hconn := (A.isPathConnected_openVertexStar i (hvertex i)).isConnected.isPreconnected
    exact (hconn.constant hcont hq (A.barycentricVertex_mem_openVertexStar i (hvertex i))).trans
      (ha i).1
  refine ⟨a, ?_⟩
  intro s hs i hi j hj
  obtain ⟨q, hqi, hqj⟩ := A.openVertexStar_inter_nonempty_of_common_face hs hi hj
  have hchange : (c.bundle.localTriv j).toOpenPartialHomeomorph.symm (q, a i + c.value i j) =
      (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, a i) := by
    rw [← c.trivialization_change hqi hqj (a i)]
    apply (c.bundle.localTriv j).toOpenPartialHomeomorph.left_inv
    exact hqj
  have hother : h ((c.bundle.localTriv j).toOpenPartialHomeomorph.symm
      (q, a i + c.value i j)) = false := by
    rw [hchange]
    exact hafalse i hqi
  obtain ⟨b, _, huniq⟩ := existsUnique_false_of_count_one
    (fun b => h ((c.bundle.localTriv j).toOpenPartialHomeomorph.symm (q, b))) (hlocalone j q)
  have heq : a i + c.value i j = a j :=
    (huniq _ hother).trans (huniq _ (hafalse j hqj)).symm
  have hdouble : a i + a i = 0 := by
    rcases zmodTwo_cases (a i) with hzero | hunit
    · rw [hzero]
      decide
    · rw [hunit]
      decide
  simpa only [← add_assoc, hdouble, zero_add] using congrArg (a i + ·) heq

/-- A cocycle with no vertex potential produces an actual connected
double cover of the original finite carrier. The Hausdorff property,
covering projection and all fiber counts are the preceding constructed
bundle data. See Hatcher pp. 68--70 and Dehn derivation 005. -/
theorem connectedSpace_of_not_isCoboundary (c : A.ModTwoEdgeCocycle)
    (hvertex : ∀ i : ι, {i} ∈ A.faces) [ConnectedSpace A.barycentricSpace]
    (hc : ¬c.IsCoboundary) : ConnectedSpace c.bundle.TotalSpace := by
  classical
  have hpre : PreconnectedSpace c.bundle.TotalSpace :=
    preconnectedSpace_of_forall_constant fun h hh x y => by
      by_contra hne
      exact hc (c.isCoboundary_of_nonconstant_labeling hvertex hh hne)
  exact
    { toPreconnectedSpace := hpre
      toNonempty := ⟨⟨Classical.arbitrary A.barycentricSpace, (0 : ZMod 2)⟩⟩ }

end PreAbstractSimplicialComplex.ModTwoEdgeCocycle
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.ModTwoCocycleOfClosed
section
/-!
# The actual cocycle of a closed edge cochain

The original edge values extend by zero off edges and on the diagonal.
Triangle incidence proves the full cocycle equation, including repeated
vertices. Evaluation functionals retain the literal chain boundaries.
See Hatcher, Algebraic Topology, pp. 105, 189 and 196--197, and Dehn
derivation 007.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- Keep exactly the original edge values, with zero on unused pairs
and the diagonal. See Dehn derivation 007. -/
noncomputable def edgeValue (z : Edge A → ZMod 2) (i j : ι) : ZMod 2 :=
  if hij : i = j then 0 else
    if hface : {i, j} ∈ A.faces then z (pairEdge A i j hface hij) else 0

/-- The diagonal has its literal zero value. See Dehn derivation 007. -/
theorem edgeValue_self (z : Edge A → ZMod 2) (i : ι) : edgeValue A z i i = 0 := by
  simp [edgeValue]

open Classical in
/-- On an actual edge the extension has exactly its original value.
See Dehn derivation 007. -/
theorem edgeValue_pair (z : Edge A → ZMod 2) (i j : ι)
    (hface : {i, j} ∈ A.faces) (hne : i ≠ j) :
    edgeValue A z i j = z (pairEdge A i j hface hne) := by
  simp only [edgeValue, dif_neg hne, dif_pos hface]

/-- Reversing the labels retains the same actual unordered edge.
See Hatcher p. 105 and Dehn derivation 007. -/
theorem edgeValue_symm (z : Edge A → ZMod 2) (i j : ι) :
    edgeValue A z i j = edgeValue A z j i := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  · by_cases hface : {i, j} ∈ A.faces
    · have hface' : {j, i} ∈ A.faces := (Finset.pair_comm i j) ▸ hface
      rw [edgeValue_pair A z i j hface hij, edgeValue_pair A z j i hface' (Ne.symm hij)]
      exact congrArg z (Subtype.ext (Finset.pair_comm i j))
    · have hface' : {j, i} ∉ A.faces := (Finset.pair_comm i j) ▸ hface
      simp only [edgeValue, dif_neg hij, dif_neg (Ne.symm hij), dif_neg hface,
        dif_neg hface']

variable [Fintype ι]

/-- Actual triangle incidence gives the entire cocycle equation on
every common face, with all repeated-vertex cases included.
See Hatcher pp. 105 and 189 and Dehn derivation 007. -/
theorem edgeValue_compose (z : Edge A → ZMod 2) (hz : edgeCoboundary A z = 0)
    {s : Finset ι} (hs : s ∈ A.faces) {i j k : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
    edgeValue A z i j + edgeValue A z j k = edgeValue A z i k := by
  classical
  by_cases hij : i = j
  · subst j
    rw [edgeValue_self, zero_add]
  by_cases hjk : j = k
  · subst k
    rw [edgeValue_self, add_zero]
  by_cases hik : i = k
  · subst k
    rw [edgeValue_self, edgeValue_symm A z j i, CharTwo.add_self_eq_zero]
  have htri : {i, j, k} ∈ A.faces :=
    (A.isRelLowerSet_faces hs).2 (by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hi (And.intro hj hk)) (Finset.insert_nonempty _ _)
  let t : Triangle A := ⟨{i, j, k}, htri, by simp [hij, hik, hjk]⟩
  have hfaceij := pair_mem_faces A hs hi hj
  have hfacejk := pair_mem_faces A hs hj hk
  have hfaceik := pair_mem_faces A hs hi hk
  let eij := pairEdge A i j hfaceij hij
  let ejk := pairEdge A j k hfacejk hjk
  let eik := pairEdge A i k hfaceik hik
  have hzt : edgeCoboundary A z t = 0 := congrFun hz t
  rw [edgeCoboundary_triangle A z t rfl hij hik hjk eij ejk eik rfl rfl rfl] at hzt
  rw [edgeValue_pair A z i j hfaceij hij, edgeValue_pair A z j k hfacejk hjk,
    edgeValue_pair A z i k hfaceik hik]
  simpa only [CharTwo.neg_eq] using (eq_neg_iff_add_eq_zero.mpr hzt)

/-- A closed cochain constructs the same literal cocycle consumed by
the actual open-star double cover. See Dehn derivations 005 and 007. -/
noncomputable def cocycleOfClosed (z : Edge A → ZMod 2)
    (hz : edgeCoboundary A z = 0) : A.ModTwoEdgeCocycle where
  value := edgeValue A z
  diagonal := edgeValue_self A z
  compose := fun _ hs _ hi _ hj _ hk => edgeValue_compose A z hz hs hi hj hk

/-- A vertex potential for the constructed cocycle gives a preimage
under the original incidence map, on every original edge.
See Dehn derivation 007. -/
theorem mem_range_vertexCoboundary_of_coboundary (z : Edge A → ZMod 2)
    (hz : edgeCoboundary A z = 0) (hc : (cocycleOfClosed A z hz).IsCoboundary) :
    z ∈ LinearMap.range (vertexCoboundary A) := by
  classical
  obtain ⟨a, ha⟩ := hc
  refine ⟨a, funext fun e => ?_⟩
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp e.property.2
  have hi : i ∈ e.val := by rw [he]; simp
  have hj : j ∈ e.val := by rw [he]; simp
  have hface : {i, j} ∈ A.faces := he ▸ e.property.1
  have hvalue := ha e.val e.property.1 i hi j hj
  change edgeValue A z i j = a i + a j at hvalue
  rw [edgeValue_pair A z i j hface hij] at hvalue
  have heq : e = pairEdge A i j hface hij := Subtype.ext he
  rw [heq, vertexCoboundary_pair]
  exact hvalue.symm

omit [Fintype ι] in
/-- The dual boundary of an original edge is exactly the sum of its
original vertex evaluations. See Hatcher pp. 105 and 189 and
Dehn derivation 007. -/
theorem boundary1_edge (e : Edge A) :
    (vertexCoboundary A).dualMap (LinearMap.proj e) =
      ∑ i ∈ e.val, (LinearMap.proj i : Module.Dual (ZMod 2) (ι → ZMod 2)) := by
  ext a
  simp [vertexCoboundary_apply]

/-- The dual boundary of an original triangle is exactly the sum of
its three original edge evaluations. See Hatcher pp. 105 and 189 and
Dehn derivation 007. -/
theorem boundary2_triangle (t : Triangle A) :
    (edgeCoboundary A).dualMap (LinearMap.proj t) =
      ∑ e ∈ triangleEdges A t,
        (LinearMap.proj e : Module.Dual (ZMod 2) (Edge A → ZMod 2)) := by
  ext z
  simp [edgeCoboundary_apply]

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.CocycleExactnessOfContractions
section
/-!
# Literal edge exactness from the actual local link spaces

The constructed nontrivial cocycle cover would be connected. An actual
section from a contraction or sphere lifting makes its projection
injective, contradicting the two literal points in each fiber.
The original incidence maps are unchanged. See Hatcher pp. 60, 68--70,
105 and Dehn derivation 015.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoEdgeCocycle

variable {ι : Type*} [Fintype ι] {A : PreAbstractSimplicialComplex ι}

private theorem not_injective_projection [Nonempty A.barycentricSpace]
    (c : A.ModTwoEdgeCocycle) : ¬Function.Injective c.bundle.proj := by
  classical
  intro hinj
  let q : A.barycentricSpace := Classical.arbitrary _
  have heq : (⟨q, (0 : ZMod 2)⟩ : c.bundle.TotalSpace) = ⟨q, (1 : ZMod 2)⟩ := hinj rfl
  have hzero : (0 : ZMod 2) = 1 :=
    congrArg (fun z : c.bundle.TotalSpace => (z.2 : ZMod 2)) heq
  exact zero_ne_one hzero

/-- A contraction of the actual barycentric carrier rules out the
constructed connected cocycle cover. No local-connectivity premise
is needed. See Hatcher Proposition 1.30 and Dehn derivation 015. -/
theorem isCoboundary_of_contractible [ContractibleSpace A.barycentricSpace]
    (c : A.ModTwoEdgeCocycle) (hvertex : ∀ i : ι, {i} ∈ A.faces) :
    c.IsCoboundary := by
  classical
  by_contra hc
  let : ConnectedSpace c.bundle.TotalSpace := c.connectedSpace_of_not_isCoboundary hvertex hc
  obtain ⟨s, hs⟩ := c.isCoveringMap.exists_continuous_section_of_contractible
    (fun q => ⟨⟨q, (0 : ZMod 2)⟩, rfl⟩)
  exact c.not_injective_projection
    (c.isCoveringMap.injective_of_continuous_section s hs (Classical.arbitrary _))

/-- The actual simply connected, locally path connected carrier
similarly rules out a nontrivial cocycle by its constructed cover.
See Hatcher pp. 68--70 and Dehn derivation 015. -/
theorem isCoboundary_of_simplyConnected
    [SimplyConnectedSpace A.barycentricSpace] [LocallyPathConnectedSpace A.barycentricSpace]
    (c : A.ModTwoEdgeCocycle) (hvertex : ∀ i : ι, {i} ∈ A.faces) :
    c.IsCoboundary := by
  classical
  by_contra hc
  let : ConnectedSpace c.bundle.TotalSpace := c.connectedSpace_of_not_isCoboundary hvertex hc
  obtain ⟨s, hs⟩ := c.isCoveringMap.exists_continuous_section_of_simplyConnected
    (fun q => ⟨⟨q, (0 : ZMod 2)⟩, rfl⟩)
  exact c.not_injective_projection
    (c.isCoveringMap.injective_of_continuous_section s hs (Classical.arbitrary _))

end PreAbstractSimplicialComplex.ModTwoEdgeCocycle

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

/-- A contraction gives exactness of the same original edge incidence
map by the literal cocycle of each closed cochain. See derivation 015. -/
theorem ker_edgeCoboundary_eq_range_of_contractible
    [ContractibleSpace A.barycentricSpace] (hvertex : ∀ i : ι, {i} ∈ A.faces) :
    LinearMap.ker (edgeCoboundary A) = LinearMap.range (vertexCoboundary A) := by
  apply le_antisymm
  · intro z hz
    exact mem_range_vertexCoboundary_of_coboundary A z hz
      ((cocycleOfClosed A z hz).isCoboundary_of_contractible hvertex)
  · rintro _ ⟨a, rfl⟩
    exact edgeCoboundary_vertexCoboundary A a

/-- Simply connected and locally path connected actual carriers give
the identical finite incidence exactness. See Dehn derivation 015. -/
theorem ker_edgeCoboundary_eq_range_of_simplyConnected
    [SimplyConnectedSpace A.barycentricSpace] [LocallyPathConnectedSpace A.barycentricSpace]
    (hvertex : ∀ i : ι, {i} ∈ A.faces) :
    LinearMap.ker (edgeCoboundary A) = LinearMap.range (vertexCoboundary A) := by
  apply le_antisymm
  · intro z hz
    exact mem_range_vertexCoboundary_of_coboundary A z hz
      ((cocycleOfClosed A z hz).isCoboundary_of_simplyConnected hvertex)
  · rintro _ ⟨a, rfl⟩
    exact edgeCoboundary_vertexCoboundary A a

end PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

open PreAbstractSimplicialComplex.ModTwoCochains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]

/-- Transport the actual geometric contraction through the original
barycentric homeomorphism, retaining every original vertex label.
See Dehn derivation 015. -/
theorem edge_exact_of_contractible [ContractibleSpace K.space] :
    LinearMap.ker (edgeCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex) =
      LinearMap.range
        (vertexCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex) := by
  let : ContractibleSpace K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace :=
    K.finiteBarycentricHomeomorph.contractibleSpace
  exact ker_edgeCoboundary_eq_range_of_contractible _ K.vertexAbstractComplex.singleton_mem

/-- The same exact original vertex labels are retained when the
geometric carrier has the actual sphere lifting properties.
See Dehn derivation 015. -/
theorem edge_exact_of_simplyConnected
    [SimplyConnectedSpace K.space] [LocallyPathConnectedSpace K.space] :
    LinearMap.ker (edgeCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex) =
      LinearMap.range
        (vertexCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex) := by
  let : SimplyConnectedSpace
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace :=
    K.finiteBarycentricHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace :=
    K.finiteBarycentricHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ker_edgeCoboundary_eq_range_of_simplyConnected _ K.vertexAbstractComplex.singleton_mem

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalVertexLinkExactness
section
/-!
# Exact original edge incidence on every complete vertex link

The actual original chart-star models produce the contraction or
sphere needed to trivialize the constructed cocycle obstruction. All
cochains keep the original link vertices and actual edge/triangle
incidence. See Hatcher pp. 60, 68--70, 105 and Dehn derivation 015.
-/

set_option autoImplicit false

open Set Geometry
open PreAbstractSimplicialComplex.ModTwoCochains

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- Every original vertex link has literal degree-one cochain
exactness, derived from the unchanged original model and chart stars.
The finite enumeration is of its actual retained vertices.
See Dehn derivation 015. -/
theorem original_chart_stars_vertex_link_edge_exact
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : SimplicialComplex ℝ E)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)))
    {p : E} (hp : p ∈ K.vertices) [Fintype (K.faceLink {p}).vertices] :
    LinearMap.ker
        (edgeCoboundary (K.faceLink {p}).vertexAbstractComplex.toPreAbstractSimplicialComplex) =
      LinearMap.range
        (vertexCoboundary
          (K.faceLink {p}).vertexAbstractComplex.toPreAbstractSimplicialComplex) := by
  classical
  have hmodels := original_chart_stars_vertex_link_models K hK A H g hg hboundary hstars p hp
  by_cases hpA : p ∈ A.space
  · let : ContractibleSpace (K.faceLink {p}).space := hmodels.1 hpA
    exact (K.faceLink {p}).edge_exact_of_contractible
  · obtain ⟨hmodel⟩ := hmodels.2 hpA
    let : SimplyConnectedSpace (Metric.sphere (0 : V3) 1) :=
      unitThreeSphere_lifting_properties.1
    let : LocallyPathConnectedSpace (Metric.sphere (0 : V3) 1) :=
      unitThreeSphere_lifting_properties.2
    let : SimplyConnectedSpace (K.faceLink {p}).space :=
      hmodel.toHomotopyEquiv.simplyConnectedSpace
    let : LocallyPathConnectedSpace (K.faceLink {p}).space :=
      hmodel.isOpenEmbedding.locallyPathConnectedSpace
    exact (K.faceLink {p}).edge_exact_of_simplyConnected

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.ConnectedIncidenceRanks
section
/-!
# Ranks of the original connected vertex and edge incidence

The actual graph walks identify the vertex-incidence kernel with the
constant functions. Evaluation at an actual vertex is a linear
equivalence with ZMod 2. Finite rank-nullity then computes the first
two ranks. See Hatcher, Algebraic Topology, pp. 146--147 and 159,
and Dehn derivation 011.
-/

set_option autoImplicit false

open Set
open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] (A : AbstractSimplicialComplex ι)

omit [DecidableEq ι] in
/-- A constant value appears twice on every actual edge, so its
vertex incidence vanishes over ZMod 2. See Dehn derivation 011. -/
theorem vertexCoboundary_const (c : ZMod 2) :
    vertexCoboundary A.toPreAbstractSimplicialComplex (fun _ => c) = 0 := by
  classical
  funext e
  rw [vertexCoboundary_apply]
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp e.property.2
  rw [he, Finset.sum_pair hij]
  exact CharTwo.add_self_eq_zero c

/-- Vanishing original edge incidence makes a vertex function constant
along every actual graph walk. See Dehn derivation 011. -/
theorem eq_of_mem_vertexCoboundary_ker (hconn : A.edgeGraph.Preconnected)
    {a : ι → ZMod 2}
    (ha : a ∈ LinearMap.ker (vertexCoboundary A.toPreAbstractSimplicialComplex))
    (u v : ι) : a u = a v := by
  have ha' : vertexCoboundary A.toPreAbstractSimplicialComplex a = 0 := ha
  have hedge {i j : ι} (hij : A.edgeGraph.Adj i j) : a i = a j := by
    let e : Edge A.toPreAbstractSimplicialComplex :=
      ⟨{i, j}, hij.2, Finset.card_pair hij.1⟩
    have hz := congrFun ha' e
    rw [vertexCoboundary_apply] at hz
    change (∑ v ∈ ({i, j} : Finset ι), a v) = 0 at hz
    rw [Finset.sum_pair hij.1] at hz
    exact CharTwo.add_eq_zero.mp hz
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hedge h).trans ih

/-- Evaluation and the constant function are inverse linear maps on
the actual vertex-incidence kernel. See Dehn derivation 011. -/
noncomputable def vertexCoboundaryKerEquiv (hconn : A.edgeGraph.Preconnected) (v0 : ι) :
    LinearMap.ker (vertexCoboundary A.toPreAbstractSimplicialComplex) ≃ₗ[ZMod 2] ZMod 2 where
  toFun a := a.val v0
  invFun c := ⟨fun _ => c, A.vertexCoboundary_const c⟩
  left_inv a := by
    apply Subtype.ext
    funext v
    exact A.eq_of_mem_vertexCoboundary_ker hconn a.property v0 v
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The original connected graph has exactly one independent constant
vertex cochain, including the single-vertex case. See derivation 011. -/
theorem finrank_ker_vertexCoboundary (hconn : A.edgeGraph.Connected) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (vertexCoboundary A.toPreAbstractSimplicialComplex)) = 1 := by
  let v0 : ι := Classical.choice hconn.nonempty
  simpa using (A.vertexCoboundaryKerEquiv hconn.preconnected v0).finrank_eq

variable [Fintype ι]

/-- Exactness on the actual edge/triangle maps gives their literal
finite rank equation. No Euler identity for a manifold is used.
See Hatcher pp. 146--147 and Dehn derivation 011. -/
theorem edge_incidence_rank_of_exact (hconn : A.edgeGraph.Connected)
    (hexact : LinearMap.ker (edgeCoboundary A.toPreAbstractSimplicialComplex) =
      LinearMap.range (vertexCoboundary A.toPreAbstractSimplicialComplex)) :
    Module.finrank (ZMod 2)
        (LinearMap.range (edgeCoboundary A.toPreAbstractSimplicialComplex)) +
        Nat.card ι = Nat.card (Edge A.toPreAbstractSimplicialComplex) + 1 := by
  classical
  have h0 := (vertexCoboundary A.toPreAbstractSimplicialComplex).finrank_range_add_finrank_ker
  rw [A.finrank_ker_vertexCoboundary hconn, Module.finrank_pi] at h0
  have h1 := (edgeCoboundary A.toPreAbstractSimplicialComplex).finrank_range_add_finrank_ker
  rw [hexact, Module.finrank_pi] at h1
  simp only [Nat.card_eq_fintype_card]
  omega

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.TriangleIncidenceRanks
section
/-!
# Finite incidence ranks on the actual triangle labels

Literal edge exactness, finite dual rank and the computed top kernel
give the local vertex/edge/triangle count. No Euler invariance theorem
is used. See Hatcher, Algebraic Topology, pp. 146--147 and Dehn016.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : AbstractSimplicialComplex ι)

/-- Finite rank-nullity expresses the literal local count in terms
of the actual second-boundary kernel. See Dehn derivation 016. -/
theorem triangle_incidence_count_of_exact
    (hconn : A.edgeGraph.Connected)
    (hexact : LinearMap.ker (edgeCoboundary A.toPreAbstractSimplicialComplex) =
      LinearMap.range (vertexCoboundary A.toPreAbstractSimplicialComplex)) :
    Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 1 +
        Module.finrank (ZMod 2)
          (LinearMap.ker (edgeCoboundary A.toPreAbstractSimplicialComplex).dualMap) := by
  classical
  have h1 := A.edge_incidence_rank_of_exact hconn hexact
  have h2 :=
    (edgeCoboundary A.toPreAbstractSimplicialComplex).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    Module.finrank_pi] at h2
  simp only [Nat.card_eq_fintype_card] at h1 ⊢
  omega

/-- An actual one-coface edge gives the local disk count on the same
original incidence maps. See Hatcher pp. 146--147 and Dehn016. -/
theorem triangle_incidence_count_of_one_coface
    (hconn : A.edgeGraph.Connected)
    (hexact : LinearMap.ker (edgeCoboundary A.toPreAbstractSimplicialComplex) =
      LinearMap.range (vertexCoboundary A.toPreAbstractSimplicialComplex))
    (hcofaces : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (triangleCofaces A.toPreAbstractSimplicialComplex e).card ≤ 2)
    (htri : (triangleGraph A.toPreAbstractSimplicialComplex).Preconnected)
    (hne : ∃ e : Edge A.toPreAbstractSimplicialComplex,
      (triangleCofaces A.toPreAbstractSimplicialComplex e).card = 1) :
    Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 1 := by
  have h := A.triangle_incidence_count_of_exact hconn hexact
  rw [finrank_boundary2_ker_of_one_coface _ hcofaces htri hne, add_zero] at h
  exact h

/-- Two actual cofaces at every edge give the local sphere count on
the same original incidence maps. See Dehn derivation 016. -/
theorem triangle_incidence_count_of_two_cofaces
    (hconn : A.edgeGraph.Connected)
    (hexact : LinearMap.ker (edgeCoboundary A.toPreAbstractSimplicialComplex) =
      LinearMap.range (vertexCoboundary A.toPreAbstractSimplicialComplex))
    (hcofaces : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (triangleCofaces A.toPreAbstractSimplicialComplex e).card = 2)
    (htri : (triangleGraph A.toPreAbstractSimplicialComplex).Connected) :
    Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 2 := by
  have h := A.triangle_incidence_count_of_exact hconn hexact
  rw [finrank_boundary2_ker_of_two_cofaces _ hcofaces htri] at h
  omega

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalVertexLinkRanks
section
/-!
# Local counts on the unchanged original vertex links

Original charts construct triangle geometry and the literal incidence
exactness. Their actual finite rank computation gives the local count
with the complete original boundary mark. See Dehn derivation 016.
-/

set_option autoImplicit false

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

open Classical in
/-- The original full vertex link has its actual boundary or
interior count. No local Euler identity, sphere classification,
incidence or connectivity fact is a premise. See Dehn016. -/
theorem original_chart_stars_vertex_link_counts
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
    let L := Q.vertexAbstractComplex.toPreAbstractSimplicialComplex
    (triangleGraph L).Connected ∧
      Nat.card Q.vertices + Nat.card (Triangle L) =
        Nat.card (Edge L) + if p ∈ A.vertices then 1 else 2 := by
  classical
  let Q := K.faceLink {p}
  let L := Q.vertexAbstractComplex.toPreAbstractSimplicialComplex
  obtain ⟨hpure, hconn, hlinks, hcounts, hboundaryEdge, hinteriorEdges⟩ :=
    original_chart_stars_vertex_link_incidence K A hK hAK hfull
      hFR H g hg hboundary hstars hp
  have hQ : Q.faces.Finite := SimplicialComplex.finite_faceLink_faces hK {p}
  let : Fintype Q.vertices := (Q.finite_vertices_of_finite_faces hQ).fintype
  have hedge := Q.connected_edgeGraph_of_isConnected hQ hconn
  have htri := Q.vertex_triangleGraph_connected
    (Q.triangleGraph_connected_of_isConnected hQ hpure hconn hlinks)
  have hexact := original_chart_stars_vertex_link_edge_exact
    K hK A H g hg hboundary hstars hp
  have hlabelCount (e : Edge L) :
      (triangleCofaces L e).card =
        if insert p (e.val.map (Function.Embedding.subtype _)) ∈ A.faces then 1 else 2 := by
    rw [Q.triangleCofaces_card_eq_original e]
    apply hcounts _ e.property.1
    simpa only [Finset.card_map] using e.property.2
  refine ⟨htri, ?_⟩
  by_cases hpA : p ∈ A.vertices
  · rw [if_pos hpA]
    refine Q.vertexAbstractComplex.triangle_incidence_count_of_one_coface
      hedge hexact ?_ htri.preconnected ?_
    · intro e
      rw [hlabelCount e]
      split_ifs <;> omega
    · obtain ⟨e, he, hec, hcount⟩ := hboundaryEdge hpA
      let eg : Edge Q.toPreAbstractSimplicialComplex := ⟨e, he, hec⟩
      let ev : Edge L := (Q.vertexFaceEquiv 2).symm eg
      refine ⟨ev, ?_⟩
      rw [Q.triangleCofaces_card_eq_original ev]
      change {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧
        ((Q.vertexFaceEquiv 2).symm eg).val.map (Function.Embedding.subtype _) ⊆ t}.ncard = 1
      rw [Q.vertexFaceEquiv_symm_map]
      exact hcount
  · rw [if_neg hpA]
    refine Q.vertexAbstractComplex.triangle_incidence_count_of_two_cofaces
      hedge hexact ?_ htri
    intro e
    rw [Q.triangleCofaces_card_eq_original e]
    apply hinteriorEdges hpA _ e.property.1
    simpa only [Finset.card_map] using e.property.2

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteFaceCounts
section
/-!
# Counts of the original finite faces and boundary marks

Every type below keeps the original geometric face. Subcomplex inclusion
identifies exactly its marked subtype, and singleton faces are the
original vertices. See Dehn derivation 017 and Hatcher pp. 146--147.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E)

/-- Actual original faces with the specified number of vertices.
See Dehn derivation 017. -/
abbrev FaceOfCard (n : ℕ) := {s : Finset E // s ∈ K.faces ∧ s.card = n}

/-- The same finite face set supplies every fixed-size face type.
See Dehn derivation 017. -/
theorem finite_faceOfCard (hK : K.faces.Finite) (n : ℕ) :
    Finite (K.FaceOfCard n) :=
  (hK.subset (fun _ hs => hs.1)).to_subtype

/-- Singleton insertion gives exactly the original one-vertex faces.
See Dehn derivation 017. -/
noncomputable def vertexSingletonFaceEquiv : K.vertices ≃ K.FaceOfCard 1 := by
  let f : K.vertices → K.FaceOfCard 1 := fun p =>
    ⟨{p.val}, p.property, Finset.card_singleton p.val⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  · intro t
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp t.property.2
    have hpK : p ∈ K.vertices := by
      change {p} ∈ K.faces
      rw [← hp]
      exact t.property.1
    exact ⟨⟨p, hpK⟩, Subtype.ext hp.symm⟩

/-- One-vertex face counts are the literal original vertex count.
See Dehn derivation 017. -/
theorem card_faceOfCard_one : Nat.card (K.FaceOfCard 1) = Nat.card K.vertices :=
  (Nat.card_congr K.vertexSingletonFaceEquiv).symm

/-- A marked original face is exactly a face of the given subcomplex.
See Dehn derivation 017. -/
def markedFaceEquiv (A : SimplicialComplex ℝ E) (hAK : A ≤ K) (n : ℕ) :
    {s : K.FaceOfCard n // s.val ∈ A.faces} ≃ A.FaceOfCard n where
  toFun s := ⟨s.val.val, s.property, s.val.property.2⟩
  invFun s := ⟨⟨s.val, hAK s.property.1, s.property.2⟩, s.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The entire boundary-vertex mark is its actual vertex subtype.
See Dehn derivation 017. -/
def markedVertexEquiv (A : SimplicialComplex ℝ E) (hAK : A ≤ K) :
    {p : K.vertices // p.val ∈ A.vertices} ≃ A.vertices where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, hAK p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Geometry.SimplicialComplex

namespace Fintype

open Classical in
/-- Summing one on a mark and two elsewhere retains exactly the
whole marked subtype in the count. See Dehn derivation 017. -/
theorem sum_one_two_add_card_subtype {ι : Type*} [Fintype ι] (P : ι → Prop) :
    (∑ i, if P i then 1 else 2) + Nat.card {i // P i} = 2 * Nat.card ι := by
  classical
  have hmark : Nat.card {i // P i} = ∑ i, if P i then 1 else 0 := by
    rw [Nat.subtype_card (Finset.univ.filter P) (by simp), Finset.card_filter]
  rw [hmark, ← Finset.sum_add_distrib]
  calc
    (∑ i, ((if P i then 1 else 2) + if P i then 1 else 0)) = ∑ _i : ι, 2 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl
    _ = 2 * Nat.card ι := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        smul_eq_mul, Nat.mul_comm]

end Fintype
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.VertexLinkDoubleCount
section
/-!
# Double counting the complete original vertex links

Insertion and erasure identify each nonempty link face with an original
face and one of its actual vertices. The central vertex and every face
are retained literally. See Dehn derivation 017.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- The actual insert/erase correspondence excludes the empty face.
See Dehn derivation 017. -/
noncomputable def vertexLinkFaceEquiv {n : ℕ} (hn : 0 < n) :
    (Σ p : K.vertices, (K.faceLink {p.val}).FaceOfCard n) ≃
      Σ t : K.FaceOfCard (n + 1), {p : E // p ∈ t.val} := by
  let f : (Σ p : K.vertices, (K.faceLink {p.val}).FaceOfCard n) →
      Σ t : K.FaceOfCard (n + 1), {p : E // p ∈ t.val} := fun x =>
    ⟨⟨insert x.1.val x.2.val,
        by simpa only [Finset.singleton_union] using x.2.property.1.2.2,
        by rw [Finset.card_insert_of_notMem
          (Finset.disjoint_singleton_left.mp x.2.property.1.2.1), x.2.property.2]⟩,
      ⟨x.1.val, Finset.mem_insert_self _ _⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, s⟩ ⟨q, t⟩ h
    have hpq : p = q := Subtype.ext (congrArg (fun z => z.2.val) h)
    subst q
    have hst : insert p.val s.val = insert p.val t.val :=
      congrArg (fun z => z.1.val) h
    have hs : p.val ∉ s.val := Finset.disjoint_singleton_left.mp s.property.1.2.1
    have ht : p.val ∉ t.val := Finset.disjoint_singleton_left.mp t.property.1.2.1
    have heq : s = t := Subtype.ext (by
      simpa only [Finset.erase_insert hs, Finset.erase_insert ht] using
        congrArg (fun u : Finset E => u.erase p.val) hst)
    subst t
    rfl
  · rintro ⟨t, p⟩
    have hpK : p.val ∈ K.vertices := K.down_closed t.property.1
      (Finset.singleton_subset_iff.mpr p.property) (Finset.singleton_nonempty p.val)
    have hcard : (t.val.erase p.val).card = n := by
      rw [Finset.card_erase_of_mem p.property, t.property.2]
      omega
    have hne : (t.val.erase p.val).Nonempty := Finset.card_pos.mp (by omega)
    have hface : t.val.erase p.val ∈ (K.faceLink {p.val}).faces := by
      refine ⟨K.down_closed t.property.1 (Finset.erase_subset _ _) hne,
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _), ?_⟩
      simpa only [Finset.singleton_union, Finset.insert_erase p.property] using t.property.1
    refine ⟨⟨⟨p.val, hpK⟩, ⟨t.val.erase p.val, hface, hcard⟩⟩, ?_⟩
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact Finset.insert_erase p.property
    · rfl

/-- Each actual face is counted once for each of its original
vertices, across the complete links. See Dehn derivation 017. -/
theorem sum_card_vertexLink_faces (hK : K.faces.Finite)
    [Fintype K.vertices] {n : ℕ} (hn : 0 < n) :
    (∑ p : K.vertices, Nat.card ((K.faceLink {p.val}).FaceOfCard n)) =
      (n + 1) * Nat.card (K.FaceOfCard (n + 1)) := by
  classical
  let (p : K.vertices) : Finite ((K.faceLink {p.val}).FaceOfCard n) :=
    (K.faceLink {p.val}).finite_faceOfCard (finite_faceLink_faces hK _) n
  let : Finite (K.FaceOfCard (n + 1)) := K.finite_faceOfCard hK _
  let : Fintype (K.FaceOfCard (n + 1)) := Fintype.ofFinite _
  have hcount := Nat.card_congr (K.vertexLinkFaceEquiv hn)
  rw [Nat.card_sigma, Nat.card_sigma] at hcount
  calc
    (∑ p : K.vertices, Nat.card ((K.faceLink {p.val}).FaceOfCard n)) =
        ∑ t : K.FaceOfCard (n + 1), Nat.card {p : E // p ∈ t.val} := hcount
    _ = ∑ _t : K.FaceOfCard (n + 1), (n + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.card_eq_finsetCard, t.property.2]
    _ = (n + 1) * Nat.card (K.FaceOfCard (n + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        smul_eq_mul, Nat.mul_comm]

/-- The three full-link sums use the original edges, triangles and
tetrahedra, including every boundary-link direction. See Dehn017. -/
theorem vertexLink_face_double_counts (hK : K.faces.Finite) [Fintype K.vertices] :
    (∑ p : K.vertices, Nat.card (K.faceLink {p.val}).vertices) =
        2 * Nat.card (K.FaceOfCard 2) ∧
      (∑ p : K.vertices, Nat.card ((K.faceLink {p.val}).FaceOfCard 2)) =
        3 * Nat.card (K.FaceOfCard 3) ∧
      (∑ p : K.vertices, Nat.card ((K.faceLink {p.val}).FaceOfCard 3)) =
        4 * Nat.card (K.FaceOfCard 4) := by
  refine ⟨?_, K.sum_card_vertexLink_faces hK (by decide : 0 < 2),
    K.sum_card_vertexLink_faces hK (by decide : 0 < 3)⟩
  simpa only [card_faceOfCard_one] using
    K.sum_card_vertexLink_faces hK (by decide : 0 < 1)

open Classical in
/-- The local full-link identities sum over the entire original
region and its complete boundary-vertex mark. See Dehn017. -/
theorem sum_vertexLink_local_counts (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hK : K.faces.Finite)
    (hlocal : ∀ p : K.vertices,
      Nat.card (K.faceLink {p.val}).vertices +
          Nat.card ((K.faceLink {p.val}).FaceOfCard 3) =
        Nat.card ((K.faceLink {p.val}).FaceOfCard 2) +
          if p.val ∈ A.vertices then 1 else 2) :
    2 * Nat.card (K.FaceOfCard 2) + 4 * Nat.card (K.FaceOfCard 4) +
        Nat.card A.vertices =
      3 * Nat.card (K.FaceOfCard 3) + 2 * Nat.card K.vertices := by
  classical
  let : Fintype K.vertices := (K.finite_vertices_of_finite_faces hK).fintype
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun p _ => hlocal p)
  simp only [Finset.sum_add_distrib] at hsum
  obtain ⟨hvertices, hedges, htriangles⟩ := K.vertexLink_face_double_counts hK
  rw [hvertices, hedges, htriangles] at hsum
  have hmark := Nat.card_congr (K.markedVertexEquiv A hAK)
  have hconditional := Fintype.sum_one_two_add_card_subtype
    (fun p : K.vertices => p.val ∈ A.vertices)
  rw [hmark] at hconditional
  omega

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.FaceCofaceDoubleCount
section
/-!
# Counting the original face-facet incidences

Erasing the one omitted vertex enumerates every actual facet. Swapping
the two original face labels then counts the same finite incidences
from their lower faces. See Dehn derivation 017.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- Each vertex of an original face specifies its opposite facet,
with the exact original face as inverse data. See Dehn017. -/
noncomputable def faceFacetEquiv {n : ℕ} (hn : 0 < n)
    (t : K.FaceOfCard (n + 1)) :
    {p : E // p ∈ t.val} ≃ {s : K.FaceOfCard n // s.val ⊆ t.val} := by
  have hcard (p : E) (hp : p ∈ t.val) : (t.val.erase p).card = n := by
    rw [Finset.card_erase_of_mem hp, t.property.2]
    omega
  let f : {p : E // p ∈ t.val} → {s : K.FaceOfCard n // s.val ⊆ t.val} := fun p =>
    ⟨⟨t.val.erase p.val,
      K.down_closed t.property.1 (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by rw [hcard p.val p.property]; exact hn)),
      hcard p.val p.property⟩, Finset.erase_subset _ _⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    apply Subtype.ext
    apply (Finset.erase_inj t.val p.property).mp
    exact congrArg (fun z => z.val.val) h
  · intro s
    have hdiff : (t.val \ s.val.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset s.property, t.property.2, s.val.property.2]
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hdiff
    have hpmem : p ∈ t.val \ s.val.val := hp.symm ▸ Finset.mem_singleton_self p
    have hpt := (Finset.mem_sdiff.mp hpmem).1
    have hps := (Finset.mem_sdiff.mp hpmem).2
    have hinsert : insert p s.val.val = t.val := by
      rw [← Finset.singleton_union, ← hp, Finset.sdiff_union_of_subset s.property]
    have herase : t.val.erase p = s.val.val := by
      have h := congrArg (fun u : Finset E => u.erase p) hinsert
      exact h.symm.trans (Finset.erase_insert hps)
    exact ⟨⟨p, hpt⟩, Subtype.ext (Subtype.ext herase)⟩

omit [DecidableEq E] in
/-- An original n-simplex has exactly n+1 original facets.
Here n is positive, so every facet is nonempty. See Dehn017. -/
theorem card_face_facets {n : ℕ} (hn : 0 < n) (t : K.FaceOfCard (n + 1)) :
    Nat.card {s : K.FaceOfCard n // s.val ⊆ t.val} = n + 1 := by
  classical
  rw [← Nat.card_congr (K.faceFacetEquiv hn t), Nat.card_eq_finsetCard, t.property.2]

omit [DecidableEq E] in
/-- Forgetting the nested subtype retains precisely the full
original coface set and its count. See Dehn017. -/
theorem card_face_cofaces {n m : ℕ} (s : K.FaceOfCard n) :
    Nat.card {t : K.FaceOfCard m // s.val ⊆ t.val} =
      {t : Finset E | t ∈ K.faces ∧ t.card = m ∧ s.val ⊆ t}.ncard := by
  let e : {t : K.FaceOfCard m // s.val ⊆ t.val} ≃
      {t : Finset E // t ∈ K.faces ∧ t.card = m ∧ s.val ⊆ t} := {
    toFun := fun t => ⟨t.val.val, t.val.property.1, t.val.property.2, t.property⟩
    invFun := fun t => ⟨⟨t.val, t.property.1, t.property.2.1⟩, t.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

omit [DecidableEq E] in
/-- All facet incidences are counted on the same two face types.
See Dehn derivation 017. -/
theorem sum_original_coface_counts (hK : K.faces.Finite)
    {n : ℕ} (hn : 0 < n) [Fintype (K.FaceOfCard n)] :
    (∑ s : K.FaceOfCard n,
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard) =
      (n + 1) * Nat.card (K.FaceOfCard (n + 1)) := by
  classical
  let : Finite (K.FaceOfCard (n + 1)) := K.finite_faceOfCard hK _
  let : Fintype (K.FaceOfCard (n + 1)) := Fintype.ofFinite _
  let e : (Σ s : K.FaceOfCard n, {t : K.FaceOfCard (n + 1) // s.val ⊆ t.val}) ≃
      Σ t : K.FaceOfCard (n + 1), {s : K.FaceOfCard n // s.val ⊆ t.val} := {
    toFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
    invFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcount := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at hcount
  simp_rw [K.card_face_cofaces] at hcount
  calc
    (∑ s : K.FaceOfCard n,
        {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard) =
        ∑ t : K.FaceOfCard (n + 1), Nat.card {s : K.FaceOfCard n // s.val ⊆ t.val} :=
      hcount
    _ = ∑ _t : K.FaceOfCard (n + 1), (n + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      exact K.card_face_facets hn t
    _ = (n + 1) * Nat.card (K.FaceOfCard (n + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        smul_eq_mul, Nat.mul_comm]

open Classical in
omit [DecidableEq E] in
/-- One original coface on the complete mark and two elsewhere
give the relative finite incidence count. See Dehn017. -/
theorem original_face_coface_count_of_one_two
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hK : K.faces.Finite)
    {n : ℕ} (hn : 0 < n)
    (hcofaces : ∀ s : K.FaceOfCard n,
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard =
        if s.val ∈ A.faces then 1 else 2) :
    (n + 1) * Nat.card (K.FaceOfCard (n + 1)) + Nat.card (A.FaceOfCard n) =
      2 * Nat.card (K.FaceOfCard n) := by
  classical
  let : Finite (K.FaceOfCard n) := K.finite_faceOfCard hK n
  let : Fintype (K.FaceOfCard n) := Fintype.ofFinite _
  rw [← K.sum_original_coface_counts hK hn]
  simp_rw [hcofaces]
  have hmark := Nat.card_congr (K.markedFaceEquiv A hAK n)
  simpa only [hmark] using
    Fintype.sum_one_two_add_card_subtype (fun s : K.FaceOfCard n => s.val ∈ A.faces)

omit [DecidableEq E] in
/-- Paired original cofaces give the absolute incidence count.
See Dehn derivation 017. -/
theorem original_face_coface_count_of_two
    (hK : K.faces.Finite) {n : ℕ} (hn : 0 < n)
    (hcofaces : ∀ s : K.FaceOfCard n,
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard = 2) :
    (n + 1) * Nat.card (K.FaceOfCard (n + 1)) = 2 * Nat.card (K.FaceOfCard n) := by
  classical
  let : Finite (K.FaceOfCard n) := K.finite_faceOfCard hK n
  let : Fintype (K.FaceOfCard n) := Fintype.ofFinite _
  rw [← K.sum_original_coface_counts hK hn]
  simp only [hcofaces, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    smul_eq_mul, Nat.mul_comm]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.OriginalBoundaryEulerCounts
section
/-!
# The entire original boundary count

The same original chart stars produce the local link ranks and both
facet-incidence counts. Literal finite double counting gives the whole
boundary identity, without a duality or Euler-invariance premise.
See Dehn derivation 017 and Hatcher pp. 146--147.
-/

set_option autoImplicit false

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The original finite region and its entire boundary satisfy all
three incidence counts and the resulting boundary identity. Every
geometric input is derived from the same full charts. See Dehn017. -/
theorem original_chart_stars_boundary_counts
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    (2 * Nat.card (K.FaceOfCard 2) + 4 * Nat.card (K.FaceOfCard 4) +
        Nat.card A.vertices =
      3 * Nat.card (K.FaceOfCard 3) + 2 * Nat.card K.vertices) ∧
    (4 * Nat.card (K.FaceOfCard 4) + Nat.card (A.FaceOfCard 3) =
      2 * Nat.card (K.FaceOfCard 3)) ∧
    (3 * Nat.card (A.FaceOfCard 3) = 2 * Nat.card (A.FaceOfCard 2)) ∧
    (2 * Nat.card K.vertices + 2 * Nat.card (K.FaceOfCard 3) +
        Nat.card (A.FaceOfCard 2) =
      2 * Nat.card (K.FaceOfCard 2) + 2 * Nat.card (K.FaceOfCard 4) +
        Nat.card A.vertices + Nat.card (A.FaceOfCard 3)) := by
  classical
  let : Fintype K.vertices := (K.finite_vertices_of_finite_faces hK).fintype
  let : Finite (K.FaceOfCard 3) := K.finite_faceOfCard hK 3
  let : Fintype (K.FaceOfCard 3) := Fintype.ofFinite _
  have hA : A.faces.Finite := hK.subset hAK
  let : Finite (A.FaceOfCard 2) := A.finite_faceOfCard hA 2
  let : Fintype (A.FaceOfCard 2) := Fintype.ofFinite _
  have hlocal (p : K.vertices) :
      Nat.card (K.faceLink {p.val}).vertices +
          Nat.card ((K.faceLink {p.val}).FaceOfCard 3) =
        Nat.card ((K.faceLink {p.val}).FaceOfCard 2) +
          if p.val ∈ A.vertices then 1 else 2 := by
    let Q := K.faceLink {p.val}
    let L := Q.vertexAbstractComplex.toPreAbstractSimplicialComplex
    have hQ : Q.faces.Finite := SimplicialComplex.finite_faceLink_faces hK _
    let : Fintype Q.vertices := (Q.finite_vertices_of_finite_faces hQ).fintype
    have hcount := (original_chart_stars_vertex_link_counts K A hK hAK hfull
      hFR H g hg hboundary hstars p.property).2
    have htriangles : Nat.card (Triangle L) = Nat.card (Q.FaceOfCard 3) :=
      Nat.card_congr (Q.vertexFaceEquiv 3)
    have hedges : Nat.card (Edge L) = Nat.card (Q.FaceOfCard 2) :=
      Nat.card_congr (Q.vertexFaceEquiv 2)
    rw [htriangles, hedges] at hcount
    exact hcount
  have hsum := K.sum_vertexLink_local_counts A hAK hK hlocal
  have hpure := exists_tetrahedral_coface_of_original_chart_stars K hK H g hg hstars
  have hfacets := original_chart_stars_facet_incidence
    K hK A hAK hfull H g hg hboundary hpure hstars
  have hfacetCount :
      4 * Nat.card (K.FaceOfCard 4) + Nat.card (A.FaceOfCard 3) =
        2 * Nat.card (K.FaceOfCard 3) := by
    apply K.original_face_coface_count_of_one_two A hAK hK (by decide : 0 < 3)
    intro s
    have hlink :
        {t : Finset E | t ∈ K.faces ∧ t.card = 4 ∧ s.val ⊆ t}.ncard =
          (K.faceLink s.val).vertices.ncard := by
      simpa only [s.property.2] using (K.ncard_faceLink_vertices_eq_cofaces s.val).symm
    rw [hlink]
    by_cases hsA : s.val ∈ A.faces
    · rw [if_pos hsA]
      exact (hfacets s.val s.property.1 s.property.2).1 hsA
    · rw [if_neg hsA]
      exact (hfacets s.val s.property.1 s.property.2).2 hsA
  have hsurface := original_boundary_surface_incidence K A hK hAK
    hFR H g hg hboundary hstars
  have hboundaryCount :
      3 * Nat.card (A.FaceOfCard 3) = 2 * Nat.card (A.FaceOfCard 2) := by
    apply A.original_face_coface_count_of_two hA (by decide : 0 < 2)
    intro s
    have hlink :
        {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s.val ⊆ t}.ncard =
          (A.faceLink s.val).vertices.ncard := by
      simpa only [s.property.2] using (A.ncard_faceLink_vertices_eq_cofaces s.val).symm
    rw [hlink]
    exact hsurface.2.1 s.val s.property.1 s.property.2
  exact ⟨hsum, hfacetCount, hboundaryCount, by omega⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.VertexTetrahedronCofaces
section
/-!
# Literal vertex labels preserve the original tetrahedral cofaces

Forgetting the actual vertex subtype and restricting an original face
to that subtype are inverse on the full coface sets. The incidence
count therefore remains the count in the original geometric complex.
See Dehn derivation 012.
-/

set_option autoImplicit false

open Set
open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The finite cochain labels count precisely the original geometric
tetrahedral cofaces of the same triangle. See Dehn derivation 012. -/
theorem tetrahedronCofaces_card_eq_original
    (K : SimplicialComplex ℝ G) [Fintype K.vertices]
    (t : Triangle K.vertexAbstractComplex.toPreAbstractSimplicialComplex) :
    (tetrahedronCofaces K.vertexAbstractComplex.toPreAbstractSimplicialComplex t).card =
      {q : Finset G | q ∈ K.faces ∧ q.card = 4 ∧
        t.val.map (Function.Embedding.subtype _) ⊆ q}.ncard := by
  classical
  let : DecidableEq K.vertices := Classical.decEq K.vertices
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let emb : K.vertices ↪ G := Function.Embedding.subtype _
  rw [← ncard_coe_finset (tetrahedronCofaces A t)]
  apply ncard_congr (fun q _ => q.val.map emb)
  · intro q hq
    have hsub : t.val ⊆ q.val := (Finset.mem_filter.mp hq).2
    refine ⟨q.property.1, ?_, Finset.map_subset_map.mpr hsub⟩
    simpa only [Finset.card_map] using q.property.2
  · intro q r _ _ hqr
    exact Subtype.ext (Finset.map_injective emb hqr)
  · rintro q ⟨hq, hqc, htq⟩
    have hv (x : G) (hx : x ∈ q) : x ∈ K.vertices :=
      K.down_closed hq (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    let b : Finset K.vertices := q.subtype (fun x => x ∈ K.vertices)
    have hbq : b.map emb = q := Finset.subtype_map_of_mem hv
    have hb : b ∈ A.faces := by
      change b.map emb ∈ K.faces
      rw [hbq]
      exact hq
    have hbc : b.card = 4 := by
      calc
        b.card = (b.map emb).card := by rw [Finset.card_map]
        _ = 4 := by rw [hbq]; exact hqc
    have htb : t.val ⊆ b := Finset.map_subset_map.mp (hbq.symm ▸ htq)
    refine ⟨⟨b, hb, hbc⟩, ?_, hbq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.OriginalBoundaryChains
section
/-!
# The whole original terminal frontier as an actual chain boundary

The literal model inverse and full boundary mark determine the original
facet counts in actual chart stars. The original vertex labels retain
those counts, so the sum of all tetrahedra bounds precisely the entire
marked frontier. See Dehn derivation 012 and PrimeReduction005.
-/

set_option autoImplicit false

open Set Geometry
open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [DecidableEq G] [TopologicalSpace X]
  (K : SimplicialComplex ℝ G) (hK : K.faces.Finite) [Fintype K.vertices]
  (L : SimplicialComplex ℝ G) (hLK : L ≤ K)
  (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ L.vertices) → s ∈ L.faces)
  {N : Set X} (hN : IsClosed N) (J : N ≃ₜ K.space) (F : X → G) (g : G → N)
  (hJF : ∀ x : N, (J x : G) = F x)
  (hg : ∀ z : K.space, (g z : X) = (J.symm z : X))
  (hLs : L.space = F '' frontier N)
  (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
  (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
    MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
    (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
    (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))

include hK hLK hfull hN J F g hJF hg hLs hpure hstars

open Classical in
/-- Whole original chart stars produce the one/two count on the
literal triangle/tetrahedron cochain labels. No coface count is an
input to this theorem. See Dehn derivation 012 and PrimeReduction005. -/
theorem original_chart_stars_tetrahedron_cofaces :
    ∀ t : Triangle K.vertexAbstractComplex.toPreAbstractSimplicialComplex,
      (tetrahedronCofaces K.vertexAbstractComplex.toPreAbstractSimplicialComplex t).card =
        if t.val.map (Function.Embedding.subtype _) ∈ L.faces then 1 else 2 := by
  classical
  have hboundary (z : G) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier N ↔ z ∈ L.space := by
    rw [hLs]
    exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hinc := PoincareMT.M76.original_chart_stars_facet_incidence
    K hK L hLK hfull J g hg hboundary hpure hstars
  intro t
  let s : Finset G := t.val.map (Function.Embedding.subtype _)
  have hs : s ∈ K.faces := t.property.1
  have hsc : s.card = 3 := by
    dsimp only [s]
    rw [Finset.card_map]
    exact t.property.2
  have hcount : (K.faceLink s).vertices.ncard =
      {q : Finset G | q ∈ K.faces ∧ q.card = 4 ∧ s ⊆ q}.ncard := by
    simpa only [hsc] using K.ncard_faceLink_vertices_eq_cofaces s
  rw [K.tetrahedronCofaces_card_eq_original t]
  change {q : Finset G | q ∈ K.faces ∧ q.card = 4 ∧ s ⊆ q}.ncard =
    if s ∈ L.faces then 1 else 2
  rw [← hcount]
  by_cases h : s ∈ L.faces
  · rw [if_pos h]
    exact (hinc s hs hsc).1 h
  · rw [if_neg h]
    exact (hinc s hs hsc).2 h

open Classical in
/-- The actual sum of every tetrahedron has as its boundary exactly
the whole original frontier mark, and this marked chain is a cycle.
All counts come from the retained original geometry.
See Dehn derivation 012. -/
theorem original_chart_stars_total_boundary :
    let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
    let B : Triangle A → Prop := fun t =>
      t.val.map (Function.Embedding.subtype _) ∈ L.faces
    (triangleCoboundary A).dualMap (totalTetrahedronChain A) = markedTriangleChain A B ∧
      (edgeCoboundary A).dualMap (markedTriangleChain A B) = 0 := by
  classical
  have hcofaces := original_chart_stars_tetrahedron_cofaces
    K hK L hLK hfull hN J F g hJF hg hLs hpure hstars
  exact ⟨boundary3_total_eq_marked _ _ hcofaces, boundary2_marked_eq_zero _ _ hcofaces⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.RelativeTetrahedronChains
section
/-!
# Relative top chains on the actual tetrahedral complex

The original one/two coface count propagates chain coefficients across
the actual tetrahedron graph. Nonempty original boundary is used only
for injectivity. See Hatcher, Algebraic Topology, p. 238 and Dehn014.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- Two distinct tetrahedra at a common original triangle are all its
cofaces, and the triangle is not marked as boundary.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem tetrahedronCofaces_eq_pair_of_distinct
    (B : Triangle A → Prop)
    (hcofaces : ∀ t : Triangle A,
      (tetrahedronCofaces A t).card = if B t then 1 else 2)
    (t : Triangle A) (q r : Tetrahedron A) (hqr : q ≠ r)
    (htq : t.val ⊆ q.val) (htr : t.val ⊆ r.val) :
    ¬ B t ∧ tetrahedronCofaces A t = {q, r} := by
  classical
  have hq : q ∈ tetrahedronCofaces A t := Finset.mem_filter.mpr ⟨Finset.mem_univ q, htq⟩
  have hr : r ∈ tetrahedronCofaces A t := Finset.mem_filter.mpr ⟨Finset.mem_univ r, htr⟩
  have hpair : {q, r} ⊆ tetrahedronCofaces A t :=
    Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩
  have hle : 2 ≤ (tetrahedronCofaces A t).card := by
    simpa only [Finset.card_pair hqr] using Finset.card_le_card hpair
  have hnot : ¬ B t := by
    intro ht
    rw [hcofaces t, if_pos ht] at hle
    omega
  refine ⟨hnot, (Finset.eq_of_subset_of_card_le hpair ?_).symm⟩
  rw [hcofaces t, if_neg hnot, Finset.card_pair hqr]

open Classical in
/-- A tetrahedral chain whose boundary is supported on the full
original boundary has one common coefficient on every tetrahedron.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem exists_scalar_total_of_relative_boundary
    (B : Triangle A → Prop)
    (hcofaces : ∀ t : Triangle A,
      (tetrahedronCofaces A t).card = if B t then 1 else 2)
    (hconn : (tetrahedronGraph A).Connected)
    (c : Module.Dual (ZMod 2) (Tetrahedron A → ZMod 2))
    (hrelative : ∀ t : Triangle A, ¬ B t →
      (triangleCoboundary A).dualMap c (Pi.single t 1) = 0) :
    ∃ r : ZMod 2, c = r • totalTetrahedronChain A ∧
      (triangleCoboundary A).dualMap c = r • markedTriangleChain A B := by
  classical
  have hadj {q r : Tetrahedron A} (hqr : (tetrahedronGraph A).Adj q r) :
      c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨hne, t, htq, htr⟩ := hqr
    obtain ⟨hnot, hpair⟩ :=
      tetrahedronCofaces_eq_pair_of_distinct A B hcofaces t q r hne htq htr
    have hz := hrelative t hnot
    rw [boundary3_single_eq_sum_coordinates, hpair, Finset.sum_pair hne] at hz
    exact CharTwo.add_eq_zero.mp hz
  have hconstant (q r : Tetrahedron A) : c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨p⟩ := hconn.preconnected q r
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨q⟩ := hconn.nonempty
  let r := c (Pi.single q 1)
  have hc : c = r • totalTetrahedronChain A :=
    tetrahedronChain_eq_smul_total_of_coordinates A c r (fun t => hconstant t q)
  refine ⟨r, hc, ?_⟩
  rw [hc, map_smul, boundary3_total_eq_marked A B hcofaces]

open Classical in
/-- An actual boundary triangle makes the literal third boundary
injective. Its existence will come from the original rim and the
produced boundary purity. See Dehn derivation 014. -/
theorem boundary3_injective_of_boundary_nonempty
    (B : Triangle A → Prop)
    (hcofaces : ∀ t : Triangle A,
      (tetrahedronCofaces A t).card = if B t then 1 else 2)
    (hconn : (tetrahedronGraph A).Connected) (hne : ∃ t : Triangle A, B t) :
    Function.Injective (triangleCoboundary A).dualMap := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨r, hcr, hboundary⟩ := exists_scalar_total_of_relative_boundary A B hcofaces
    hconn c (fun t _ => by rw [hc]; rfl)
  obtain ⟨t, ht⟩ := hne
  have hz : (r • markedTriangleChain A B) (Pi.single t 1) = 0 := by
    rw [← hboundary, hc]
    rfl
  have hr : r = 0 := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, markedTriangleChain_single,
      if_pos ht, mul_one] using hz
  rw [hcr, hr, zero_smul]

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalTetrahedronChains
section
/-!
# Relative top chains of the same original domain model

The original chart stars produce all link connectedness and facet
counts. A point of the full original frontier produces a boundary
triangle through the actual boundary-surface charts and purity.
See Dehn derivation 014 and PrimeReduction006.
-/

set_option autoImplicit false

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [DecidableEq G] [TopologicalSpace X]
  (K : SimplicialComplex ℝ G) (hK : K.faces.Finite) [Fintype K.vertices]
  (L : SimplicialComplex ℝ G) (hLK : L ≤ K)
  (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ L.vertices) → s ∈ L.faces)
  {N : Set X} (hN : IsClosed N) (J : N ≃ₜ K.space) (F : X → G) (g : G → N)
  (hJF : ∀ x : N, (J x : G) = F x)
  (hg : ∀ z : K.space, (g z : X) = (J.symm z : X))
  (hLs : L.space = F '' frontier N)
  (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
  (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
    MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
    (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
    (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))

include hK hLK hfull hN J F g hJF hg hLs hpure hstars

omit [Fintype K.vertices] in
/-- The actual original charts construct connectedness of the
tetrahedron graph on the literal original vertex labels.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem original_chart_stars_tetrahedron_connected (hconn : IsConnected K.space) :
    (tetrahedronGraph K.vertexAbstractComplex.toPreAbstractSimplicialComplex).Connected := by
  have hboundary (z : G) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier N ↔ z ∈ L.space := by
    rw [hLs]
    exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hlinks := PoincareMT.M76.original_chart_stars_connected_links
    K hK L hLK hfull J g hg hboundary hstars
  exact K.vertex_tetrahedronGraph_connected
    (K.tetrahedronGraph_connected_of_isConnected hK hpure hconn hlinks)

open Classical in
/-- Relative top-chain uniqueness on this same original marked
model consumes no supplied incidence or link-connectivity result.
See Dehn derivation 014. -/
theorem original_chart_stars_relative_top_chain (hconn : IsConnected K.space)
    (c : Module.Dual (ZMod 2)
      (Tetrahedron K.vertexAbstractComplex.toPreAbstractSimplicialComplex → ZMod 2))
    (hrelative : ∀ t : Triangle K.vertexAbstractComplex.toPreAbstractSimplicialComplex,
      t.val.map (Function.Embedding.subtype _) ∉ L.faces →
        (triangleCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex).dualMap c
          (Pi.single t 1) = 0) :
    let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
    let B : Triangle A → Prop := fun t =>
      t.val.map (Function.Embedding.subtype _) ∈ L.faces
    ∃ r : ZMod 2, c = r • totalTetrahedronChain A ∧
      (triangleCoboundary A).dualMap c = r • markedTriangleChain A B := by
  exact exists_scalar_total_of_relative_boundary _ _
    (original_chart_stars_tetrahedron_cofaces
      K hK L hLK hfull hN J F g hJF hg hLs hpure hstars)
    (original_chart_stars_tetrahedron_connected
      K hK L hLK hfull hN J F g hJF hg hLs hpure hstars hconn) c (by
        intro t ht
        apply Eq.trans _ (hrelative t ht)
        congr 1
        funext q
        by_cases hq : q = t
        · subst q
          simp
        · simp [hq])

open Classical in
/-- An actual point of the whole original frontier produces a marked
triangle using the constructed surface charts, and hence injectivity
of the original third boundary. See Dehn derivation 014. -/
theorem original_chart_stars_boundary3_injective (hconn : IsConnected K.space)
    (hfront : (frontier N).Nonempty) :
    Function.Injective
      (triangleCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex).dualMap := by
  classical
  have hboundary (z : G) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier N ↔ z ∈ L.space := by
    rw [hLs]
    exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hsurface := PoincareMT.M76.original_boundary_surface_incidence
    K L hK hLK hN.frontier_subset J g hg hboundary hstars
  obtain ⟨x, hx⟩ := hfront
  have hxL : F x ∈ L.space := hLs.symm ▸ mem_image_of_mem F hx
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp hxL
  obtain ⟨t, ht, _, htc⟩ := hsurface.1 s hs
  let tg : Triangle K.toPreAbstractSimplicialComplex := ⟨t, hLK ht, htc⟩
  let tv : Triangle K.vertexAbstractComplex.toPreAbstractSimplicialComplex :=
    (K.vertexFaceEquiv 3).symm tg
  have htv : tv.val.map (Function.Embedding.subtype _) ∈ L.faces := by
    rw [K.vertexFaceEquiv_symm_map]
    exact ht
  exact boundary3_injective_of_boundary_nonempty _ _
    (original_chart_stars_tetrahedron_cofaces
      K hK L hLK hfull hN J F g hJF hg hLs hpure hstars)
    (original_chart_stars_tetrahedron_connected
      K hK L hLK hfull hN J F g hJF hg hLs hpure hstars hconn) ⟨tv, htv⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coverings.Mathlib.CoveringPullback
section
/-!
# The literal pullback of a covering

The total space is a subtype of the original product. Pulling back each
original trivialization proves that its first projection is a covering;
the complete fibers retain their original topology and cardinality.
This is the open-to-compact terminal-stage transfer in M76 Dehn
derivation 002 and shared derivation 318, item 3, on the route to
Hatcher's Theorem 3.1, pp. 45--46.
-/

set_option autoImplicit false

open Set

namespace CoveringPullback

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The literal product-subtype pullback, with its existing subtype
topology. See Dehn derivation 002. -/
abbrev Total (p : E → X) (f : Y → X) := {z : Y × E // f z.1 = p z.2}

/-- The original first-coordinate projection of the pullback.
See Dehn derivation 002. -/
def proj (p : E → X) (f : Y → X) : Total p f → Y := fun z => z.1.1

omit [TopologicalSpace X] in
/-- The pullback projection is continuous in the product-subtype
topology, independently of whether the original map covers.
See Dehn derivation 002. -/
theorem continuous_proj (p : E → X) (f : Y → X) : Continuous (proj p f) :=
  continuous_fst.comp continuous_subtype_val

/-- The entire fiber over a point is the entire original fiber over its
image. No surjectivity or finiteness is assumed. See Dehn derivation 002. -/
def fiberHomeomorph (p : E → X) (f : Y → X) (y : Y) :
    (proj p f ⁻¹' {y}) ≃ₜ (p ⁻¹' {f y}) where
  toFun z := ⟨z.1.1.2, z.1.2.symm.trans (congrArg f z.2)⟩
  invFun e := ⟨⟨(y, e.1), e.2.symm⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext z.2.symm rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

omit [TopologicalSpace X] in
/-- Pullback retains the literal set cardinality of every fiber.
See Dehn derivation 002. -/
theorem fiber_ncard (p : E → X) (f : Y → X) (y : Y) :
    (proj p f ⁻¹' {y}).ncard = (p ⁻¹' {f y}).ncard :=
  ncard_congr' (fiberHomeomorph p f y).toEquiv

/-- Pulling back the actual local trivializations along a continuous
map constructs an actual covering on the product subtype.
See Dehn derivation 002 and shared derivation 318, item 3. -/
theorem isCoveringMap {p : E → X} (hp : IsCoveringMap p)
    {f : Y → X} (hf : Continuous f) : IsCoveringMap (proj p f) := by
  intro y
  obtain ⟨hdisc, U, hyU, hU, _, H, hH⟩ := hp (f y)
  let : DiscreteTopology (p ⁻¹' {f y}) := hdisc
  let V : Set Y := f ⁻¹' U
  let L : (proj p f ⁻¹' V) → (p ⁻¹' U) := fun z =>
    ⟨z.1.1.2, by
      change p z.1.1.2 ∈ U
      rw [← z.1.2]
      exact z.2⟩
  have hL : Continuous L :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let T : (proj p f ⁻¹' V) ≃ₜ V × (p ⁻¹' {f y}) :=
    { toFun := fun z => (⟨proj p f z, z.2⟩, (H (L z)).2)
      invFun := fun z =>
        ⟨⟨(z.1.1, (H.symm (⟨f z.1, z.1.2⟩, z.2) : E)), by
          have hh := hH (H.symm (⟨f z.1, z.1.2⟩, z.2))
          simpa only [H.apply_symm_apply] using hh⟩, z.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have hbase : (⟨f (proj p f z), z.2⟩ : U) = (H (L z)).1 := by
            apply Subtype.ext
            exact z.1.2.trans (hH (L z)).symm
          change (H.symm (⟨f (proj p f z), z.2⟩, (H (L z)).2) : E) = z.1.1.2
          rw [hbase]
          exact congrArg Subtype.val (H.symm_apply_apply (L z))
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · change (H (H.symm (⟨f z.1, z.1.2⟩, z.2))).2 = z.2
          rw [H.apply_symm_apply]
      continuous_toFun :=
        ((continuous_proj p f).comp continuous_subtype_val).subtype_mk _ |>.prodMk
          (continuous_snd.comp (H.continuous.comp hL))
      continuous_invFun := by
        fun_prop }
  have hV : IsOpen V := hU.preimage hf
  have heven : IsEvenlyCovered (proj p f) y (p ⁻¹' {f y}) :=
    ⟨hdisc, V, hyU, hV, hV.preimage (continuous_proj p f), T, fun _ => rfl⟩
  exact heven.to_isEvenlyCovered_preimage

end CoveringPullback
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.CoveringHomeomorphLift
section
/-!
# Homeomorphic endpoints of lifted homotopies

Lift a homotopy from the identity to a homeomorphism through
an arbitrary covering map. Reversing the base homotopy supplies
an inverse to its lifted endpoint. No intermediate map is
assumed invertible. See Hamilton 1976, p. 67, Hatcher,
Propositions 1.30 and 1.34, and M76 derivation 89.
-/

set_option autoImplicit false

open Function unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} (hp : IsCoveringMap p)

/-- Pull a homotopy starting at the identity back to the covering
space, lifting it from the identity. See Hamilton p. 67 and
M76 derivation 89. -/
noncomputable def identityHomotopyLift {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) : C(I × E, E) :=
  hp.liftHomotopy
    ⟨fun te => H (te.1, p te.2),
      H.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
    (ContinuousMap.id E) (fun e => H.apply_zero (p e))

/-- The lifted homotopy covers the original one. See Hatcher
Proposition 1.30 and M76 derivation 89. -/
theorem identityHomotopyLift_lifts {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) (t : I) (e : E) :
    p (hp.identityHomotopyLift H (t, e)) = H (t, p e) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, e)

/-- The lift starts from the identity on the entire covering
space. See Hatcher Proposition 1.30 and M76 derivation 89. -/
theorem identityHomotopyLift_zero {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) (e : E) :
    hp.identityHomotopyLift H (0, e) = e :=
  hp.liftHomotopy_zero _ _ _ e

/-- Reversing a lifted homotopy at its endpoint recovers the
initial point. This is the inverse calculation for Hamilton's
torus lift, p. 67; see M76 derivation 89. -/
theorem identityHomotopyLift_reverse
    {g : X ≃ₜ X} (H : (ContinuousMap.id X).Homotopy ⟨g, g.continuous⟩)
    (R : (ContinuousMap.id X).Homotopy ⟨g.symm, g.symm.continuous⟩)
    (hR : ∀ t x, R (t, x) = H (σ t, g.symm x)) (e : E) :
    hp.identityHomotopyLift R (1, hp.identityHomotopyLift H (1, e)) = e := by
  let L := hp.identityHomotopyLift H
  let K := hp.identityHomotopyLift R
  have he : p (L (1, e)) = g (p e) :=
    (hp.identityHomotopyLift_lifts H 1 e).trans (H.apply_one _)
  have hpaths : (fun t : I => K (t, L (1, e))) = fun t => L (σ t, e) := by
    refine hp.eq_of_comp_eq
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (continuous_symm.prodMk continuous_const)) ?_ 0 ?_
    · funext t
      change p (K (t, L (1, e))) = p (L (σ t, e))
      rw [hp.identityHomotopyLift_lifts R, hp.identityHomotopyLift_lifts H (σ t) e,
        hR, he, g.symm_apply_apply]
    · rw [hp.identityHomotopyLift_zero R, symm_zero]
  have h := congrFun hpaths 1
  simpa only [symm_one, identityHomotopyLift_zero, L, K] using h

/-- A homeomorphism homotopic to the identity has a homeomorphic
lift. The returned lift comes with the whole lifted homotopy.
See Hamilton p. 67 and M76 derivation 89. -/
theorem exists_homeomorph_lift_of_homotopy
    (g : X ≃ₜ X) (H : (ContinuousMap.id X).Homotopy ⟨g, g.continuous⟩) :
    ∃ G : E ≃ₜ E, ∀ e, G e = hp.identityHomotopyLift H (1, e) := by
  let R : (ContinuousMap.id X).Homotopy ⟨g.symm, g.symm.continuous⟩ :=
    { toFun tx := H (σ tx.1, g.symm tx.2)
      continuous_toFun := H.continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk
          (g.symm.continuous.comp continuous_snd))
      map_zero_left := fun x => by
        rw [symm_zero, H.apply_one]
        exact g.apply_symm_apply x
      map_one_left := fun x => by
        change H (σ 1, g.symm x) = g.symm x
        rw [symm_one]
        exact H.apply_zero (g.symm x) }
  let L := hp.identityHomotopyLift H
  let K := hp.identityHomotopyLift R
  refine ⟨{ toFun := fun e => L (1, e)
            invFun := fun e => K (1, e)
            left_inv := hp.identityHomotopyLift_reverse H R (fun _ _ => rfl)
            right_inv := ?_
            continuous_toFun := L.continuous.comp (continuous_const.prodMk continuous_id)
            continuous_invFun := K.continuous.comp (continuous_const.prodMk continuous_id) },
    fun _ => rfl⟩
  apply hp.identityHomotopyLift_reverse R H
  intro t x
  change H (t, x) = H (σ (σ t), g.symm (g x))
  rw [symm_symm, g.symm_apply_apply]

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.CoveringLiftRelative
section
/-!
# Relative and deck-equivariant lifts

Uniqueness of path lifting preserves a relative fixed set and
makes the lifted endpoint commute with deck transformations.
See Hamilton 1976, p. 67, Hatcher Proposition 1.34, and
M76 derivation 89.
-/

set_option autoImplicit false

open Function Set unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} (hp : IsCoveringMap p)

/-- The lift from the identity commutes with every continuous
deck map. See Hamilton p. 67 and M76 derivation 89. -/
theorem identityHomotopyLift_deck {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f)
    (d : C(E, E)) (hd : p ∘ d = p) (t : I) (e : E) :
    hp.identityHomotopyLift H (t, d e) = d (hp.identityHomotopyLift H (t, e)) := by
  let L := hp.identityHomotopyLift H
  have hpaths : (fun s : I => L (s, d e)) = fun s => d (L (s, e)) := by
    refine hp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (d.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
      ?_ 0 ?_
    · funext s
      change p (L (s, d e)) = p (d (L (s, e)))
      calc
        p (L (s, d e)) = H (s, p (d e)) := hp.identityHomotopyLift_lifts H s (d e)
        _ = H (s, p e) := congrArg (fun x => H (s, x)) (congrFun hd e)
        _ = p (L (s, e)) := (hp.identityHomotopyLift_lifts H s e).symm
        _ = p (d (L (s, e))) := (congrFun hd (L (s, e))).symm
    · rw [hp.identityHomotopyLift_zero, hp.identityHomotopyLift_zero]
  exact congrFun hpaths t

/-- A base point fixed for the whole homotopy has every point
of its fiber fixed by the lifted homotopy. See Hamilton p. 67
and M76 derivation 89. -/
theorem identityHomotopyLift_fixed {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) {e : E}
    (he : ∀ t, H (t, p e) = p e) (t : I) :
    hp.identityHomotopyLift H (t, e) = e := by
  have h := hp.const_of_comp (g := fun s : I => hp.identityHomotopyLift H (s, e))
    ((hp.identityHomotopyLift H).continuous.comp
      (continuous_id.prodMk continuous_const))
    (fun s s' => by
      simp only [identityHomotopyLift_lifts, he]) t 0
  exact h.trans (hp.identityHomotopyLift_zero H e)

include hp in
/-- A relative homotopy from the identity to a homeomorphism
produces a relative homeomorphic lift commuting with all deck
maps. See Hamilton p. 67 and M76 derivation 89. -/
theorem exists_relative_homeomorph_lift (g : X ≃ₜ X) (S : Set X)
    (H : (ContinuousMap.id X).HomotopyRel ⟨g, g.continuous⟩ S) :
    ∃ G : E ≃ₜ E,
      (∀ e, p (G e) = g (p e)) ∧
      (∀ e, p e ∈ S → G e = e) ∧
      (∀ (d : C(E, E)), p ∘ d = p → ∀ e, G (d e) = d (G e)) ∧
      Nonempty ((ContinuousMap.id E).HomotopyRel ⟨G, G.continuous⟩ (p ⁻¹' S)) := by
  obtain ⟨G, hG⟩ := hp.exists_homeomorph_lift_of_homotopy g H.toHomotopy
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [hG, hp.identityHomotopyLift_lifts]
    exact H.apply_one _
  · intro e he
    rw [hG]
    exact hp.identityHomotopyLift_fixed H.toHomotopy (fun t => H.eq_fst t he) 1
  · intro d hd e
    rw [hG, hG]
    exact hp.identityHomotopyLift_deck H.toHomotopy d hd 1 e
  · exact ⟨{ toContinuousMap := hp.identityHomotopyLift H.toHomotopy
             map_zero_left := hp.identityHomotopyLift_zero H.toHomotopy
             map_one_left := fun e => (hG e).symm
             prop' := fun t e he =>
               hp.identityHomotopyLift_fixed H.toHomotopy (fun s => H.eq_fst s he) t }⟩

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.CoveringDeformationRetraction
section
/-!

# Lifting strong deformations through covering maps

The homotopy lift from the identity fixes the whole preimage
of the retained set. Its endpoint range is exactly that full
preimage, which is therefore connected when the total space
is connected. See Hatcher, Theorem 3.1 proof, p. 45 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} (hp : IsCoveringMap p)

include hp

/-- A strong deformation lifts from the identity to a strong
deformation onto the entire preimage of its retained set.
The complete projection formula and exact endpoint range
are retained. Covering surjectivity is unnecessary.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_relative_deformation_lift {A : Set X} {f : C(X, X)}
    (H : (ContinuousMap.id X).HomotopyRel f A) (hf : ∀ x, f x ∈ A) :
    ∃ (g : C(E, E)) (L : (ContinuousMap.id E).HomotopyRel g (p ⁻¹' A)),
      (∀ (t : I) (e : E), p (L (t, e)) = H (t, p e)) ∧
      range g = p ⁻¹' A := by
  let T := hp.identityHomotopyLift H.toHomotopy
  let g : C(E, E) :=
    ⟨fun e => T (1, e), T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let L : (ContinuousMap.id E).HomotopyRel g (p ⁻¹' A) :=
    { toContinuousMap := T
      map_zero_left := hp.identityHomotopyLift_zero H.toHomotopy
      map_one_left := fun _ => rfl
      prop' := fun t e he =>
        hp.identityHomotopyLift_fixed H.toHomotopy (fun s => H.eq_fst s he) t }
  refine ⟨g, L, hp.identityHomotopyLift_lifts H.toHomotopy, ?_⟩
  ext e
  constructor
  · rintro ⟨z, rfl⟩
    change p (T (1, z)) ∈ A
    rw [hp.identityHomotopyLift_lifts H.toHomotopy, H.toHomotopy.apply_one]
    exact hf (p z)
  · intro he
    exact ⟨e, hp.identityHomotopyLift_fixed H.toHomotopy (fun s => H.eq_fst s he) 1⟩

/-- The complete inverse image of a strong deformation
retract is connected whenever the covering total space is
connected. This supplies the connected lifted image used in
Hatcher's tower. See Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem isConnected_preimage_of_deformation [ConnectedSpace E]
    {A : Set X} {f : C(X, X)}
    (H : (ContinuousMap.id X).HomotopyRel f A) (hf : ∀ x, f x ∈ A) :
    IsConnected (p ⁻¹' A) := by
  obtain ⟨g, _, _, hg⟩ := hp.exists_relative_deformation_lift H hf
  rw [← hg]
  exact isConnected_range g.continuous

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coverings.Mathlib.CompactTerminalCover
section
/-!
# Transfer of the terminal covering obstruction to a compact stage

An open tower stage and its compact relative neighborhood strongly
deform onto the same literal image. A connected cover of the compact
neighborhood pulls back to a connected cover of the open stage.
This is precisely shared M76 derivation 318, item 3, and Dehn
derivation 002, needed before Hatcher's terminal-boundary argument,
Theorem 3.1, p. 46. No spherical-boundary conclusion is asserted here.
-/

set_option autoImplicit false

open Set unitInterval

namespace ContinuousMap.Homotopy

/-- Paths along a homotopy from the identity place the entire space in
the connected component containing the endpoint range. Only connectedness
of that range is needed. See Dehn derivation 002. -/
theorem connectedSpace_of_range {X : Type*} [TopologicalSpace X]
    {f : C(X, X)} (H : (ContinuousMap.id X).Homotopy f)
    (hf : IsConnected (range f)) : ConnectedSpace X := by
  obtain ⟨a, ha⟩ := hf.nonempty
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨a, eq_univ_of_forall fun x => ?_⟩
  have hfa : f x ∈ connectedComponent a :=
    hf.subset_connectedComponent ha (mem_range_self x)
  have hxf : x ∈ connectedComponent (f x) :=
    pathComponent_subset_component (f x) ⟨(H.evalAt x).symm⟩
  rw [connectedComponent_eq hfa]
  exact hxf

end ContinuousMap.Homotopy

namespace IsCoveringMap

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- The literal pullback along the endpoint of the open deformation is
connected when the compact relative stage has a connected covering.
Both strong deformations retain the same complete image; no equation
between either homotopy and its retraction is assumed. See Dehn
derivation 002 and shared derivation 318, item 3. -/
theorem connectedSpace_pullback_of_common_deformation
    {N A : Set X} (hAN : A ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r A)
    (hr : ∀ x, r x ∈ A)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' A))
    (hs : ∀ n, (s n : X) ∈ A)
    {p : E → N} (hp : IsCoveringMap p) [ConnectedSpace E] :
    ConnectedSpace (CoveringPullback.Total p (fun x => (⟨r x, hAN (hr x)⟩ : N))) := by
  let f : C(X, N) := ⟨fun x => ⟨r x, hAN (hr x)⟩, r.continuous.subtype_mk _⟩
  let Q := CoveringPullback.Total p f
  let q : Q → X := CoveringPullback.proj p f
  have hq : IsCoveringMap q := CoveringPullback.isCoveringMap hp f.continuous
  have hrfix (a : X) (ha : a ∈ A) : r a = a := by
    rw [← H.toHomotopy.apply_one a]
    exact H.eq_fst 1 ha
  let B : Set E := p ⁻¹' (Subtype.val ⁻¹' A)
  have hB : IsConnected B := hp.isConnected_preimage_of_deformation K hs
  let : ConnectedSpace B := isConnected_iff_connectedSpace.mp hB
  let j : B → Q := fun e =>
    ⟨((p e : X), e), Subtype.ext (hrfix (p e) e.2)⟩
  have hj : Continuous j :=
    ((continuous_subtype_val.comp (hp.continuous.comp continuous_subtype_val)).prodMk
      continuous_subtype_val).subtype_mk _
  have hjrange : range j = q ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨e, rfl⟩
      exact e.2
    · intro hz
      have hpz : (p z.1.2 : X) = z.1.1 :=
        (congrArg Subtype.val z.2).symm.trans (hrfix z.1.1 hz)
      have heB : z.1.2 ∈ B := by
        change (p z.1.2 : X) ∈ A
        rw [hpz]
        exact hz
      refine ⟨⟨z.1.2, heB⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext hpz rfl
  have hqA : IsConnected (q ⁻¹' A) := hjrange ▸ isConnected_range hj
  obtain ⟨g, L, _, hg⟩ := hq.exists_relative_deformation_lift H hr
  exact L.toHomotopy.connectedSpace_of_range (hg.symm ▸ hqA)

/-- A connected two-sheet covering of the compact relative neighborhood
constructs a connected two-sheet covering of the same original open
stage. The total space is explicitly the product-subtype pullback, so
its universe is the maximum of the original base and covering universes.
See Dehn derivation 002 and shared derivation 318, item 3. -/
theorem exists_two_sheet_pullback_of_common_deformation
    {N A : Set X} (hAN : A ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r A)
    (hr : ∀ x, r x ∈ A)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' A))
    (hs : ∀ n, (s n : X) ∈ A)
    {p : E → N} (hp : IsCoveringMap p) [ConnectedSpace E]
    (hcard : ∀ n : N, (p ⁻¹' {n}).ncard = 2) :
    let f : X → N := fun x => ⟨r x, hAN (hr x)⟩
    IsCoveringMap (CoveringPullback.proj p f) ∧
      ConnectedSpace (CoveringPullback.Total p f) ∧
      ∀ x : X, (CoveringPullback.proj p f ⁻¹' {x}).ncard = 2 := by
  dsimp only
  refine ⟨CoveringPullback.isCoveringMap hp (r.continuous.subtype_mk _),
    hp.connectedSpace_pullback_of_common_deformation hAN H hr K hs, ?_⟩
  intro x
  rw [CoveringPullback.fiber_ncard]
  exact hcard _

end IsCoveringMap
end
