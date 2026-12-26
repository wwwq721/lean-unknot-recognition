-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL024
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL049

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.Mathlib.RelativeChartRestriction
section
/-!
# Literal chart restriction to corresponding subspaces

The source and target are open in their own subtype topologies.
The original sets need not be open in their ambient spaces. See
rigidity derivation013, section3a.
-/

set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict the actual chart and inverse to corresponding subspaces,
retaining both whole domains and every original coordinate value.
See rigidity derivation013, section3a. -/
theorem IsImage.exists_subtype_chart
    {e : OpenPartialHomeomorph X Y} {A : Set X} {B : Set Y}
    (h : e.IsImage A B) (x : A) (hx : (x : X) ∈ e.source) :
    ∃ r : OpenPartialHomeomorph A B,
      r.source = (Subtype.val : A → X) ⁻¹' e.source ∧
      r.target = (Subtype.val : B → Y) ⁻¹' e.target ∧
      (∀ a ∈ r.source, (r a : Y) = e a) ∧
      ∀ b ∈ r.target, (r.symm b : X) = e.symm b := by
  let U : TopologicalSpace.Opens A :=
    ⟨(Subtype.val : A → X) ⁻¹' e.source,
      e.open_source.preimage continuous_subtype_val⟩
  let V : TopologicalSpace.Opens B :=
    ⟨(Subtype.val : B → Y) ⁻¹' e.target,
      e.open_target.preimage continuous_subtype_val⟩
  let f : U ≃ₜ V :=
    { toFun := fun a =>
        ⟨⟨e (a.val : X), (h.apply_mem_iff a.property).mpr a.val.property⟩,
          e.map_source a.property⟩
      invFun := fun b =>
        ⟨⟨e.symm (b.val : Y), (h.symm_apply_mem_iff b.property).mpr b.val.property⟩,
          e.map_target b.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Subtype.ext
        exact e.left_inv a.property
      right_inv := by
        intro b
        apply Subtype.ext
        apply Subtype.ext
        exact e.right_inv b.property
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun a => a.property)
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact e.symm.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun b => b.property) }
  let u0 : U := ⟨x, hx⟩
  let iu := U.openPartialHomeomorphSubtypeCoe ⟨u0⟩
  let iv := V.openPartialHomeomorphSubtypeCoe ⟨f u0⟩
  have hiuS : iu.source = univ := rfl
  have hiuT : iu.target = (U : Set A) := U.openPartialHomeomorphSubtypeCoe_target ⟨u0⟩
  have hivS : iv.source = univ := rfl
  have hivT : iv.target = (V : Set B) := V.openPartialHomeomorphSubtypeCoe_target ⟨f u0⟩
  let r := iu.symm.trans (f.toOpenPartialHomeomorph.trans iv)
  have hrS : r.source = (Subtype.val : A → X) ⁻¹' e.source := by
    dsimp only [r]
    simp only [trans_source, symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      hivS, preimage_univ, inter_univ, hiuT]
    rfl
  have hrT : r.target = (Subtype.val : B → Y) ⁻¹' e.target := by
    dsimp only [r]
    simp only [trans_target, symm_target, Homeomorph.toOpenPartialHomeomorph_target,
      hiuS, preimage_univ, inter_univ, hivT]
    rfl
  refine ⟨r, hrS, hrT, ?_, ?_⟩
  · intro a ha
    let u : U := ⟨a, by rwa [hrS] at ha⟩
    have hiu : iu.symm a = u := iu.left_inv (x := u) (mem_univ u)
    change (f (iu.symm a) : Y) = e a
    rw [hiu]
    rfl
  · intro b hb
    let v : V := ⟨b, by rwa [hrT] at hb⟩
    have hiv : iv.symm b = v := iv.left_inv (x := v) (mem_univ v)
    change (f.symm (iv.symm b) : X) = e.symm b
    rw [hiv]
    rfl

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.Coordinates.ZeroSliceCharts
section
/-!
# The actual zero-slice chart of a flattening chart

Restrict a zero-slice-preserving ambient chart to the given subset,
then take the product with its normal coordinate and invert the
original chart. See Brown1962, Lemma6, pp338--339 and derivation010.
-/

set_option autoImplicit false

open Set

namespace BrownCollar

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- Restriction of the actual ambient chart to its zero slice.
Both inverse maps are literal restrictions of the supplied chart.
See Brown1962, Lemma6 and Brown derivation010. -/
noncomputable def zeroSliceHomeomorph
    (e : OpenPartialHomeomorph X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) :
    ↥((Subtype.val : S → X) ⁻¹' e.source) ≃ₜ
      ↥((fun p : P => (p, (0 : ℝ))) ⁻¹' e.target) := by
  let W := (Subtype.val : S → X) ⁻¹' e.source
  let T := (fun p : P => (p, (0 : ℝ))) ⁻¹' e.target
  have hzero (z : W) : (e (z.val : X)).2 = 0 :=
    (hpair _ z.property).mp z.val.property
  have hcoord (z : W) : ((e (z.val : X)).1, (0 : ℝ)) = e (z.val : X) :=
    Prod.ext rfl (hzero z).symm
  have hinv (p : T) : e.symm (p.val, 0) ∈ S := by
    apply (hpair _ (e.map_target p.property)).mpr
    rw [e.right_inv p.property]
  refine
    { toFun := fun z => ⟨(e (z.val : X)).1, by
        change ((e (z.val : X)).1, (0 : ℝ)) ∈ e.target
        rw [hcoord z]
        exact e.map_source z.property⟩
      invFun := fun p => ⟨⟨e.symm (p.val, 0), hinv p⟩, e.map_target p.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change e.symm ((e (z.val : X)).1, 0) = (z.val : X)
    rw [hcoord z]
    exact e.left_inv z.property
  · intro p
    apply Subtype.ext
    exact congrArg Prod.fst (e.right_inv p.property)
  · apply Continuous.subtype_mk
    exact continuous_fst.comp (e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.property))
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact e.symm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun p => p.property)

/-- The zero-slice homeomorphism is an actual open partial chart on
the original subset, with its complete source, target, and formula.
See Brown1962, Lemma6 and Brown derivation010. -/
theorem exists_zeroSliceChart
    (e : OpenPartialHomeomorph X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ phi : OpenPartialHomeomorph S P,
      phi.source = (Subtype.val : S → X) ⁻¹' e.source ∧
      phi.target = (fun p : P => (p, (0 : ℝ))) ⁻¹' e.target ∧
      ∀ s ∈ phi.source, phi s = (e (s : X)).1 := by
  let W : TopologicalSpace.Opens S :=
    ⟨(Subtype.val : S → X) ⁻¹' e.source, e.open_source.preimage continuous_subtype_val⟩
  let T : TopologicalSpace.Opens P :=
    ⟨(fun p : P => (p, (0 : ℝ))) ⁻¹' e.target,
      e.open_target.preimage (continuous_id.prodMk continuous_const)⟩
  let f : W ≃ₜ T := zeroSliceHomeomorph e S hpair
  let w0 : W := ⟨x, hx⟩
  let iw := W.openPartialHomeomorphSubtypeCoe ⟨w0⟩
  let it := T.openPartialHomeomorphSubtypeCoe ⟨f w0⟩
  have hiwS : iw.source = univ := rfl
  have hiwT : iw.target = (W : Set S) := W.openPartialHomeomorphSubtypeCoe_target ⟨w0⟩
  have hitS : it.source = univ := rfl
  have hitT : it.target = (T : Set P) := T.openPartialHomeomorphSubtypeCoe_target ⟨f w0⟩
  let phi := iw.symm.trans (f.toOpenPartialHomeomorph.trans it)
  have hphiS : phi.source = (Subtype.val : S → X) ⁻¹' e.source := by
    dsimp only [phi]
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, hitS, preimage_univ, inter_univ, hiwT]
    rfl
  have hphiT : phi.target = (fun p : P => (p, (0 : ℝ))) ⁻¹' e.target := by
    dsimp only [phi]
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      Homeomorph.toOpenPartialHomeomorph_target, hiwS, preimage_univ, inter_univ, hitT]
    rfl
  refine ⟨phi, hphiS, hphiT, ?_⟩
  intro s hs
  let w : W := ⟨s, by
    change s ∈ (Subtype.val : S → X) ⁻¹' e.source
    rw [← hphiS]
    exact hs⟩
  have hiwinv : iw.symm s = w := iw.left_inv (x := w) (mem_univ w)
  change (f (iw.symm s) : P) = (e (s : X)).1
  rw [hiwinv]
  rfl

/-- The local pair chart is produced from the given ambient flattening
chart and fixes every base point in its complete source. Its zero
slice is exactly the original subset, in both directions.
See Brown1962, Lemma6 and Brown derivation010. -/
theorem exists_local_pair_chart
    (e : OpenPartialHomeomorph X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ q : OpenPartialHomeomorph (S × ℝ) X,
      (x, (0 : ℝ)) ∈ q.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → q (s, 0) = (s : X)) ∧
      ∀ z ∈ q.source, q z ∈ S ↔ z.2 = 0 := by
  obtain ⟨phi, hphiS, _, hformula⟩ := exists_zeroSliceChart e S hpair x hx
  let q := (phi.prod (OpenPartialHomeomorph.refl ℝ)).trans e.symm
  have hcoord (s : S) (hs : s ∈ phi.source) :
      (phi s, (0 : ℝ)) = e (s : X) := by
    apply Prod.ext
    · exact hformula s hs
    · have hsA : (s : X) ∈ e.source := by
        simpa only [hphiS, mem_preimage] using hs
      exact ((hpair _ hsA).mp s.property).symm
  have hxphi : x ∈ phi.source := by
    rw [hphiS]
    exact hx
  refine ⟨q, ?_, ?_, ?_⟩
  · refine ⟨⟨hxphi, mem_univ _⟩, ?_⟩
    change (phi x, (0 : ℝ)) ∈ e.target
    rw [hcoord x hxphi]
    exact e.map_source hx
  · intro s hs
    change e.symm (phi s, (0 : ℝ)) = (s : X)
    rw [hcoord s hs.1.1]
    apply e.left_inv
    simpa only [hphiS, mem_preimage] using hs.1.1
  · intro z hz
    change e.symm (phi z.1, z.2) ∈ S ↔ z.2 = 0
    exact (hpair _ (e.map_target hz.2)).trans (by
      rw [e.right_inv hz.2]
      rfl)

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.Coordinates.LocalPairChartCoordinates
section
/-!
# Literal normal coordinates of the local pair chart

The inverse-chart formula retains the signed coordinate itself, in
addition to its zero set. See Brown derivations010 and013, section4.
-/

set_option autoImplicit false

open Set

namespace BrownCollar

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- The actual pair chart fixes its complete base and has exactly
the original signed normal coordinate. Its entire target remains in
the supplied flattening domain. See Brown derivation013, section4. -/
theorem exists_local_pair_chart_with_normal
    (e : OpenPartialHomeomorph X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ q : OpenPartialHomeomorph (S × ℝ) X,
      (x, (0 : ℝ)) ∈ q.source ∧ q.target ⊆ e.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → q (s, 0) = (s : X)) ∧
      ∀ z ∈ q.source, (e (q z)).2 = z.2 := by
  obtain ⟨phi, hphiS, _, hformula⟩ := exists_zeroSliceChart e S hpair x hx
  let q := (phi.prod (OpenPartialHomeomorph.refl ℝ)).trans e.symm
  have hcoord (s : S) (hs : s ∈ phi.source) :
      (phi s, (0 : ℝ)) = e (s : X) := by
    apply Prod.ext
    · exact hformula s hs
    · have hsA : (s : X) ∈ e.source := by
        simpa only [hphiS, mem_preimage] using hs
      exact ((hpair _ hsA).mp s.property).symm
  have hxphi : x ∈ phi.source := by
    rw [hphiS]
    exact hx
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨hxphi, mem_univ _⟩, ?_⟩
    change (phi x, (0 : ℝ)) ∈ e.target
    rw [hcoord x hxphi]
    exact e.map_source hx
  · intro y hy
    exact hy.1
  · intro s hs
    change e.symm (phi s, (0 : ℝ)) = (s : X)
    rw [hcoord s hs.1.1]
    apply e.left_inv
    simpa only [hphiS, mem_preimage] using hs.1.1
  · intro z hz
    have hzE : (phi z.1, z.2) ∈ e.target := hz.2
    change (e (e.symm (phi z.1, z.2))).2 = z.2
    rw [e.right_inv hzE]

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.RelativePairProduct
section
/-!
# Relative pair products with the original normal coordinate

Restrict the original region chart to its actual tangential subspace,
then use its complete zero slice as the common base. The auxiliary
product chart is topological; its normal coordinate is literally the
one in the original chart. See rigidity derivation013, section2.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76

/-- A genuine tangential-subspace pair model gives a local product
on the original region. This includes a boundary half-plane without
replacing it by an open Euclidean plane. See rigidity013, section2. -/
theorem exists_relative_pair_product_with_normal
    {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (H : OpenPartialHomeomorph X (P × ℝ)) {R S : Set X} (T : Set P)
    (hregion : ∀ y ∈ H.source, y ∈ R ↔ (H y).1 ∈ T)
    (hdisk : ∀ y ∈ H.source, y ∈ S ↔ (H y).1 ∈ T ∧ (H y).2 = 0)
    (x : (Subtype.val : R → X) ⁻¹' S) (hx : ((x : R) : X) ∈ H.source) :
    ∃ q : OpenPartialHomeomorph (((Subtype.val : R → X) ⁻¹' S) × ℝ) R,
      (x, (0 : ℝ)) ∈ q.source ∧
      q.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → q (s, 0) = (s : R)) ∧
      (∀ z ∈ q.source, (H (q z : X)).2 = z.2) ∧
      ∀ z ∈ q.source, (q z : X) ∈ S ↔ z.2 = 0 := by
  have himage : H.IsImage R (T ×ˢ (univ : Set ℝ)) := by
    intro y hy
    exact ⟨fun ht => (hregion y hy).mpr ht.1,
      fun hR => ⟨(hregion y hy).mp hR, mem_univ _⟩⟩
  obtain ⟨r, hrS, _, hrval, _⟩ := himage.exists_subtype_chart (x : R) hx
  let c : (T ×ˢ (univ : Set ℝ)) ≃ₜ (T × ℝ) :=
    (Homeomorph.Set.prod T (univ : Set ℝ)).trans
      ((Homeomorph.refl T).prodCongr (Homeomorph.Set.univ ℝ))
  let f := r.transHomeomorph c
  have hnormal (y : R) (hy : y ∈ f.source) : (f y).2 = (H (y : X)).2 := by
    change (r y : P × ℝ).2 = (H (y : X)).2
    exact congrArg Prod.snd (hrval y hy)
  have hsource (y : R) (hy : y ∈ f.source) : (y : X) ∈ H.source := by
    change y ∈ (Subtype.val : R → X) ⁻¹' H.source
    rw [← hrS]
    exact hy
  let S' : Set R := (Subtype.val : R → X) ⁻¹' S
  have hpair : ∀ y ∈ f.source, y ∈ S' ↔ (f y).2 = 0 := by
    intro y hy
    change (y : X) ∈ S ↔ (f y).2 = 0
    rw [hnormal y hy]
    have hT : (H (y : X)).1 ∈ T := (hregion y (hsource y hy)).mp y.property
    exact (hdisk y (hsource y hy)).trans
      ⟨And.right, fun hz => ⟨hT, hz⟩⟩
  have hxf : (x : R) ∈ f.source := by
    change (x : R) ∈ r.source
    rw [hrS]
    exact hx
  obtain ⟨q, hxq, hqf, hqbase, hqnormal⟩ :=
    BrownCollar.exists_local_pair_chart_with_normal f S' hpair x hxf
  refine ⟨q, hxq, ?_, hqbase, ?_, ?_⟩
  · exact fun y hy => hsource y (hqf hy)
  · intro z hz
    exact (hnormal (q z) (hqf (q.map_source hz))).symm.trans (hqnormal z hz)
  · intro z hz
    change q z ∈ S' ↔ z.2 = 0
    rw [hpair (q z) (hqf (q.map_source hz)), hqnormal z hz]

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.SourceDiskPairProducts
section
/-!
# Local normal products on the complete original disk parameter

The actual disk embedding identifies its image in the region with the
original square. Conjugating the relative pair product retains that
whole parameter and the original PL chart's literal normal coordinate.
See rigidity derivation013, section2.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- Every original proper-disk point has an actual local product on
the same complete disk parameter. Its normal value is the original
PL chart value, while no PL assertion about the auxiliary product
chart is made. See rigidity013, section2. -/
theorem exists_original_proper_disk_pair_product
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (z : D) :
    ∃ (H : OpenPartialHomeomorph X C3) (q : OpenPartialHomeomorph (D × ℝ) R),
      j z ∈ H.source ∧ H (j z) = 0 ∧
      (∀ i,
        LocallyPiecewiseAffineOn ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        LocallyPiecewiseAffineOn (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      (z, (0 : ℝ)) ∈ q.source ∧
      q.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → (q (s, 0) : X) = j s) ∧
      (∀ w ∈ q.source, (H (q w : X)).2 = w.2) ∧
      ∀ w ∈ q.source, (q w : X) ∈ j '' D ↔ w.2 = 0 := by
  obtain ⟨H, hzH, _, hHz, hHcompat, hmodel⟩ :=
    exists_original_proper_disk_pair_chart he hj hemb hDR hproper z
  let S : Set R := (Subtype.val : R → X) ⁻¹' (j '' D)
  let f : D → S := fun a => ⟨⟨j a, hDR a.property⟩, ⟨a, a.property, rfl⟩⟩
  have hf : Topology.IsEmbedding f := by
    have hval : Topology.IsEmbedding (fun y : S => ((y : R) : X)) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    exact hval.of_comp_iff.mp hemb
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, ha, hay⟩ := y.property
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hay
  let b : D ≃ₜ S := hf.toHomeomorphOfSurjective hsurj
  have hb (a : D) : ((b a : R) : X) = j a := rfl
  have hbx : ((b z : R) : X) ∈ H.source := by rw [hb]; exact hzH
  obtain ⟨q0, hzq0, hq0H, hq00, hq0normal, hq0pair⟩ :
      ∃ q0 : OpenPartialHomeomorph (S × ℝ) R,
        (b z, (0 : ℝ)) ∈ q0.source ∧
        q0.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
        (∀ s, (s, (0 : ℝ)) ∈ q0.source → q0 (s, 0) = (s : R)) ∧
        (∀ w ∈ q0.source, (H (q0 w : X)).2 = w.2) ∧
        ∀ w ∈ q0.source, (q0 w : X) ∈ j '' D ↔ w.2 = 0 := by
    rcases hmodel with ⟨hinside, hplane⟩ | ⟨hregion, hhalfplane⟩
    · apply exists_relative_pair_product_with_normal H (univ : Set (ℝ × ℝ))
        ?_ ?_ (b z) hbx
      · intro x hx
        exact ⟨fun _ => mem_univ _, fun _ => interior_subset (hinside hx)⟩
      · intro x hx
        exact (hplane x hx).trans ⟨fun h => ⟨mem_univ _, h⟩, And.right⟩
    · exact exists_relative_pair_product_with_normal H {p : ℝ × ℝ | 0 ≤ p.1}
        hregion hhalfplane (b z) hbx
  let p := b.prodCongr (Homeomorph.refl ℝ)
  let q := p.toOpenPartialHomeomorph.trans q0
  refine ⟨H, q, hzH, hHz, hHcompat, ⟨mem_univ _, hzq0⟩, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => hq0H hy.1
  · intro a ha
    change (q0 (b a, (0 : ℝ)) : X) = j a
    rw [hq00 (b a) ha.2]
    exact hb a
  · intro w hw
    exact hq0normal (p w) hw.2
  · intro w hw
    exact hq0pair (p w) hw.2

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.FixedDiskPairProduct
section
/-!
# Normal products retaining the chosen original pair chart

Construct the relative product for a fixed actual pair chart. Its
whole original region/disk model can then be retained alongside
the normal product, without selecting a second chart. See Brown1962
Lemma6, pp.338--339 and rigidity015, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

/-- The given original pair chart produces a local product on the
whole original disk parameter, with its literal normal coordinate.
The chosen chart itself is kept fixed. See rigidity015, section3. -/
theorem exists_disk_parameter_product_of_pair_chart
    {X : Type*} [TopologicalSpace X] {R : Set X} {j : V2 → X}
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R) (H : OpenPartialHomeomorph X C3)
    (hmodel :
      (H.source ⊆ interior R ∧ ∀ x ∈ H.source, x ∈ j '' D ↔ (H x).2 = 0) ∨
      ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0))
    (z : D) (hzH : j z ∈ H.source) :
    ∃ q : OpenPartialHomeomorph (D × ℝ) R,
      (z, (0 : ℝ)) ∈ q.source ∧
      q.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → (q (s, 0) : X) = j s) ∧
      (∀ w ∈ q.source, (H (q w : X)).2 = w.2) ∧
      ∀ w ∈ q.source, (q w : X) ∈ j '' D ↔ w.2 = 0 := by
  let S : Set R := (Subtype.val : R → X) ⁻¹' (j '' D)
  let f : D → S := fun a => ⟨⟨j a, hDR a.property⟩, ⟨a, a.property, rfl⟩⟩
  have hf : Topology.IsEmbedding f := by
    have hval : Topology.IsEmbedding (fun y : S => ((y : R) : X)) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    exact hval.of_comp_iff.mp hemb
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, ha, hay⟩ := y.property
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hay)⟩
  let b : D ≃ₜ S := hf.toHomeomorphOfSurjective hsurj
  have hb (a : D) : ((b a : R) : X) = j a := rfl
  have hbx : ((b z : R) : X) ∈ H.source := by rw [hb]; exact hzH
  obtain ⟨q0, hzq0, hq0H, hq00, hq0normal, hq0pair⟩ :
      ∃ q0 : OpenPartialHomeomorph (S × ℝ) R,
        (b z, (0 : ℝ)) ∈ q0.source ∧
        q0.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
        (∀ s, (s, (0 : ℝ)) ∈ q0.source → q0 (s, 0) = (s : R)) ∧
        (∀ w ∈ q0.source, (H (q0 w : X)).2 = w.2) ∧
        ∀ w ∈ q0.source, (q0 w : X) ∈ j '' D ↔ w.2 = 0 := by
    rcases hmodel with ⟨hinside, hplane⟩ | ⟨hregion, hhalfplane⟩
    · apply exists_relative_pair_product_with_normal H (univ : Set (ℝ × ℝ))
        ?_ ?_ (b z) hbx
      · intro x hx
        exact ⟨fun _ => mem_univ _, fun _ => interior_subset (hinside hx)⟩
      · intro x hx
        exact (hplane x hx).trans ⟨fun h => ⟨mem_univ _, h⟩, And.right⟩
    · exact exists_relative_pair_product_with_normal H {p : ℝ × ℝ | 0 ≤ p.1}
        hregion hhalfplane (b z) hbx
  let p := b.prodCongr (Homeomorph.refl ℝ)
  let q := p.toOpenPartialHomeomorph.trans q0
  refine ⟨q, ⟨mem_univ _, hzq0⟩, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => hq0H hy.1
  · intro a ha
    change (q0 (b a, (0 : ℝ)) : X) = j a
    rw [hq00 (b a) ha.2]
    exact hb a
  · intro w hw
    exact hq0normal (p w) hw.2
  · intro w hw
    exact hq0pair (p w) hw.2

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.General.NormalSignGerms
section
/-!
# Actual normal-sign germs of pair-chart transitions

A germ records the sign formula on an actual open neighborhood of a
zero-slice point. Its uniqueness, local constancy, and composition
use the supplied maps. See Brown1962, Lemma6, pp338--339 and Brown
derivation011. Existence from a flattening transition is proved in
`NormalTransitionSigns`.
-/

set_option autoImplicit false

open Set Metric SignType

namespace BrownCollar

variable {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R]

/-- The literal sign law on an actual open neighborhood. The
nonzero sign is a member of the existing discrete sign group.
See Brown derivation011, sections2--4. -/
def NormalSignAt (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (p : P) (s : SignType) : Prop :=
  s ≠ 0 ∧ ∃ U : Set (P × ℝ), IsOpen U ∧ (p, (0 : ℝ)) ∈ U ∧
    U ⊆ e.source ∧ ∀ z ∈ U, sign (e z).2 = s * sign z.2

namespace NormalSignAt

variable {e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ)} {p : P} {s : SignType}

theorem mem_source (h : NormalSignAt e p s) : (p, (0 : ℝ)) ∈ e.source := by
  obtain ⟨_, U, _, hp, hU, _⟩ := h
  exact hU hp

theorem base_zero (h : NormalSignAt e p s) : (e (p, (0 : ℝ))).2 = 0 := by
  obtain ⟨_, U, _, hp, _, hsign⟩ := h
  apply sign_eq_zero_iff.mp
  simpa only [sign_zero, mul_zero] using hsign (p, 0) hp

/-- The same actual neighborhood works at every nearby base point.
See Brown derivation011, section3. -/
theorem exists_open (h : NormalSignAt e p s) :
    ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, NormalSignAt e q s := by
  obtain ⟨hs, U, hU, hp, hUs, hsign⟩ := h
  refine ⟨(fun q : P => (q, (0 : ℝ))) ⁻¹' U,
    hU.preimage (continuous_id.prodMk continuous_const), hp, ?_⟩
  intro q hq
  exact ⟨hs, U, hU, hq, hUs, hsign⟩

/-- Literal composition gives multiplication of the two signs.
The composing neighborhood is restricted to the actual overlap.
See Brown derivation011, section4. -/
theorem trans {f : OpenPartialHomeomorph (Q × ℝ) (R × ℝ)} {t : SignType}
    (he : NormalSignAt e p s) (hf : NormalSignAt f (e (p, 0)).1 t) :
    NormalSignAt (e.trans f) p (t * s) := by
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact he.base_zero.symm
  obtain ⟨hs, U, hU, hp, hUs, hsignU⟩ := he
  obtain ⟨ht, V, hV, hq, hVs, hsignV⟩ := hf
  refine ⟨mul_ne_zero ht hs, U ∩ e ⁻¹' V,
    (e.continuousOn.mono hUs).isOpen_inter_preimage hU hV,
    ⟨hp, ?_⟩, ?_, ?_⟩
  · change e (p, 0) ∈ V
    rwa [← hbase]
  · intro z hz
    exact ⟨hUs hz.1, hVs hz.2⟩
  · intro z hz
    change sign (f (e z)).2 = (t * s) * sign z.2
    rw [hsignV (e z) hz.2, hsignU z hz.1, mul_assoc]

/-- Inverting the actual transition keeps its two-valued sign.
See Brown derivation011, section4. -/
theorem symm (h : NormalSignAt e p s) :
    NormalSignAt e.symm (e (p, 0)).1 s := by
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact h.base_zero.symm
  obtain ⟨hs, U, hU, hp, hUs, hsign⟩ := h
  have hsq : s * s = 1 := mul_inv_cancel₀ hs
  refine ⟨hs, e '' U, e.isOpen_image_of_subset_source hU hUs,
    ?_, ?_, ?_⟩
  · rw [hbase]
    exact mem_image_of_mem e hp
  · rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hUs hz)
  · rintro _ ⟨z, hz, rfl⟩
    rw [e.left_inv (hUs hz), hsign z hz, ← mul_assoc, hsq, one_mul]

end NormalSignAt

/-- Identity transitions have the positive sign on their whole source.
See Brown derivation011, section4. -/
theorem normalSignAt_refl (p : P) :
    NormalSignAt (OpenPartialHomeomorph.refl (P × ℝ)) p 1 := by
  refine ⟨one_ne_zero, univ, isOpen_univ, mem_univ _, subset_rfl, ?_⟩
  intro z _
  exact (one_mul (sign z.2)).symm

/-- Two neighborhood sign laws agree by evaluating their common
positive vertical fiber. See Brown derivation011, section3. -/
theorem NormalSignAt.unique {e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ)}
    {p : P} {s t : SignType} (hs : NormalSignAt e p s) (ht : NormalSignAt e p t) :
    s = t := by
  obtain ⟨_, U, hU, hpU, _, hsignU⟩ := hs
  obtain ⟨_, V, hV, hpV, _, hsignV⟩ := ht
  have hopen : IsOpen ((fun a : ℝ => (p, a)) ⁻¹' (U ∩ V)) :=
    (hU.inter hV).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hpU, hpV⟩
  have hr2 : 0 < r / 2 := by positivity
  have hpoint : (p, r / 2) ∈ U ∩ V := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr2]
    linarith
  have hs' := hsignU (p, r / 2) hpoint.1
  have ht' := hsignV (p, r / 2) hpoint.2
  rw [sign_pos hr2, mul_one] at hs' ht'
  exact hs'.symm.trans ht'

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.Coordinates.NormalChartTransitions
section
/-!
# Literal cancellation of normal chart transitions

All cancellation identities retain the actual partial-map source.
See Brown derivation012, section2, supplying the normal-cover
construction in the setting of Brown1962, Lemma6.
-/

set_option autoImplicit false

open Set

namespace BrownCollar

variable {X P Q R : Type*} [TopologicalSpace X] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace R]

/-- A sign law transports through an actual equality of maps on the
whole supplied source. See Brown derivation012, section2. -/
theorem NormalSignAt.of_source_subset
    {e f : OpenPartialHomeomorph (P × ℝ) (Q × ℝ)} {p : P} {s : SignType}
    (h : NormalSignAt e p s) (hsource : e.source ⊆ f.source)
    (heq : EqOn e f e.source) : NormalSignAt f p s := by
  obtain ⟨hs, U, hU, hp, hUs, hsign⟩ := h
  refine ⟨hs, U, hU, hp, hUs.trans hsource, ?_⟩
  intro z hz
  rw [← heq (hUs hz)]
  exact hsign z hz

/-- The actual middle chart cancels on the complete composition
source; its source remains in the direct transition source.
See Brown derivation012, section2. -/
theorem chart_transition_cancellation
    (e : OpenPartialHomeomorph X (P × ℝ))
    (f : OpenPartialHomeomorph X (Q × ℝ))
    (g : OpenPartialHomeomorph X (R × ℝ)) :
    ((e.symm.trans f).trans (f.symm.trans g)).source ⊆ (e.symm.trans g).source ∧
      EqOn ((e.symm.trans f).trans (f.symm.trans g)) (e.symm.trans g)
        ((e.symm.trans f).trans (f.symm.trans g)).source := by
  constructor
  · intro z hz
    refine ⟨hz.1.1, ?_⟩
    have hfs : e.symm z ∈ f.source := hz.1.2
    have hfg := hz.2.2
    change f.symm (f (e.symm z)) ∈ g.source at hfg
    rw [f.left_inv hfs] at hfg
    exact hfg
  · intro z hz
    have hfs : e.symm z ∈ f.source := hz.1.2
    change g (f.symm (f (e.symm z))) = g (e.symm z)
    rw [f.left_inv hfs]

/-- The cocycle identity uses the actual three-chart overlap and
literal middle-chart cancellation. See Brown derivation012, section2. -/
theorem normal_chart_sign_cocycle
    (e : OpenPartialHomeomorph X (P × ℝ))
    (f : OpenPartialHomeomorph X (Q × ℝ))
    (g : OpenPartialHomeomorph X (R × ℝ))
    (x : X) (hx : x ∈ e.source) (he0 : (e x).2 = 0)
    {s t u : SignType}
    (hef : NormalSignAt (e.symm.trans f) (e x).1 s)
    (hfg : NormalSignAt (f.symm.trans g) (f x).1 t)
    (heg : NormalSignAt (e.symm.trans g) (e x).1 u) : t * s = u := by
  have hbase : ((e x).1, (0 : ℝ)) = e x := by
    apply Prod.ext
    · rfl
    · exact he0.symm
  have hfg' : NormalSignAt (f.symm.trans g)
      ((e.symm.trans f) ((e x).1, 0)).1 t := by
    change NormalSignAt (f.symm.trans g) (f (e.symm ((e x).1, 0))).1 t
    rw [hbase, e.left_inv hx]
    exact hfg
  obtain ⟨hsource, heq⟩ := chart_transition_cancellation e f g
  exact ((hef.trans hfg').of_source_subset hsource heq).unique heg

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.Mathlib.NormalProductTransitions
section
/-!
# Literal transitions of normal product charts

The complete zero-slice equations and the same original base map
give actual zero-preserving transitions fixing the original base
point. Their sign germs obey the literal transition cocycle.
See Brown1962 Lemma6, pp.338--339 and rigidity015, sections1--2.
-/

set_option autoImplicit false

open Set

namespace BrownCollar

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The actual product transition preserves the entire zero slice,
using the two complete image equations. See rigidity015, section1. -/
theorem normal_product_transition_pair
    (q r : OpenPartialHomeomorph (P × ℝ) X) (S : Set X)
    (hq : ∀ z ∈ q.source, q z ∈ S ↔ z.2 = 0)
    (hr : ∀ z ∈ r.source, r z ∈ S ↔ z.2 = 0) :
    ∀ z ∈ (q.trans r.symm).source, ((q.trans r.symm) z).2 = 0 ↔ z.2 = 0 := by
  intro z hz
  have hzq : z ∈ q.source := hz.1
  have hzr : q z ∈ r.target := hz.2
  change (r.symm (q z)).2 = 0 ↔ z.2 = 0
  calc
    _ ↔ r (r.symm (q z)) ∈ S := (hr _ (r.map_target hzr)).symm
    _ ↔ q z ∈ S := by rw [r.right_inv hzr]
    _ ↔ z.2 = 0 := hq z hzq

/-- Two product charts with the same literal base value have the
original base point in their transition source and fix it exactly.
See rigidity015, section1. -/
theorem normal_product_transition_base
    (q r : OpenPartialHomeomorph (P × ℝ) X) (x : P)
    (hqx : (x, (0 : ℝ)) ∈ q.source) (hrx : (x, (0 : ℝ)) ∈ r.source)
    (hzero : q (x, 0) = r (x, 0)) :
    (x, (0 : ℝ)) ∈ (q.trans r.symm).source ∧
      (q.trans r.symm) (x, 0) = (x, 0) := by
  constructor
  · refine ⟨hqx, ?_⟩
    change q (x, 0) ∈ r.target
    rw [hzero]
    exact r.map_source hrx
  · change r.symm (q (x, 0)) = (x, 0)
    rw [hzero, r.left_inv hrx]

/-- Literal middle-chart cancellation gives the normal sign cocycle
at the same original base point. See rigidity015, section2. -/
theorem normal_product_sign_cocycle
    (q r t : OpenPartialHomeomorph (P × ℝ) X) (x : P)
    (hbase : (q.trans r.symm) (x, 0) = (x, 0))
    {s₁ s₂ s₃ : SignType}
    (hqr : NormalSignAt (q.trans r.symm) x s₁)
    (hrt : NormalSignAt (r.trans t.symm) x s₂)
    (hqt : NormalSignAt (q.trans t.symm) x s₃) : s₂ * s₁ = s₃ := by
  have hrt' : NormalSignAt (r.trans t.symm) ((q.trans r.symm) (x, 0)).1 s₂ := by
    rw [hbase]
    exact hrt
  obtain ⟨hsource, heq⟩ := chart_transition_cancellation q.symm r.symm t.symm
  exact ((hqr.trans hrt').of_source_subset hsource heq).unique hqt

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Topology.Mathlib.LocallyConnectedNormalSigns
section
/-!
# Actual normal signs for relative tangential charts

Connected open tangential neighborhoods suffice for the two normal
half-products. This includes the original disk boundary. See Brown1962
Lemma6, pp.338--339 and rigidity derivation013, section1.
-/

set_option autoImplicit false

open Set Metric SignType

namespace BrownCollar

private theorem normal_sign_eq_of_preconnected {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsPreconnected T) (g : X → ℝ)
    (hg : ContinuousOn g T) (hne : ∀ z ∈ T, g z ≠ 0)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) : sign (g x) = sign (g y) := by
  have hc : ContinuousOn (fun z => sign (g z)) T := fun z hz =>
    (continuousAt_sign_of_ne_zero (hne z hz)).comp_continuousWithinAt (hg z hz)
  exact (hT.image _ hc).subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

variable {P Q : Type*} [TopologicalSpace P] [LocallyConnectedSpace P]
  [TopologicalSpace Q]

/-- The actual transition has a unique nonzero normal sign on a
complete open neighborhood, including when the tangential base is
an original relative half-plane. See rigidity013, section1. -/
theorem exists_normalSignAt_of_locallyConnected
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : P) (hp : (p, (0 : ℝ)) ∈ e.source) :
    ∃ s : SignType, NormalSignAt e p s := by
  obtain ⟨O, V, hO, hpO, hV, h0V, hOV⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hp)
  obtain ⟨W, hWO, hW, hpW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace P) p O (hO.mem_nhds hpO)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let U := W ×ˢ Ioo (-r) r
  let Up := W ×ˢ Ioo (0 : ℝ) r
  let Um := W ×ˢ Ioo (-r) (0 : ℝ)
  have hU : IsOpen U := hW.prod isOpen_Ioo
  have hpU : (p, (0 : ℝ)) ∈ U := ⟨hpW, neg_lt_zero.mpr hr, hr⟩
  have hUs : U ⊆ e.source := by
    intro z hz
    apply hOV
    refine ⟨hWO hz.1, hball ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hz.2
  have hUp : Up ⊆ U := fun z hz =>
    ⟨hz.1, lt_trans (neg_lt_zero.mpr hr) hz.2.1, hz.2.2⟩
  have hUm : Um ⊆ U := fun z hz => ⟨hz.1, hz.2.1, lt_trans hz.2.2 hr⟩
  have hUpc : IsPreconnected Up :=
    hWc.isPreconnected.prod (convex_Ioo (0 : ℝ) r).isPreconnected
  have hUmc : IsPreconnected Um :=
    hWc.isPreconnected.prod (convex_Ioo (-r) (0 : ℝ)).isPreconnected
  have hUpne : ∀ z ∈ Up, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_gt hz.2.1) ((hpair z (hUs (hUp hz))).mp he)
  have hUmne : ∀ z ∈ Um, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_lt hz.2.2) ((hpair z (hUs (hUm hz))).mp he)
  have hr2 : 0 < r / 2 := by positivity
  have hpr : (p, r / 2) ∈ Up := ⟨hpW, hr2, by linarith⟩
  have hmr : (p, -(r / 2)) ∈ Um := ⟨hpW, by linarith, neg_lt_zero.mpr hr2⟩
  let sp := sign (e (p, r / 2)).2
  let sm := sign (e (p, -(r / 2))).2
  have hsp : sp ≠ 0 := sign_ne_zero.mpr (hUpne _ hpr)
  have hplus : ∀ z ∈ Up, sign (e z).2 = sp := by
    intro z hz
    exact normal_sign_eq_of_preconnected hUpc (fun z => (e z).2)
      (e.continuousOn.mono (hUp.trans hUs)).snd hUpne hz hpr
  have hminus : ∀ z ∈ Um, sign (e z).2 = sm := by
    intro z hz
    exact normal_sign_eq_of_preconnected hUmc (fun z => (e z).2)
      (e.continuousOn.mono (hUm.trans hUs)).snd hUmne hz hmr
  have hcases : ∀ z ∈ U,
      sign (e z).2 = 0 ∨ sign (e z).2 = sp ∨ sign (e z).2 = sm := by
    intro z hz
    rcases lt_trichotomy z.2 0 with hn | he | hpz
    · exact Or.inr (Or.inr (hminus z ⟨hz.1, hz.2.1, hn⟩))
    · exact Or.inl (sign_eq_zero_iff.mpr ((hpair z (hUs hz)).mpr he))
    · exact Or.inr (Or.inl (hplus z ⟨hz.1, hpz, hz.2.2⟩))
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact ((hpair (p, 0) hp).mpr rfl).symm
  have hvertical : IsOpen
      ((fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U)) :=
    (e.isOpen_image_of_subset_source hU hUs).preimage
      (continuous_const.prodMk continuous_id)
  have hzero : (0 : ℝ) ∈ (fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U) := by
    change ((e (p, 0)).1, (0 : ℝ)) ∈ e '' U
    rw [hbase]
    exact mem_image_of_mem e hpU
  obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.mp hvertical 0 hzero
  have hd2 : 0 < d / 2 := by positivity
  have himage (a : ℝ) (ha : |a| < d) : ((e (p, 0)).1, a) ∈ e '' U := by
    apply hdball
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ha
  have hpos : (1 : SignType) = 0 ∨ 1 = sp ∨ 1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (d / 2) (by rw [abs_of_pos hd2]; linarith)
    have h := hcases z hz
    rw [he, sign_pos hd2] at h
    exact h
  have hneg : (-1 : SignType) = 0 ∨ -1 = sp ∨ -1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (-(d / 2)) (by
      rw [abs_neg, abs_of_pos hd2]
      linarith)
    have h := hcases z hz
    rw [he, sign_neg (neg_lt_zero.mpr hd2)] at h
    exact h
  have hflip : sm = -sp := by
    have halgebra : ∀ a b : SignType,
        ((1 : SignType) = 0 ∨ 1 = a ∨ 1 = b) →
        ((-1 : SignType) = 0 ∨ -1 = a ∨ -1 = b) → b = -a := by decide
    exact halgebra sp sm hpos hneg
  refine ⟨sp, hsp, U, hU, hpU, hUs, ?_⟩
  intro z hz
  rcases lt_trichotomy z.2 0 with hn | he | hpz
  · rw [hminus z ⟨hz.1, hz.2.1, hn⟩, hflip, sign_neg hn, mul_neg, mul_one]
  · rw [(hpair z (hUs hz)).mpr he, sign_zero, he, sign_zero, mul_zero]
  · rw [hplus z ⟨hz.1, hpz, hz.2.2⟩, sign_pos hpz, mul_one]

/-- The uniquely specified actual sign on the complete zero-slice
transition domain, with a locally connected base. See rigidity013. -/
noncomputable def locallyConnectedNormalTransitionSign
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) : SignType :=
  (exists_normalSignAt_of_locallyConnected e hpair p.val p.property).choose

theorem locallyConnectedNormalTransitionSign_spec
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) :
    NormalSignAt e p.val (locallyConnectedNormalTransitionSign e hpair p) :=
  (exists_normalSignAt_of_locallyConnected e hpair p.val p.property).choose_spec

/-- The sign of the actual relative transition is locally constant
on its complete zero-slice domain. See rigidity013, section1. -/
theorem locallyConnectedNormalTransitionSign_isLocallyConstant
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0) :
    IsLocallyConstant (locallyConnectedNormalTransitionSign e hpair) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨W, hW, hp, hsign⟩ :=
    (locallyConnectedNormalTransitionSign_spec e hpair p).exists_open
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hp, ?_⟩
  intro q hq
  exact (locallyConnectedNormalTransitionSign_spec e hpair q).unique (hsign q.val hq)

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.Mathlib.NormalProductUnits
section
/-!
# Coherent units from the actual normal product covering

Construct the normal cocycle from the given product transitions,
then its actual FiberBundleCore and a section obtained by lifting
the identity. No signs or section are supplied as hypotheses.
See Brown1962 Lemma6, pp.338--339 and rigidity015, section2.
-/

set_option autoImplicit false

open Set Bundle

namespace BrownCollar

/-- Actual product charts over a simply connected, locally connected
base construct coherent local normal units. The sign law is on the
literal chart overlap, including relative boundary points of the
base. See rigidity015, sections1--2. -/
theorem exists_coherent_normal_product_units
    {P X ι : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [LocallyConnectedSpace P] [SimplyConnectedSpace P]
    [LocallyPathConnectedSpace P] [Nonempty P]
    (q : ι → OpenPartialHomeomorph (P × ℝ) X) (b : P → X) (S : Set X)
    (hzero : ∀ i x, (x, (0 : ℝ)) ∈ (q i).source → q i (x, 0) = b x)
    (hpair : ∀ i z, z ∈ (q i).source → (q i z ∈ S ↔ z.2 = 0))
    (hcover : ∀ x : P, ∃ i, (x, (0 : ℝ)) ∈ (q i).source) :
    ∃ a : ι → P → SignTypeˣ,
      (∀ i, ContinuousOn (a i) {x | (x, (0 : ℝ)) ∈ (q i).source}) ∧
      ∀ i j x, (x, (0 : ℝ)) ∈ (q i).source → (x, (0 : ℝ)) ∈ (q j).source →
        NormalSignAt ((q i).trans (q j).symm) x
          ((a j x : SignType) * (a i x : SignType)) := by
  classical
  let B (i : ι) : Set P := {x | (x, (0 : ℝ)) ∈ (q i).source}
  have hB (i : ι) : IsOpen (B i) :=
    (q i).open_source.preimage (continuous_id.prodMk continuous_const)
  let t (i j : ι) := (q i).trans (q j).symm
  have ht (i j : ι) : ∀ z ∈ (t i j).source, (t i j z).2 = 0 ↔ z.2 = 0 :=
    normal_product_transition_pair (q i) (q j) S (hpair i) (hpair j)
  have hbase (i j : ι) (x : P) (hx : x ∈ B i ∩ B j) :
      (x, (0 : ℝ)) ∈ (t i j).source ∧ t i j (x, 0) = (x, 0) :=
    normal_product_transition_base (q i) (q j) x hx.1 hx.2
      ((hzero i x hx.1).trans (hzero j x hx.2).symm)
  let c (i j : ι) (x : P) : SignType :=
    if hx : x ∈ B i ∩ B j then
      locallyConnectedNormalTransitionSign (t i j) (ht i j) ⟨x, (hbase i j x hx).1⟩
    else 1
  have hcspec (i j : ι) (x : P) (hx : x ∈ B i ∩ B j) :
      NormalSignAt (t i j) x (c i j x) := by
    dsimp only [c]
    rw [dif_pos hx]
    exact locallyConnectedNormalTransitionSign_spec _ _ _
  have hcne (i j : ι) (x : P) : c i j x ≠ 0 := by
    by_cases hx : x ∈ B i ∩ B j
    · exact (hcspec i j x hx).1
    · dsimp only [c]
      rw [dif_neg hx]
      exact one_ne_zero
  have hcself (i : ι) (x : P) (hx : x ∈ B i) : c i i x = 1 := by
    apply (hcspec i i x ⟨hx, hx⟩).unique
    refine ⟨one_ne_zero, (t i i).source, (t i i).open_source,
      (hbase i i x ⟨hx, hx⟩).1, subset_rfl, ?_⟩
    intro z hz
    change SignType.sign ((q i).symm (q i z)).2 = 1 * SignType.sign z.2
    rw [(q i).left_inv hz.1, one_mul]
  have hccocycle (i j k : ι) (x : P) (hx : x ∈ B i ∩ B j ∩ B k) :
      c j k x * c i j x = c i k x :=
    normal_product_sign_cocycle (q i) (q j) (q k) x (hbase i j x hx.1).2
      (hcspec i j x hx.1) (hcspec j k x ⟨hx.1.2, hx.2⟩)
      (hcspec i k x ⟨hx.1.1, hx.2⟩)
  have hcc (i j : ι) : ContinuousOn (c i j) (B i ∩ B j) := by
    let f : ↥(B i ∩ B j) → {x : P // (x, (0 : ℝ)) ∈ (t i j).source} :=
      fun x => ⟨x, (hbase i j x x.property).1⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have h := (locallyConnectedNormalTransitionSign_isLocallyConstant
      (t i j) (ht i j)).continuous.comp hf
    rw [continuousOn_iff_continuous_domRestrict]
    convert h using 1
    funext x
    exact dif_pos x.property
  let d (i j : ι) (x : P) : SignTypeˣ := Units.mk0 (c i j x) (hcne i j x)
  have hdself (i : ι) (x : P) (hx : x ∈ B i) : d i i x = 1 := by
    apply Units.ext
    exact hcself i x hx
  have hdcocycle (i j k : ι) (x : P) (hx : x ∈ B i ∩ B j ∩ B k) :
      d j k x * d i j x = d i k x := by
    apply Units.ext
    exact hccocycle i j k x hx
  have hdc (i j : ι) : ContinuousOn (d i j) (B i ∩ B j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Units.continuous_iff.mpr
    exact ⟨(hcc i j).domRestrict, (hcc i j).domRestrict⟩
  choose indexAt hindex using hcover
  let Z : FiberBundleCore ι P SignTypeˣ := {
    baseSet := B
    isOpen_baseSet := hB
    indexAt := indexAt
    mem_baseSet_at := hindex
    coordChange := fun i j x v => d i j x * v
    coordChange_self := fun i x hx v => by rw [hdself i x hx, one_mul]
    continuousOn_coordChange := fun i j =>
      ((hdc i j).comp continuous_fst.continuousOn (fun _ h => h.1)).mul
        continuous_snd.continuousOn
    coordChange_comp := fun i j k x hx v => by
      rw [← mul_assoc, hdcocycle i j k x hx] }
  have hZ : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  let x0 : P := Classical.choice inferInstance
  let z0 : Z.TotalSpace := ⟨x0, (1 : SignTypeˣ)⟩
  obtain ⟨sigma, ⟨_, hsigma⟩, _⟩ :=
    hZ.existsUnique_continuousMap_lifts (ContinuousMap.id P) x0 z0 rfl
  have hs (x : P) : Z.proj (sigma x) = x := congrFun hsigma x
  let a (i : ι) (x : P) : SignTypeˣ := (Z.localTriv i (sigma x)).2
  have hac (i : ι) : ContinuousOn (a i) (B i) := by
    have hsource : ∀ x ∈ B i, sigma x ∈ (Z.localTriv i).source := by
      intro x hx
      change (sigma x).proj ∈ B i
      have hp : (sigma x).proj = x := hs x
      rwa [hp]
    exact ((Z.localTriv i).continuousOn.comp sigma.continuous.continuousOn hsource).snd
  have ha (i j : ι) (x : P) (hx : x ∈ B i ∩ B j) :
      a j x = d i j x * a i x := by
    have hp : (sigma x).proj = x := hs x
    change Z.coordChange (Z.indexAt (sigma x).proj) j (sigma x).proj (sigma x).snd =
      d i j x * Z.coordChange (Z.indexAt (sigma x).proj) i (sigma x).proj (sigma x).snd
    rw [hp]
    exact (Z.coordChange_comp (Z.indexAt x) i j x
      ⟨⟨Z.mem_baseSet_at x, hx.1⟩, hx.2⟩ (sigma x).snd).symm
  refine ⟨a, hac, ?_⟩
  intro i j x hxi hxj
  have haval : (a j x : SignType) = c i j x * (a i x : SignType) :=
    congrArg (fun v : SignTypeˣ => (v : SignType)) (ha i j x ⟨hxi, hxj⟩)
  have hsq : (a i x : SignType) * (a i x : SignType) = 1 :=
    mul_inv_cancel₀ (Units.ne_zero (a i x))
  rw [haval, mul_assoc, hsq, mul_one]
  exact hcspec i j x ⟨hxi, hxj⟩

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.SourceDiskNormalUnits
section
/-!
# Coherent normal units for the original proper disk

Select the actual original PL pair charts once, construct their
relative products and normal covering, and retain those identical
charts with their coherent units. The full region/disk equations
remain available for the finite star construction. See Brown1962
Lemma6, pp.338--339 and rigidity015, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- The actual original-atlas proper disk constructs one fixed
family of PL pair charts, relative products and coherent normal
units. Its whole original boundary is retained. See rigidity015. -/
theorem exists_original_proper_disk_normal_units
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    ∃ (H : D → OpenPartialHomeomorph X C3)
      (q : D → OpenPartialHomeomorph (D × ℝ) R) (a : D → D → SignTypeˣ),
      (∀ z,
        j z ∈ (H z).source ∧ (H z).target = interior (CoordinateHalfBoxes.box 1) ∧
        H z (j z) = 0 ∧
        (∀ i,
          LocallyPiecewiseAffineOn ((e i).symm.trans (H z)) ((e i).symm.trans (H z)).source ∧
          LocallyPiecewiseAffineOn ((H z).symm.trans (e i)) ((H z).symm.trans (e i)).source) ∧
        (((H z).source ⊆ interior R ∧
          ∀ x ∈ (H z).source, x ∈ j '' D ↔ (H z x).2 = 0) ∨
         ((∀ x ∈ (H z).source, x ∈ R ↔ 0 ≤ (H z x).1.1) ∧
          ∀ x ∈ (H z).source, x ∈ j '' D ↔ 0 ≤ (H z x).1.1 ∧ (H z x).2 = 0)) ∧
        (z, (0 : ℝ)) ∈ (q z).source ∧
        (q z).target ⊆ (Subtype.val : R → X) ⁻¹' (H z).source ∧
        (∀ s, (s, (0 : ℝ)) ∈ (q z).source → (q z (s, 0) : X) = j s) ∧
        (∀ w ∈ (q z).source, (H z (q z w : X)).2 = w.2) ∧
        ∀ w ∈ (q z).source, (q z w : X) ∈ j '' D ↔ w.2 = 0) ∧
      (∀ z, ContinuousOn (a z) {s | (s, (0 : ℝ)) ∈ (q z).source}) ∧
      ∀ i k z, (z, (0 : ℝ)) ∈ (q i).source → (z, (0 : ℝ)) ∈ (q k).source →
        BrownCollar.NormalSignAt ((q i).trans (q k).symm) z
          ((a k z : SignType) * (a i z : SignType)) := by
  choose H hHpoint hHtarget hHz hHcompat hHmodel using
    fun z : D => exists_original_proper_disk_pair_chart he hj hemb hDR hproper z
  choose q hqpoint hqH hqzero hqnormal hqpair using fun z : D =>
    exists_disk_parameter_product_of_pair_chart hemb hDR (H z) (hHmodel z) z (hHpoint z)
  let : Nonempty D := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : V2) 1).locallyPathConnectedSpace
  let : ContractibleSpace D := (convex_closedBall (0 : V2) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  let b : D → R := fun z => ⟨j z, hDR z.property⟩
  let S : Set R := (Subtype.val : R → X) ⁻¹' (j '' D)
  have hzero (i z : D) (hz : (z, (0 : ℝ)) ∈ (q i).source) : q i (z, 0) = b z :=
    Subtype.ext (hqzero i z hz)
  obtain ⟨a, hac, ha⟩ := BrownCollar.exists_coherent_normal_product_units
    q b S hzero hqpair (fun z => ⟨z, hqpoint z⟩)
  refine ⟨H, q, a, ?_, hac, ha⟩
  intro z
  exact ⟨hHpoint z, hHtarget z, hHz z, hHcompat z, hHmodel z,
    hqpoint z, hqH z, hqzero z, hqnormal z, hqpair z⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Topology.Mathlib.EmbeddedConstantNeighborhood
section
/-!
# Ambient neighborhoods with a constant discrete label

Transport the actual relatively open constant-label set through an
embedding and retain a prescribed ambient open neighborhood.
See rigidity016, section1, implementing Brown1962 Lemma6, pp.338--339.
-/

set_option autoImplicit false

open Set

namespace Topology.IsEmbedding

variable {P X S : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace S] [DiscreteTopology S]

/-- A discrete label continuous on an open part of an embedded space
is constant on the entire embedded preimage of a smaller ambient open
neighborhood. See rigidity016, section1. -/
theorem exists_open_constant_neighborhood {b : P → X} (hb : IsEmbedding b)
    {a : P → S} {B : Set P} (hB : IsOpen B) (ha : ContinuousOn a B)
    {x : P} (hx : x ∈ B) {O : Set X} (hO : IsOpen O) (hxO : b x ∈ O) :
    ∃ U : Set X, IsOpen U ∧ b x ∈ U ∧ U ⊆ O ∧
      ∀ y, b y ∈ U → y ∈ B ∧ a y = a x := by
  let V := B ∩ a ⁻¹' {a x}
  have hV : IsOpen V := ha.isOpen_inter_preimage hB (isOpen_discrete _)
  obtain ⟨W, hW, hWV⟩ := hb.isInducing.isOpen_iff.mp hV
  have hxW : b x ∈ W := by
    change x ∈ b ⁻¹' W
    rw [hWV]
    exact ⟨hx, rfl⟩
  refine ⟨W ∩ O, hW.inter hO, ⟨hxW, hxO⟩, inter_subset_right, ?_⟩
  intro y hy
  have hyV : y ∈ V := by
    rw [← hWV]
    exact hy.1
  exact hyV

end Topology.IsEmbedding
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.General.NormalTransitionSigns
section
/-!
# Produce normal signs from the actual pair-chart transition

Connected positive and negative half-boxes have constant signs.
Openness of their full image forces those signs to be opposite.
See Brown1962, Lemma6, pp338--339 and Brown derivation011.
-/

set_option autoImplicit false

open Set Metric SignType

namespace BrownCollar

private theorem sign_eq_of_preconnected {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsPreconnected T) (g : X → ℝ)
    (hg : ContinuousOn g T) (hne : ∀ z ∈ T, g z ≠ 0)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) : sign (g x) = sign (g y) := by
  have hc : ContinuousOn (fun z => sign (g z)) T := fun z hz =>
    (continuousAt_sign_of_ne_zero (hne z hz)).comp_continuousWithinAt (hg z hz)
  exact (hT.image _ hc).subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Q]

/-- A zero-slice-preserving transition produces its actual normal-sign
germ. Product neighborhoods and both half-box signs are constructed
inside the given source. See Brown derivation011, sections1--2. -/
theorem exists_normalSignAt (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : P) (hp : (p, (0 : ℝ)) ∈ e.source) :
    ∃ s : SignType, NormalSignAt e p s := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_source (p, 0) hp
  let U := ball p r ×ˢ Ioo (-r) r
  let Up := ball p r ×ˢ Ioo (0 : ℝ) r
  let Um := ball p r ×ˢ Ioo (-r) (0 : ℝ)
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hpU : (p, (0 : ℝ)) ∈ U :=
    ⟨mem_ball_self hr, neg_lt_zero.mpr hr, hr⟩
  have hUs : U ⊆ e.source := by
    intro z hz
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact hz
  have hUp : Up ⊆ U := by
    intro z hz
    exact ⟨hz.1, lt_trans (neg_lt_zero.mpr hr) hz.2.1, hz.2.2⟩
  have hUm : Um ⊆ U := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hr⟩
  have hUpc : IsPreconnected Up :=
    (convex_ball p r).isPreconnected.prod (convex_Ioo (0 : ℝ) r).isPreconnected
  have hUmc : IsPreconnected Um :=
    (convex_ball p r).isPreconnected.prod (convex_Ioo (-r) (0 : ℝ)).isPreconnected
  have hUpne : ∀ z ∈ Up, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_gt hz.2.1) ((hpair z (hUs (hUp hz))).mp he)
  have hUmne : ∀ z ∈ Um, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_lt hz.2.2) ((hpair z (hUs (hUm hz))).mp he)
  have hr2 : 0 < r / 2 := by positivity
  have hpr : (p, r / 2) ∈ Up := by
    exact ⟨mem_ball_self hr, hr2, by linarith⟩
  have hmr : (p, -(r / 2)) ∈ Um := by
    exact ⟨mem_ball_self hr, by linarith, neg_lt_zero.mpr hr2⟩
  let sp := sign (e (p, r / 2)).2
  let sm := sign (e (p, -(r / 2))).2
  have hsp : sp ≠ 0 := sign_ne_zero.mpr (hUpne _ hpr)
  have hplus : ∀ z ∈ Up, sign (e z).2 = sp := by
    intro z hz
    exact sign_eq_of_preconnected hUpc (fun z => (e z).2)
      (e.continuousOn.mono (hUp.trans hUs)).snd hUpne hz hpr
  have hminus : ∀ z ∈ Um, sign (e z).2 = sm := by
    intro z hz
    exact sign_eq_of_preconnected hUmc (fun z => (e z).2)
      (e.continuousOn.mono (hUm.trans hUs)).snd hUmne hz hmr
  have hcases : ∀ z ∈ U,
      sign (e z).2 = 0 ∨ sign (e z).2 = sp ∨ sign (e z).2 = sm := by
    intro z hz
    rcases lt_trichotomy z.2 0 with hn | he | hpz
    · exact Or.inr (Or.inr (hminus z ⟨hz.1, hz.2.1, hn⟩))
    · exact Or.inl (sign_eq_zero_iff.mpr ((hpair z (hUs hz)).mpr he))
    · exact Or.inr (Or.inl (hplus z ⟨hz.1, hpz, hz.2.2⟩))
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact ((hpair (p, 0) hp).mpr rfl).symm
  have hvertical : IsOpen
      ((fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U)) :=
    (e.isOpen_image_of_subset_source hU hUs).preimage
      (continuous_const.prodMk continuous_id)
  have hzero : (0 : ℝ) ∈ (fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U) := by
    change ((e (p, 0)).1, (0 : ℝ)) ∈ e '' U
    rw [hbase]
    exact mem_image_of_mem e hpU
  obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.mp hvertical 0 hzero
  have hd2 : 0 < d / 2 := by positivity
  have himage (a : ℝ) (ha : |a| < d) : ((e (p, 0)).1, a) ∈ e '' U := by
    apply hdball
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ha
  have hpos : (1 : SignType) = 0 ∨ 1 = sp ∨ 1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (d / 2) (by rw [abs_of_pos hd2]; linarith)
    have h := hcases z hz
    rw [he, sign_pos hd2] at h
    exact h
  have hneg : (-1 : SignType) = 0 ∨ -1 = sp ∨ -1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (-(d / 2)) (by
      rw [abs_neg, abs_of_pos hd2]
      linarith)
    have h := hcases z hz
    rw [he, sign_neg (neg_lt_zero.mpr hd2)] at h
    exact h
  have hflip : sm = -sp := by
    have halgebra : ∀ a b : SignType,
        ((1 : SignType) = 0 ∨ 1 = a ∨ 1 = b) →
        ((-1 : SignType) = 0 ∨ -1 = a ∨ -1 = b) → b = -a := by
      decide
    exact halgebra sp sm hpos hneg
  refine ⟨sp, hsp, U, hU, hpU, hUs, ?_⟩
  intro z hz
  rcases lt_trichotomy z.2 0 with hn | he | hpz
  · rw [hminus z ⟨hz.1, hz.2.1, hn⟩, hflip, sign_neg hn, mul_neg, mul_one]
  · rw [(hpair z (hUs hz)).mpr he, sign_zero, he, sign_zero, mul_zero]
  · rw [hplus z ⟨hz.1, hpz, hz.2.2⟩, sign_pos hpz, mul_one]

/-- The uniquely determined actual transition sign on its zero-slice
source. See Brown derivation011, section3. -/
noncomputable def normalTransitionSign
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) : SignType :=
  (exists_normalSignAt e hpair p.val p.property).choose

theorem normalTransitionSign_spec
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) :
    NormalSignAt e p.val (normalTransitionSign e hpair p) :=
  (exists_normalSignAt e hpair p.val p.property).choose_spec

/-- The transition sign is locally constant on its literal base
domain, hence continuous into the discrete sign group.
See Brown derivation011, section3. -/
theorem normalTransitionSign_isLocallyConstant
    (e : OpenPartialHomeomorph (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0) :
    IsLocallyConstant (normalTransitionSign e hpair) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨W, hW, hp, hsign⟩ := (normalTransitionSign_spec e hpair p).exists_open
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hp, ?_⟩
  intro q hq
  exact (normalTransitionSign_spec e hpair q).unique (hsign q.val hq)

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.Coordinates.NormalPairAtlas
section
/-!
# The actual flattening atlas and its normal cocycle

The atlas contains only the original local pair charts. Normal signs
are produced by their actual transitions. See Brown derivation012,
sections1--2, and Brown1962, Lemma6, pp338--339.
-/

set_option autoImplicit false

open Set SignType

namespace BrownCollar

variable {X : Type*} [TopologicalSpace X]

/-- Literal pair charts with a choice covering each base point.
These are supplied directly by the frozen pointwise flattening data.
See Brown derivation012, section1. -/
structure FlatteningAtlas (P : Type*) [TopologicalSpace P] (S : Set X) (ι : Type*) where
  chart : ι → OpenPartialHomeomorph X (P × ℝ)
  pair : ∀ i y, y ∈ (chart i).source → (y ∈ S ↔ (chart i y).2 = 0)
  indexAt : S → ι
  mem_source_at : ∀ x : S, (x : X) ∈ (chart (indexAt x)).source

namespace FlatteningAtlas

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set X}
  (A : FlatteningAtlas P S ι)

def baseSet (i : ι) : Set S := (Subtype.val : S → X) ⁻¹' (A.chart i).source

omit [NormedSpace ℝ P] in
theorem isOpen_baseSet (i : ι) : IsOpen (A.baseSet i) :=
  (A.chart i).open_source.preimage continuous_subtype_val

def coordinate (i : ι) (x : S) : P := (A.chart i (x : X)).1

omit [NormedSpace ℝ P] in
theorem base_coordinate (i : ι) (x : S) (hx : x ∈ A.baseSet i) :
    (A.coordinate i x, (0 : ℝ)) = A.chart i (x : X) := by
  apply Prod.ext
  · rfl
  · exact ((A.pair i x hx).mp x.property).symm

def transition (i j : ι) : OpenPartialHomeomorph (P × ℝ) (P × ℝ) :=
  (A.chart i).symm.trans (A.chart j)

omit [NormedSpace ℝ P] in
theorem transition_pair (i j : ι) :
    ∀ z ∈ (A.transition i j).source, (A.transition i j z).2 = 0 ↔ z.2 = 0 := by
  intro z hz
  change (A.chart j ((A.chart i).symm z)).2 = 0 ↔ z.2 = 0
  calc
    _ ↔ (A.chart i).symm z ∈ S := (A.pair j _ hz.2).symm
    _ ↔ (A.chart i ((A.chart i).symm z)).2 = 0 :=
      A.pair i _ ((A.chart i).map_target hz.1)
    _ ↔ z.2 = 0 := by rw [(A.chart i).right_inv hz.1]

omit [NormedSpace ℝ P] in
theorem transition_mem_source (i j : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    (A.coordinate i x, (0 : ℝ)) ∈ (A.transition i j).source := by
  refine ⟨?_, ?_⟩
  · change (A.coordinate i x, (0 : ℝ)) ∈ (A.chart i).target
    rw [A.base_coordinate i x hx.1]
    exact (A.chart i).map_source hx.1
  · change (A.chart i).symm (A.coordinate i x, 0) ∈ (A.chart j).source
    rw [A.base_coordinate i x hx.1, (A.chart i).left_inv hx.1]
    exact hx.2

omit [NormedSpace ℝ P] in
theorem transition_base (i j : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    A.transition i j (A.coordinate i x, 0) = (A.coordinate j x, 0) := by
  change A.chart j ((A.chart i).symm (A.coordinate i x, 0)) = (A.coordinate j x, 0)
  rw [A.base_coordinate i x hx.1, (A.chart i).left_inv hx.1]
  exact (A.base_coordinate j x hx.2).symm

/-- The sign is selected only on an actual overlap; its value outside
the overlap is irrelevant to the bundle core. See derivation012. -/
noncomputable def transitionSign (i j : ι) (x : S) : SignType := by
  classical
  exact if h : x ∈ A.baseSet i ∩ A.baseSet j then
    normalTransitionSign (A.transition i j) (A.transition_pair i j)
      ⟨A.coordinate i x, A.transition_mem_source i j x h⟩
  else 1

theorem transitionSign_spec (i j : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    NormalSignAt (A.transition i j) (A.coordinate i x) (A.transitionSign i j x) := by
  rw [transitionSign, dif_pos hx]
  exact normalTransitionSign_spec _ _ _

theorem transitionSign_ne_zero (i j : ι) (x : S) : A.transitionSign i j x ≠ 0 := by
  classical
  by_cases hx : x ∈ A.baseSet i ∩ A.baseSet j
  · exact (A.transitionSign_spec i j x hx).1
  · rw [transitionSign, dif_neg hx]
    exact one_ne_zero

theorem transitionSign_self (i : ι) (x : S) (hx : x ∈ A.baseSet i) :
    A.transitionSign i i x = 1 := by
  apply (A.transitionSign_spec i i x ⟨hx, hx⟩).unique
  refine ⟨one_ne_zero, (A.transition i i).source, (A.transition i i).open_source,
    A.transition_mem_source i i x ⟨hx, hx⟩, subset_rfl, ?_⟩
  intro z hz
  change sign (A.chart i ((A.chart i).symm z)).2 = 1 * sign z.2
  rw [(A.chart i).right_inv hz.1, one_mul]

theorem transitionSign_cocycle (i j k : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j ∩ A.baseSet k) :
    A.transitionSign j k x * A.transitionSign i j x = A.transitionSign i k x := by
  exact normal_chart_sign_cocycle (A.chart i) (A.chart j) (A.chart k) x hx.1.1
    ((A.pair i x hx.1.1).mp x.property)
    (A.transitionSign_spec i j x hx.1)
    (A.transitionSign_spec j k x ⟨hx.1.2, hx.2⟩)
    (A.transitionSign_spec i k x ⟨hx.1.1, hx.2⟩)

/-- The literal cocycle is continuous on its complete overlap.
No continuity is claimed for its arbitrary extension off that set.
See Brown derivation012, section2. -/
theorem continuousOn_transitionSign (i j : ι) :
    ContinuousOn (A.transitionSign i j) (A.baseSet i ∩ A.baseSet j) := by
  let f : ↥(A.baseSet i ∩ A.baseSet j) →
      {p : P // (p, (0 : ℝ)) ∈ (A.transition i j).source} :=
    fun x => ⟨A.coordinate i x.val, A.transition_mem_source i j x.val x.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact ((A.chart i).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property.1)).fst
  have hc := (normalTransitionSign_isLocallyConstant
    (A.transition i j) (A.transition_pair i j)).continuous.comp hf
  rw [continuousOn_iff_continuous_domRestrict]
  convert hc using 1
  funext x
  exact dif_pos x.property

end FlatteningAtlas

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.General.NormalBundleCore
section
/-!
# The actual two-sheeted normal bundle core

The total-space topology is the one constructed by FiberBundleCore
from the literal transition signs. See Brown derivation012, section3.
-/

set_option autoImplicit false

open Set Bundle

namespace BrownCollar.FlatteningAtlas

variable {X P ι : Type*} [TopologicalSpace X] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {S : Set X} (A : FlatteningAtlas P S ι)

/-- The actual nonzero transition sign, regarded as a unit.
See Brown derivation012, section2. -/
noncomputable def transitionUnit (i j : ι) (x : S) : SignTypeˣ :=
  Units.mk0 (A.transitionSign i j x) (A.transitionSign_ne_zero i j x)

theorem transitionUnit_self (i : ι) (x : S) (hx : x ∈ A.baseSet i) :
    A.transitionUnit i i x = 1 := by
  apply Units.ext
  exact A.transitionSign_self i x hx

theorem transitionUnit_cocycle (i j k : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j ∩ A.baseSet k) :
    A.transitionUnit j k x * A.transitionUnit i j x = A.transitionUnit i k x := by
  apply Units.ext
  exact A.transitionSign_cocycle i j k x hx

theorem continuousOn_transitionUnit (i j : ι) :
    ContinuousOn (A.transitionUnit i j) (A.baseSet i ∩ A.baseSet j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Units.continuous_iff.mpr
  constructor
  · exact (A.continuousOn_transitionSign i j).domRestrict
  · exact (A.continuousOn_transitionSign i j).domRestrict

/-- The core is constructed from the actual overlap signs. Its
base cover and all cocycle fields are proved from the flattening
atlas. See Brown derivation012, section3. -/
noncomputable def normalBundleCore : FiberBundleCore ι S SignTypeˣ where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_source_at
  coordChange i j x v := A.transitionUnit i j x * v
  coordChange_self i x hx v := by rw [A.transitionUnit_self i x hx, one_mul]
  continuousOn_coordChange i j :=
    ((A.continuousOn_transitionUnit i j).comp continuous_fst.continuousOn
      (fun _ h => h.1)).mul continuous_snd.continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, A.transitionUnit_cocycle i j k x hx]

/-- The constructed total-space topology makes the actual projection
a covering map. See Brown derivation012, section3. -/
theorem normalBundle_isCoveringMap : IsCoveringMap A.normalBundleCore.proj :=
  FiberBundle.isCoveringMap

end BrownCollar.FlatteningAtlas
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.General.NormalBundleSection
section
/-!
# An actual section and coherent local normal signs

Lift the identity through the constructed normal covering, then use
its actual local trivializations. See Brown derivation012, section4.
-/

set_option autoImplicit false

open Set Bundle

namespace BrownCollar.FlatteningAtlas

variable {X P ι : Type*} [TopologicalSpace X] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {S : Set X} (A : FlatteningAtlas P S ι)
  [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] [Nonempty S]

/-- The actual normal covering has a continuous section, obtained by
lifting the identity with a prescribed initial positive unit.
See Brown derivation012, section4. -/
theorem exists_normalBundle_section :
    ∃ sigma : C(S, A.normalBundleCore.TotalSpace),
      ∀ x, A.normalBundleCore.proj (sigma x) = x := by
  let x0 : S := Classical.choice inferInstance
  let e0 : A.normalBundleCore.TotalSpace := ⟨x0, (1 : SignTypeˣ)⟩
  obtain ⟨sigma, ⟨_, hsigma⟩, _⟩ :=
    A.normalBundle_isCoveringMap.existsUnique_continuousMap_lifts
      (ContinuousMap.id S) x0 e0 rfl
  exact ⟨sigma, fun x => congrFun hsigma x⟩

/-- Coherent normal signs are extracted from the actual section.
They are continuous on the complete original base domains and obey
the actual transition equation. See Brown derivation012, section4. -/
theorem exists_coherent_normal_units :
    ∃ a : ι → S → SignTypeˣ,
      (∀ i, ContinuousOn (a i) (A.baseSet i)) ∧
      ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
        a j x = A.transitionUnit i j x * a i x := by
  obtain ⟨sigma, hsigma⟩ := A.exists_normalBundle_section
  let a : ι → S → SignTypeˣ := fun i x => (A.normalBundleCore.localTriv i (sigma x)).2
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hsource : ∀ x ∈ A.baseSet i,
        sigma x ∈ (A.normalBundleCore.localTriv i).source := by
      intro x hx
      change (sigma x).proj ∈ A.baseSet i
      have hp : (sigma x).proj = x := hsigma x
      rwa [hp]
    exact ((A.normalBundleCore.localTriv i).continuousOn.comp
      sigma.continuous.continuousOn hsource).snd
  · intro i j x hx
    have hp : (sigma x).proj = x := hsigma x
    change A.normalBundleCore.coordChange
        (A.normalBundleCore.indexAt (sigma x).proj) j (sigma x).proj (sigma x).snd =
      A.transitionUnit i j x * A.normalBundleCore.coordChange
        (A.normalBundleCore.indexAt (sigma x).proj) i (sigma x).proj (sigma x).snd
    rw [hp]
    exact (A.normalBundleCore.coordChange_comp (A.normalBundleCore.indexAt x) i j x
      ⟨⟨A.normalBundleCore.mem_baseSet_at x, hx.1⟩, hx.2⟩ (sigma x).snd).symm

end BrownCollar.FlatteningAtlas
end

-- PoincareLib.Topology.Manifold.Smoothing.Schoenflies.Coordinates.OrientedFlatteningCharts
section
/-!
# Actual oriented flattening charts from the normal section

Restrict where the section's local unit is constant, then multiply
the original normal coordinate by that unit. Coherence produces an
actual ambient agreement neighborhood at each common base point.
See Brown derivation013, section1.
-/

set_option autoImplicit false

open Set SignType

namespace BrownCollar

def normalScalar (s : SignTypeˣ) : ℝ := SignType.cast (s : SignType)

private theorem sign_real_cast (s : SignType) : sign (SignType.cast s : ℝ) = s := by
  cases s <;> norm_num [SignType.cast, sign_apply]

theorem normalScalar_ne_zero (s : SignTypeˣ) : normalScalar s ≠ 0 := by
  intro h
  have hsign := congrArg (fun r : ℝ => sign r) h
  rw [normalScalar, sign_real_cast, sign_zero] at hsign
  exact s.ne_zero hsign

theorem normalScalar_sign (s : SignTypeˣ) (t : ℝ) :
    sign (normalScalar s * t) = (s : SignType) * sign t := by
  rw [sign_mul, normalScalar, sign_real_cast]

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- An actual normal-coordinate reflection, with no change to the
tangential coordinate. See Brown derivation013, section1. -/
noncomputable def orientChart (e : OpenPartialHomeomorph X (P × ℝ)) (s : SignTypeˣ) :
    OpenPartialHomeomorph X (P × ℝ) :=
  e.transHomeomorph ((Homeomorph.refl P).prodCongr
    (Homeomorph.mulLeft₀ (normalScalar s) (normalScalar_ne_zero s)))

private theorem exists_constant_unit_domain {S : Set X}
    (e : OpenPartialHomeomorph X (P × ℝ)) (a : S → SignTypeˣ)
    (ha : ContinuousOn a ((Subtype.val : S → X) ⁻¹' e.source))
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧ O ⊆ e.source ∧
      ∀ b : S, (b : X) ∈ O → a b = a x := by
  let W := (Subtype.val : S → X) ⁻¹' e.source
  let V := W ∩ a ⁻¹' {a x}
  have hV : IsOpen V := ha.isOpen_inter_preimage
    (e.open_source.preimage continuous_subtype_val) (isOpen_discrete _)
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have hxV : x ∈ V := ⟨hx, rfl⟩
  have hxO : (x : X) ∈ O := by
    change x ∈ (Subtype.val : S → X) ⁻¹' O
    rw [hOV]
    exact hxV
  refine ⟨O ∩ e.source, hO.inter e.open_source, ⟨hxO, hx⟩,
    inter_subset_right, ?_⟩
  intro b hb
  have hbV : b ∈ V := by
    rw [← hOV]
    exact hb.1
  exact hbV.2

end BrownCollar

namespace BrownCollar.FlatteningAtlas

variable {X P ι : Type*} [TopologicalSpace X] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {S : Set X} (A : FlatteningAtlas P S ι)

/-- A coherent actual normal section produces actual oriented charts
covering the original subset. Their signs agree on an ambient open
neighborhood of each common base point. See derivation013, section1. -/
theorem exists_oriented_charts (a : ι → S → SignTypeˣ)
    (ha : ∀ i, ContinuousOn (a i) (A.baseSet i))
    (hcompat : ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
      a j x = A.transitionUnit i j x * a i x) :
    ∃ E : S → OpenPartialHomeomorph X (P × ℝ),
      (∀ x : S, (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0)) ∧
      ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V := by
  classical
  let I := A.indexAt
  let u : S → SignTypeˣ := fun x => a (I x) x
  have hchoose (x : S) : ∃ O : Set X,
      IsOpen O ∧ (x : X) ∈ O ∧ O ⊆ (A.chart (I x)).source ∧
      ∀ b : S, (b : X) ∈ O → a (I x) b = u x :=
    exists_constant_unit_domain (A.chart (I x)) (a (I x)) (ha (I x)) x
      (A.mem_source_at x)
  choose O hO hxO hOA hconst using hchoose
  let E : S → OpenPartialHomeomorph X (P × ℝ) := fun x =>
    orientChart ((A.chart (I x)).restr (O x)) (u x)
  have hsource (i : S) : (E i).source = O i := by
    change ((A.chart (I i)).restr (O i)).source = O i
    rw [OpenPartialHomeomorph.restr_source' _ _ (hO i)]
    exact inter_eq_right.mpr (hOA i)
  have hnormal (i : S) (y : X) :
      (E i y).2 = normalScalar (u i) * (A.chart (I i) y).2 := rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x
    rw [hsource]
    exact hxO x
  · intro i y hy
    rw [hsource] at hy
    rw [hnormal, mul_eq_zero, or_iff_right (normalScalar_ne_zero (u i))]
    exact A.pair (I i) y (hOA i hy)
  · intro i j x hx
    have hxi : (x : X) ∈ O i := by simpa only [hsource] using hx.1
    have hxj : (x : X) ∈ O j := by simpa only [hsource] using hx.2
    have hxA : x ∈ A.baseSet (I i) ∩ A.baseSet (I j) :=
      ⟨hOA i hxi, hOA j hxj⟩
    have hu := hcompat (I i) (I j) x hxA
    rw [hconst i x hxi, hconst j x hxj] at hu
    have huc : (u j : SignType) = A.transitionSign (I i) (I j) x * (u i : SignType) :=
      congrArg Units.val hu
    obtain ⟨_, T, hT, hxT, _, hsign⟩ := A.transitionSign_spec (I i) (I j) x hxA
    let V := (A.chart (I i)).source ∩ (A.chart (I i)) ⁻¹' T
    have hxVT : A.chart (I i) (x : X) ∈ T := by
      rw [← A.base_coordinate (I i) x hxA.1]
      exact hxT
    refine ⟨V, (A.chart (I i)).isOpen_inter_preimage hT, ⟨hxA.1, hxVT⟩, ?_⟩
    intro y hy
    have hyA : y ∈ (A.chart (I i)).source := hy.1
    have hsigny := hsign (A.chart (I i) y) hy.2
    change sign (A.chart (I j) ((A.chart (I i)).symm (A.chart (I i) y))).2 =
      A.transitionSign (I i) (I j) x * sign (A.chart (I i) y).2 at hsigny
    rw [(A.chart (I i)).left_inv hyA] at hsigny
    change sign (E i y).2 = sign (E j y).2
    rw [hnormal, hnormal, normalScalar_sign, normalScalar_sign, hsigny, huc]
    have hsq : A.transitionSign (I i) (I j) x * A.transitionSign (I i) (I j) x = 1 :=
      mul_inv_cancel₀ (A.transitionSign_ne_zero (I i) (I j) x)
    calc
      _ = (A.transitionSign (I i) (I j) x * A.transitionSign (I i) (I j) x) *
          ((u i : SignType) * sign (A.chart (I i) y).2) := by rw [hsq, one_mul]
      _ = _ := by ac_rfl

end BrownCollar.FlatteningAtlas
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.Mathlib.NormalProductAgreement
section
/-!
# Sign agreement in actual normal-product overlaps

An actual transition germ and literal normal-coordinate identities give
agreement on an actual open image in the common target. No PL property
of either product chart is required. See rigidity016, section2 and
Brown1962 Lemma6, pp.338--339.
-/

set_option autoImplicit false

open Set SignType

namespace BrownCollar

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Constant normal labels orient the literal normal coordinates
consistently on a whole open overlap neighborhood. In the proper-disk
application X is the original region subtype. See rigidity016, section2. -/
theorem NormalSignAt.exists_open_product_agreement
    {q r : OpenPartialHomeomorph (P × ℝ) X} {x : P} {ci ck : SignTypeˣ}
    (h : NormalSignAt (q.trans r.symm) x ((ck : SignType) * (ci : SignType)))
    (ni nk : X → ℝ)
    (hni : ∀ w ∈ q.source, ni (q w) = w.2)
    (hnk : ∀ w ∈ r.source, nk (r w) = w.2) :
    ∃ V : Set X, IsOpen V ∧ q (x, 0) ∈ V ∧ V ⊆ q.target ∩ r.target ∧
      EqOn (fun y => sign (normalScalar ci * ni y))
        (fun y => sign (normalScalar ck * nk y)) V := by
  obtain ⟨_, U, hU, hxU, hUs, hsign⟩ := h
  have hUq : U ⊆ q.source := fun w hw => (hUs hw).1
  refine ⟨q '' U, q.isOpen_image_of_subset_source hU hUq,
    mem_image_of_mem q hxU, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwr : q w ∈ r.target := (hUs hw).2
    exact ⟨q.map_source (hUq hw), hwr⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwr : q w ∈ r.target := (hUs hw).2
    have hnk' : nk (q w) = (r.symm (q w)).2 := by
      have hn := hnk (r.symm (q w)) (r.map_target hwr)
      rwa [r.right_inv hwr] at hn
    have hs := hsign w hw
    change sign (r.symm (q w)).2 =
      ((ck : SignType) * (ci : SignType)) * sign w.2 at hs
    change sign (normalScalar ci * ni (q w)) = sign (normalScalar ck * nk (q w))
    rw [normalScalar_sign, normalScalar_sign, hni w (hUq hw), hnk', hs]
    have hsq : (ck : SignType) * (ck : SignType) = 1 := mul_inv_cancel₀ ck.ne_zero
    calc
      (ci : SignType) * sign w.2 =
          ((ck : SignType) * (ck : SignType)) * ((ci : SignType) * sign w.2) := by
            rw [hsq, one_mul]
      _ = (ck : SignType) * (((ck : SignType) * (ci : SignType)) * sign w.2) := by
        ac_rfl

end BrownCollar
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.SourceDiskNormalLabels
section
/-!
# Constant labels on the original proper-disk pair charts

Restrict the identical original charts used by the normal covering to
ambient neighborhoods on which its units are constant. The resulting
original PL normal coordinates agree in sign on actual relative open
overlap neighborhoods. See rigidity016 and Brown1962 Lemma6, pp.338--339.
-/

set_option autoImplicit false

open Set Metric Geometry SignType

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- An actual original-atlas proper disk constructs PL pair charts with
constant nonzero normal labels and complete relative overlap agreement.
No whole dual-block or global collar assertion is made. See rigidity016. -/
theorem exists_original_proper_disk_normal_labels
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    ∃ (E : D → OpenPartialHomeomorph X C3) (w : D → ℝ),
      (∀ z,
        j z ∈ (E z).source ∧ E z (j z) = 0 ∧
        (∀ i,
          LocallyPiecewiseAffineOn ((e i).symm.trans (E z)) ((e i).symm.trans (E z)).source ∧
          LocallyPiecewiseAffineOn ((E z).symm.trans (e i)) ((E z).symm.trans (e i)).source) ∧
        (((E z).source ⊆ interior R ∧
          ∀ x ∈ (E z).source, x ∈ j '' D ↔ (E z x).2 = 0) ∨
         ((∀ x ∈ (E z).source, x ∈ R ↔ 0 ≤ (E z x).1.1) ∧
          ∀ x ∈ (E z).source, x ∈ j '' D ↔ 0 ≤ (E z x).1.1 ∧ (E z x).2 = 0)) ∧
        w z ≠ 0) ∧
      ∀ i k (z : D), j z ∈ (E i).source ∩ (E k).source →
        ∃ V : Set R, IsOpen V ∧ (⟨j z, hDR z.property⟩ : R) ∈ V ∧
          MapsTo (Subtype.val : R → X) V ((E i).source ∩ (E k).source) ∧
          EqOn (fun y : R => sign (w i * (E i (y : X)).2))
            (fun y : R => sign (w k * (E k (y : X)).2)) V := by
  classical
  obtain ⟨H, q, a, hH, hac, ha⟩ :=
    exists_original_proper_disk_normal_units he hj hemb hDR hproper
  let B (i : D) : Set D := {z | (z, (0 : ℝ)) ∈ (q i).source}
  have hB (i : D) : IsOpen (B i) :=
    (q i).open_source.preimage (continuous_id.prodMk continuous_const)
  have hchoose (i : D) : ∃ O : Set X,
      IsOpen O ∧ j i ∈ O ∧ O ⊆ (H i).source ∧
      ∀ z : D, j z ∈ O → z ∈ B i ∧ a i z = a i i := by
    obtain ⟨hpoint, _, _, _, _, hqpoint, _, _, _, _⟩ := hH i
    exact hemb.exists_open_constant_neighborhood (hB i) (hac i)
      hqpoint (H i).open_source hpoint
  choose O hO hiO hOH hconst using hchoose
  let E (i : D) := (H i).restr (O i)
  let w (i : D) := BrownCollar.normalScalar (a i i)
  have hsource (i : D) : (E i).source = O i := by
    change ((H i).restr (O i)).source = O i
    rw [(H i).restr_source' _ (hO i)]
    exact inter_eq_right.mpr (hOH i)
  have hEsub (i : D) : (E i).source ⊆ (H i).source := by
    rw [hsource]
    exact hOH i
  refine ⟨E, w, ?_, ?_⟩
  · intro z
    obtain ⟨_, _, hzero, hcompat, hmodel, _, _, _, _, _⟩ := hH z
    refine ⟨?_, hzero, ?_, ?_, BrownCollar.normalScalar_ne_zero (a z z)⟩
    · rw [hsource]
      exact hiO z
    · intro i
      constructor
      · change LocallyPiecewiseAffineOn ((e i).symm.trans (H z)) _
        exact (hcompat i).1.mono ((e i).symm.trans (E z)).open_source
          (fun _ hv => ⟨hv.1, hEsub z hv.2⟩)
      · change LocallyPiecewiseAffineOn ((H z).symm.trans (e i)) _
        exact (hcompat i).2.mono ((E z).symm.trans (e i)).open_source
          (fun _ hv => ⟨hv.1.1, hv.2⟩)
    · rcases hmodel with hi | hb
      · exact Or.inl ⟨fun _ hx => hi.1 (hEsub z hx),
          fun x hx => hi.2 x (hEsub z hx)⟩
      · exact Or.inr ⟨fun x hx => hb.1 x (hEsub z hx),
          fun x hx => hb.2 x (hEsub z hx)⟩
  · intro i k z hz
    have hzi : z ∈ B i ∧ a i z = a i i :=
      hconst i z (by simpa only [hsource] using hz.1)
    have hzk : z ∈ B k ∧ a k z = a k k :=
      hconst k z (by simpa only [hsource] using hz.2)
    have hs := ha i k z hzi.1 hzk.1
    rw [hzi.2, hzk.2] at hs
    obtain ⟨_, _, _, _, _, _, _, hzeroi, hnormi, _⟩ := hH i
    obtain ⟨_, _, _, _, _, _, _, _, hnormk, _⟩ := hH k
    obtain ⟨V, hV, hzV, _, hsign⟩ := hs.exists_open_product_agreement
      (fun y : R => (H i (y : X)).2) (fun y : R => (H k (y : X)).2)
      hnormi hnormk
    have hbase : q i (z, 0) = (⟨j z, hDR z.property⟩ : R) :=
      Subtype.ext (hzeroi z hzi.1)
    rw [hbase] at hzV
    refine ⟨V ∩ (Subtype.val : R → X) ⁻¹' ((E i).source ∩ (E k).source),
      hV.inter (((E i).open_source.inter (E k).open_source).preimage
        continuous_subtype_val), ⟨hzV, hz⟩, fun _ hy => hy.2, ?_⟩
    intro y hy
    exact hsign hy.1

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.Mathlib.MixedCompatibleChartPatch
section
/-!
# Finite original coordinates in a different chart model

Only the actual forward transition into the chosen chart is needed
to construct its complete finite coordinate patch. The target model
may differ from the original atlas model. See Hudson pp. 12--19
and rigidity derivation014, section2.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E V W X ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X V}

/-- An actual locally PL transition into another normed coordinate
model gives a finite patch with its entire image in the chosen chart
source. See rigidity014, section2. -/
theorem PolyhedralPLInCharts.exists_finite_mixed_chart_patch
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (G : OpenPartialHomeomorph X W)
    (hcompat : ∀ i, LocallyPiecewiseAffineOn
      ((e i).symm.trans G) ((e i).symm.trans G).source)
    (x : K.space) (hxG : f x ∈ G.source) :
    ∃ (N : SimplicialComplex ℝ E) (U : Set K.space),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen U ∧ x ∈ U ∧
      Subtype.val '' U ⊆ N.space ∧ MapsTo f N.space G.source ∧
      FinitePiecewiseAffineOn (G ∘ f) N.space := by
  obtain ⟨i, J, U, _, _, hU, hxU, hUJ, hfi, hcoords⟩ := hf.coordinates x
  let O : Set K.space := U ∩ (fun y => f y) ⁻¹' G.source
  have hO : IsOpen O := hU.inter (G.open_source.preimage hf.continuousOn.domRestrict)
  obtain ⟨N, U', hN, hNK, hU', hxU', hUN, hNO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO ⟨hxU, hxG⟩
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hUJ ⟨⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1,
      rfl⟩
  have hNG : MapsTo f N.space G.source := by
    intro y hy
    exact (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
  have hresult := (hcompat i).comp_finitePiecewiseAffineOn
    (hcoords.restrict N hN hNJ) (by
      intro y hy
      change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ G.source
      refine ⟨(e i).map_source (hfi (hNJ hy)), ?_⟩
      rw [(e i).left_inv (hfi (hNJ hy))]
      exact hNG hy)
  refine ⟨N, U', hN, hNK, hU', hxU', hUN, hNG, hresult.congr ?_⟩
  intro y hy
  change G ((e i).symm (e i (f y))) = G (f y)
  rw [(e i).left_inv (hfi (hNJ hy))]

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.Mathlib.RelativeMarkedChartStars
section
/-!
# Relative chart stars along the whole marked carrier

Add the actual complement of the closed marked set as one zero-formula
patch. Retaining relative patch membership excludes that patch at every
marked vertex. The whole selected star therefore keeps an actual
marked coordinate formula. See Hudson pp. 12--19 and rigidity014,
section2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Finite ι] [Finite κ]

/-- Relative coordinate patches covering a closed marked set give
whole face-affine stars at its vertices. The off-marked zero patch
cannot be selected there. All prescribed full polyhedra persist.
See rigidity014, section2. -/
theorem exists_full_subcomplex_faceAffine_marked_relative_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space)
    {S : Set E} (hS : IsClosed S)
    (N : ι → SimplicialComplex ℝ E) (hNK : ∀ i, (N i).space ⊆ K.space)
    (W : ι → Set K.space) (hW : ∀ i, IsOpen (W i))
    (hcover : ∀ x : K.space, (x : E) ∈ S → ∃ i, x ∈ W i)
    (hWN : ∀ i, Subtype.val '' W i ⊆ (N i).space)
    (f : ι → E → F) (hf : ∀ i, FinitePiecewiseAffineOn (f i) (N i).space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ t ∈ R.faces, (∀ v ∈ t, v ∈ (L a).vertices) → t ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, p ∈ S → ∃ i,
        (∀ x : K.space, (x : E) ∈ (R.closedStar p).space → x ∈ W i) ∧
        (R.closedStar p).space ⊆ (N i).space ∧
        (R.closedStar p).AffineOnFaces (f i) := by
  classical
  let N' : Option ι → SimplicialComplex ℝ E := fun i => i.elim K N
  let W' : Option ι → Set K.space := fun i =>
    i.elim (Subtype.val ⁻¹' Sᶜ) W
  let f' : Option ι → E → F := fun i => i.elim (fun _ => 0) f
  have hN' (i : Option ι) : (N' i).space ⊆ K.space := by
    cases i with
    | none => exact subset_rfl
    | some i => exact hNK i
  have hW' (i : Option ι) : IsOpen (W' i) := by
    cases i with
    | none => exact hS.isOpen_compl.preimage continuous_subtype_val
    | some i => exact hW i
  have hcover' (x : K.space) : ∃ i, x ∈ W' i := by
    by_cases hx : (x : E) ∈ S
    · obtain ⟨i, hi⟩ := hcover x hx
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  have hWN' (i : Option ι) : Subtype.val '' W' i ⊆ (N' i).space := by
    cases i with
    | none =>
        rintro _ ⟨x, _, rfl⟩
        exact x.property
    | some i => exact hWN i
  have hf' (i : Option ι) : FinitePiecewiseAffineOn (f' i) (N' i).space := by
    cases i with
    | none =>
        exact (K.affineOnFaces_affine
          (ContinuousAffineMap.const ℝ E (0 : F))).finitePiecewiseAffineOn hK
    | some i => exact hf i
  obtain ⟨R, L, hR, hRK, hL, hstars⟩ :=
    K.exists_full_subcomplex_faceAffine_relative_chart_stars hK J hJ hJK
      N' hN' W' hW' hcover' hWN' f' hf'
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpS
  have hpface : {p} ∈ R.faces := hp
  have hpstar : p ∈ (R.closedStar p).space := by
    apply (R.closedStar p).convexHull_subset_space (s := {p})
    · exact ⟨hpface, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        using hpface⟩
    · simp
  have hpK : p ∈ K.space := hRK.space_eq.subset (R.vertices_subset_space hp)
  obtain ⟨i, hiW, hiN, hif⟩ := hstars p hp
  cases i with
  | none => exact False.elim ((hiW ⟨p, hpK⟩ hpstar) hpS)
  | some i => exact ⟨i, hiW, hiN, hif⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.MarkedMixedChartStars
section
/-!
# Whole marked stars in the fixed original chart family

Compactness selects finitely many complete relative coordinate
patches of the given chart family. Their subdivision keeps every
marked star in one of those same charts. Prescribed relative open
neighborhoods are retained as well. See Hudson pp. 12--19 and
rigidity014, section2.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E V W X ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [Finite κ] {e : ι → OpenPartialHomeomorph X V}

/-- The fixed original chart at each marked point supplies its
whole coordinate star, retaining any prescribed relative open
neighborhood there. No ambient interior of the graph carrier is
assumed. See rigidity014, section2. -/
theorem PolyhedralPLInCharts.exists_full_marked_mixed_chart_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    {S : Set E} (hS : IsCompact S) (hSK : S ⊆ K.space)
    (G : S → OpenPartialHomeomorph X W)
    (hcompat : ∀ q i, LocallyPiecewiseAffineOn
      ((e i).symm.trans (G q)) ((e i).symm.trans (G q)).source)
    (hpoint : ∀ q : S, f q ∈ (G q).source)
    (U : S → Set K.space) (hU : ∀ q, IsOpen (U q))
    (hxU : ∀ q : S, (⟨q, hSK q.property⟩ : K.space) ∈ U q)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ t ∈ R.faces, (∀ v ∈ t, v ∈ (L a).vertices) → t ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, p ∈ S → ∃ q : S,
        (∀ x : K.space, (x : E) ∈ (R.closedStar p).space → x ∈ U q) ∧
        MapsTo f (R.closedStar p).space (G q).source ∧
        (R.closedStar p).AffineOnFaces (G q ∘ f) := by
  classical
  let k : S → K.space := fun x => ⟨x, hSK x.property⟩
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  choose N W0 _ hNK hW0 hxW0 hWN hNG hcoords using fun q : S =>
    hf.exists_finite_mixed_chart_patch K hK (G q) (hcompat q) (k q) (hpoint q)
  let W1 (q : S) : Set K.space := W0 q ∩ U q
  have hW1 (q : S) : IsOpen (W1 q) := (hW0 q).inter (hU q)
  have hxW1 (q : S) : k q ∈ W1 q := ⟨hxW0 q, hxU q⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q => k ⁻¹' W1 q)
    (fun q => (hW1 q).preimage hk) (fun q _ => mem_iUnion.mpr ⟨q, hxW1 q⟩)
  obtain ⟨R, L, hR, hRK, hL, hstars⟩ :=
    K.exists_full_subcomplex_faceAffine_marked_relative_stars hK J hJ hJK hS.isClosed
      (fun q : t => N q) (fun q => hNK q) (fun q : t => W1 q) (fun q => hW1 q)
      (by
        intro x hx
        obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : S)))
        exact ⟨⟨q, hqt⟩, hq⟩)
      (by
        intro q y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hWN q ⟨x, hx.1, rfl⟩)
      (fun q : t => G q ∘ f) (fun q => hcoords q)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpS
  obtain ⟨q, hqW, hqN, hqf⟩ := hstars p hp hpS
  exact ⟨q, fun x hx => (hqW x hx).2, fun _ hx => hNG q (hqN hx), hqf⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.DiskGraphParameter
section
/-!
# Exact graph images and parameters of an original proper disk

The same original-chart graph map gives finite images of the entire
disk and rim. Its actual finite PL inverse recovers every original
parameter. The original frontier meets this disk image in exactly
the rim image. See Hudson pp. 12--19 and rigidity derivation014,
section1; no collar or graph-ambient manifold is inferred.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- A fixed injective original-chart PL graph map retains the whole
proper disk, its exact old-boundary intersection and a finite PL
inverse with the original disk parameters. See rigidity014, section1. -/
theorem exists_proper_disk_graph_parameter
    {X G ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (F : X → G)
    (hF : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    (hFinj : InjOn F R) :
    ∃ (P T : SimplicialComplex ℝ G) (b : D ≃ₜ P.space) (u : G → V2),
      P.faces.Finite ∧ T.faces.Finite ∧
      P.space = F '' (j '' D) ∧ T.space = F '' (j '' Q) ∧
      b.IsFinitePL ∧ (∀ z : D, (b z : G) = F (j z)) ∧
      FinitePiecewiseAffineOn u P.space ∧
      (∀ z : D, u (F (j z)) = (z : V2)) ∧
      P.space ∩ F '' frontier R = T.space := by
  obtain ⟨_, _, _, _, _, _, hmodel, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := hmodel
  let J := K.frontierSubcomplex D
  have hJ : J.faces.Finite := K.frontierSubcomplex_finite _ hK
  have hJQ : J.space = Q := by
    rw [K.frontierSubcomplex_space isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
      frontier_closedBall _ one_ne_zero]
  have hjK : PolyhedralPLInCharts e j K.space := hKD.symm ▸ hj
  have hjJ : PolyhedralPLInCharts e j J.space :=
    hj.restrict_finite J hJ (hJQ.subset.trans sphere_subset_closedBall)
  have hfD : FinitePiecewiseAffineOn (F ∘ j) D := by
    simpa only [hKD] using hjK.finitePiecewiseAffineOn_comp K hK hF
  have hfQ : FinitePiecewiseAffineOn (F ∘ j) Q := by
    simpa only [hJQ] using hjJ.finitePiecewiseAffineOn_comp J hJ hF
  have hinj : InjOn (F ∘ j) D := by
    intro x hx y hy hxy
    have hjxy : j x = j y := hFinj (hDR hx) (hDR hy) hxy
    exact congrArg Subtype.val (hemb.injective
      (show (fun z : D => j z) ⟨x, hx⟩ = (fun z : D => j z) ⟨y, hy⟩ from hjxy))
  obtain ⟨P, hP, hPs⟩ := hfD.exists_finite_triangulation_image
  obtain ⟨T, hT, hTs⟩ := hfQ.exists_finite_triangulation_image
  obtain ⟨b0, hb0, hb0val⟩ := hfD.exists_homeomorph_image hinj
  let b : D ≃ₜ P.space := b0.trans (Homeomorph.setCongr hPs.symm)
  have hb : b.IsFinitePL := hb0.trans (Homeomorph.isFinitePL_setCongr hPs.symm P hP hPs)
  have hbval (z : D) : (b z : G) = F (j z) := hb0val z
  obtain ⟨u, hu, huval⟩ := hb.symm
  have huj (z : D) : u (F (j z)) = (z : V2) := by
    have h := huval (b z)
    rw [b.symm_apply_apply, hbval] at h
    exact h.symm
  have hPs' : P.space = F '' (j '' D) := by rw [hPs, image_comp]
  have hTs' : T.space = F '' (j '' Q) := by rw [hTs, image_comp]
  refine ⟨P, T, b, u, hP, hT, hPs', hTs', hb, hbval, hu, huj, ?_⟩
  rw [hPs', hTs']
  ext w
  constructor
  · rintro ⟨⟨x, ⟨z, hz, rfl⟩, rfl⟩, y, hy, hyz⟩
    have hyj : y = j z := hFinj (he.closed.frontier_subset hy) (hDR hz) hyz
    have hzQ : z ∈ Q := (hproper ⟨z, hz⟩).mp (hyj ▸ hy)
    exact ⟨j z, ⟨z, hzQ, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨⟨j z, ⟨z, sphere_subset_closedBall hz, rfl⟩, rfl⟩, ?_⟩
    exact ⟨j z, (hproper ⟨z, sphere_subset_closedBall hz⟩).mpr hz, rfl⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.IntrinsicDiskModel
section
/-!
# One original neighborhood model retaining the whole proper disk

The same compact neighborhood and graph map retain the region, its
old frontier, the disk and its whole rim as full finite subcomplexes.
The original disk parameter is affine on every ambient face, and the
literal model inverse is PL in the original atlas. See Hudson
pp. 12--19 and rigidity derivation014, section1. No assertion about
the frontier of the auxiliary neighborhood or its graph ambient
space is made.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- The actual proper disk and original region have one finite
neighborhood model with four full marked images and the exact disk
parameter affine on every face. See rigidity014, section1. -/
theorem exists_intrinsic_proper_disk_neighborhood_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (hR : IsCompact R) (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C) (u : (s → ℝ × V3) → V2),
      IsCompact C ∧ R ⊆ interior C ∧ Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' R ∧
      (A 1).space = F '' frontier R ∧ (A 2).space = F '' (j '' D) ∧
      (A 3).space = F '' (j '' Q) ∧
      (A 2).space ∩ (A 1).space = (A 3).space ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      K.AffineOnFaces u ∧ (∀ z : D, u (F (j z)) = (z : V2)) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, C, K0, H0, hC, hRCint, _, hK0, hFc, hF, hH0, hproj⟩ :=
    OpenPartialHomeomorph.exists_compact_PL_neighborhood_model
      e he.compatible he.cover hR isOpen_univ (subset_univ _)
  have hRC : R ⊆ C := hRCint.trans interior_subset
  have hFinj : InjOn F C := by
    intro x hx y hy hxy
    have h : H0 ⟨x, hx⟩ = H0 ⟨y, hy⟩ := Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H0.injective h)
  have hK0s : K0.space = F '' C := by
    ext z
    constructor
    · intro hz
      exact ⟨H0.symm ⟨z, hz⟩, (H0.symm ⟨z, hz⟩).property,
        (hH0 (H0.symm ⟨z, hz⟩)).symm.trans
          (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hH0 ⟨x, hx⟩]
      exact (H0 ⟨x, hx⟩).property
  obtain ⟨P0, B0, _, hP0, _, hB0, hP0s, hB0s, _, _⟩ :=
    OpenPartialHomeomorph.exists_finite_PL_domain_image_pair
      e he.cover hFc hF hR (hFinj.mono hRC) he.halfspace
  obtain ⟨P, T, _, u0, hP, hT, hPs, hTs, _, _, hu0, hu0j, hPT⟩ :=
    exists_proper_disk_graph_parameter he hj hemb hDR hproper F hF (hFinj.mono hRC)
  have hPK0 : P.space ⊆ K0.space := by
    rw [hPs, hK0s]
    exact image_mono (image_subset_iff.mpr (fun _ hz => hRC (hDR hz)))
  obtain ⟨u, hu, huu0, _, _⟩ :=
    hu0.exists_supported_extension K0 hK0 hPK0 isOpen_univ (subset_univ _)
  have huj (z : D) : u (F (j z)) = (z : V2) := by
    have hzP : F (j z) ∈ P.space := by
      rw [hPs]
      exact ⟨j z, ⟨z, z.property, rfl⟩, rfl⟩
    exact (huu0 hzP).trans (hu0j z)
  obtain ⟨K1, hK1, hK1s, hufaces⟩ := hu
  let J : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3) := ![P0, B0, P, T]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hP0
    · exact hB0
    · exact hP
    · exact hT
  have hJK1 : ∀ i, (J i).space ⊆ K1.space := by
    intro i
    rw [hK1s, hK0s]
    fin_cases i
    · change P0.space ⊆ F '' C
      rw [hP0s]
      exact image_mono hRC
    · change B0.space ⊆ F '' C
      rw [hB0s]
      exact image_mono (he.closed.frontier_subset.trans hRC)
    · change P.space ⊆ F '' C
      rw [hPs]
      exact image_mono (image_subset_iff.mpr (fun _ hz => hRC (hDR hz)))
    · change T.space ⊆ F '' C
      rw [hTs]
      exact image_mono (image_subset_iff.mpr
        (fun _ hz => hRC (hDR (sphere_subset_closedBall hz))))
  obtain ⟨K, A, hK, hKK1, hA⟩ :=
    K1.exists_subdivision_with_finite_full_polyhedra hK1 J hJ hJK1
  have hKK0 : K.space = K0.space := hKK1.space_eq.trans hK1s
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.symm)
  have hHF (x : C) : (H x : s → ℝ × V3) = F x := hH0 x
  have hA0 : (A 0).space = F '' R := (hA 0).2.1.trans hP0s
  have hA1 : (A 1).space = F '' frontier R := (hA 1).2.1.trans hB0s
  have hA2 : (A 2).space = F '' (j '' D) := (hA 2).2.1.trans hPs
  have hA3 : (A 3).space = F '' (j '' Q) := (hA 3).2.1.trans hTs
  have hAint : (A 2).space ∩ (A 1).space = (A 3).space := by
    rw [hA2, hA1, hA3, ← hPs, ← hTs]
    exact hPT
  let x0 : C := ⟨j 0, hRC (hDR (mem_closedBall_self zero_le_one))⟩
  obtain ⟨g, hgc, hg, hgPL⟩ :=
    exists_polyhedral_PL_model_inverse e K hK H F (Subset.refl C) x0 hHF hproj
  refine ⟨s, F, C, K, A, H, g, u, hC, hRCint, hFc, hF, hK, ?_,
    hKK0.trans hK0s, hA0, hA1, hA2, hA3, hAint, hHF, hgc, hg, hgPL,
    hKK1.affineOnFaces hufaces, huj, hproj⟩
  exact fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.DiskModelCoordinates
section
/-!
# Literal original parameters on the marked disk image

The graph map, its actual model inverse and the retained disk
parameter identify every point of the whole marked disk. This
selects the same original pair-chart family for finite stars.
See Hudson pp. 12--19 and rigidity014, sections1--2.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1

/-- Every point of the marked graph disk has its original disk
parameter, and that parameter gives exactly the literal original
model inverse. See rigidity014, sections1--2. -/
theorem disk_parameter_eq_model_inverse
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {C : Set X} {K : Set E} (H : C ≃ₜ K) (F : X → E) (g : E → C)
    (hHF : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K, (g z : X) = (H.symm z : X))
    {j : V2 → X} (hDC : MapsTo j D C) (u : E → V2)
    (hu : ∀ z : D, u (F (j z)) = (z : V2))
    {x : E} (hx : x ∈ F '' (j '' D)) :
    u x ∈ D ∧ j (u x) = (g x : X) := by
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
  have huz : u (F (j z)) = z := hu ⟨z, hz⟩
  refine ⟨huz.symm ▸ hz, ?_⟩
  rw [huz]
  let zC : C := ⟨j z, hDC hz⟩
  have h := hg (H zC)
  rw [H.symm_apply_apply, hHF] at h
  exact h.symm

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.IntrinsicDiskChartStars
section
/-!
# The fixed original disk charts on one intrinsic finite model

Use the retained original disk parameter to select the given pair
chart family. The same graph map and model inverse survive the full
marked subdivision. Original disk points lie in the interior of the
auxiliary compact neighborhood, so their chart-star images contain
genuine three-dimensional open neighborhoods. See rigidity014,
sections2--3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- The fixed actual chart family selected for the original proper
disk gives complete affine stars on the same intrinsic finite model.
No second choice of pair charts is made. See rigidity014, sections2--3. -/
theorem exists_intrinsic_proper_disk_chart_stars
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (hR : IsCompact R) (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (G : D → OpenPartialHomeomorph X C3)
    (hGpoint : ∀ z : D, j z ∈ (G z).source)
    (hGcompat : ∀ z i, LocallyPiecewiseAffineOn
      ((e i).symm.trans (G z)) ((e i).symm.trans (G z)).source) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C) (u : (s → ℝ × V3) → V2),
      IsCompact C ∧ R ⊆ interior C ∧ Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' R ∧
      (A 1).space = F '' frontier R ∧ (A 2).space = F '' (j '' D) ∧
      (A 3).space = F '' (j '' Q) ∧
      (A 2).space ∩ (A 1).space = (A 3).space ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      K.AffineOnFaces u ∧ (∀ z : D, u (F (j z)) = (z : V2)) ∧
      (∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) ∧
      ∀ p ∈ (A 2).vertices, ∃ z : D,
        MapsTo (fun w => (g w : X)) (K.closedStar p).space (G z).source ∧
        (K.closedStar p).AffineOnFaces (fun w => G z (g w)) ∧
        InjOn (fun w => G z (g w)) (K.closedStar p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (G z).source ∧
          O ⊆ (fun w => (g w : X)) '' (K.closedStar p).space) ∧
        G z (g p) ∈ interior ((fun w => G z (g w)) '' (K.closedStar p).space) := by
  classical
  obtain ⟨s, F, C, K0, A0, H0, g, u, hC, hRCint, hFc, hF, hK0, hA0,
    hK0s, hA00, hA01, hA02, hA03, hA0int, hH0, hgc, hg, hgPL, huface, hu, hproj⟩ :=
    exists_intrinsic_proper_disk_neighborhood_model hR he hj hemb hDR hproper
  have hDC : MapsTo j D C := fun _ hz => interior_subset (hRCint (hDR hz))
  have hparameter (x : (A0 2).space) :
      u x ∈ D ∧ j (u x) = (g x : X) :=
    disk_parameter_eq_model_inverse H0 F g hH0 hg hDC u hu (hA02.subset x.property)
  let z : (A0 2).space → D := fun x => ⟨u x, (hparameter x).1⟩
  let B (x : (A0 2).space) := G (z x)
  have hBpoint (x : (A0 2).space) : (g x : X) ∈ (B x).source := by
    rw [← (hparameter x).2]
    exact hGpoint (z x)
  obtain ⟨K, A, hK, hKK0, hA, hstars⟩ :=
    hgPL.exists_full_marked_mixed_chart_stars K0 hK0
      ((A0 2).isCompact_space_of_finite (hA0 2).2.1)
      (SimplicialComplex.space_subset_of_le (hA0 2).1)
      B (fun x i => hGcompat (z x) i) hBpoint
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
      A0 (fun a => (hA0 a).2.1)
      (fun a => SimplicialComplex.space_subset_of_le (hA0 a).1)
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  have hHF (x : C) : (H x : s → ℝ × V3) = F x := hH0 x
  have hg' (x : K.space) : (g x : X) = (H.symm x : X) :=
    hg ⟨x, hKK0.space_eq.subset x.property⟩
  have hA2 : (A 2).space = F '' (j '' D) := (hA 2).2.1.trans hA02
  have hAint : (A 2).space ∩ (A 1).space = (A 3).space := by
    rw [(hA 2).2.1, (hA 1).2.1, (hA 3).2.1]
    exact hA0int
  refine ⟨s, F, C, K, A, H, g, u, hC, hRCint, hFc, hF, hK, ?_,
    hKK0.space_eq.trans hK0s, (hA 0).2.1.trans hA00, (hA 1).2.1.trans hA01,
    hA2, (hA 3).2.1.trans hA03, hAint, hHF,
    hKK0.space_eq.symm ▸ hgc, hg', hKK0.space_eq.symm ▸ hgPL,
    hKK0.affineOnFaces huface, hu, hproj, ?_⟩
  · exact fun a => ⟨(hA a).1, hK.subset (hA a).1, (hA a).2.2⟩
  · intro p hp
    have hpK : p ∈ K.vertices := (hA 2).1 hp
    have hpA0 : p ∈ (A0 2).space :=
      (hA 2).2.1.subset ((A 2).vertices_subset_space hp)
    obtain ⟨x, _, hsource, hface⟩ := hstars p hpK hpA0
    have hpR : (g p : X) ∈ R := by
      obtain ⟨hpD, hpval⟩ := hparameter ⟨p, hpA0⟩
      rw [← hpval]
      exact hDR hpD
    obtain ⟨hinj, hO, hint⟩ :=
      K.exists_original_open_neighborhood_inside_closedStar hK H g hg'
        hpK (hRCint hpR) (G (z x)) hsource
    exact ⟨z x, hsource, hface, hinj, hO, hint⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalProperDiskTriangulation
section
/-!
# One constructed original-atlas proper-disk triangulation

The original graph, its inverse, all four full marked carriers and the
same labelled chart family are retained together. The graph ambient
dimension is unrestricted. No collar or cut is included in these data.
See Hudson1969, pp.12--19, 58--63 and rigidity018.
-/

set_option autoImplicit false

open Set Metric Geometry SignType

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]

open Classical in
/-- Actual outputs of the original proper-disk chart and graph
constructions, retained on one common finite model. Existence below
uses only the original proper disk. See rigidity018, sections1--3. -/
structure OriginalProperDiskTriangulation
    (e : ι → OpenPartialHomeomorph X V3) (R : Set X) (j : V2 → X) where
  /-- The finite original graph index set. -/
  index : Finset R
  /-- The single original graph map. -/
  graph : X → (index → ℝ × V3)
  /-- The compact original neighborhood being modeled. -/
  neighborhood : Set X
  /-- The common finite geometric complex. -/
  ambient : SimplicialComplex ℝ (index → ℝ × V3)
  /-- Region, old frontier, disk and entire rim, in that order. -/
  marked : Fin 4 → SimplicialComplex ℝ (index → ℝ × V3)
  /-- The actual homeomorphism represented by the same graph. -/
  model : neighborhood ≃ₜ ambient.space
  /-- A total representative of the literal model inverse. -/
  inverse : (index → ℝ × V3) → neighborhood
  /-- The retained original square parameter. -/
  parameter : (index → ℝ × V3) → V2
  /-- Compactness of the whole original neighborhood. -/
  compact_neighborhood : IsCompact neighborhood
  /-- The whole region lies in the original ambient interior. -/
  region_interior : R ⊆ interior neighborhood
  /-- The same graph map is continuous on X. -/
  graph_continuous : Continuous graph
  /-- The graph has actual finite local formulas in every old chart. -/
  graph_originalPL : ∀ i,
    LocallyPiecewiseAffineOn (graph ∘ (e i).symm) (e i).target
  /-- Finiteness of the common complex. -/
  finite : ambient.faces.Finite
  /-- Every mark is an actual subcomplex of the same ambient complex. -/
  marked_le : ∀ i, marked i ≤ ambient
  /-- Each whole mark is full. -/
  marked_full : ∀ i t, t ∈ ambient.faces →
    (∀ v ∈ t, v ∈ (marked i).vertices) → t ∈ (marked i).faces
  /-- The entire modeled neighborhood image. -/
  ambient_space : ambient.space = graph '' neighborhood
  /-- The complete original region image. -/
  region_space : (marked 0).space = graph '' R
  /-- The complete original frontier image. -/
  boundary_space : (marked 1).space = graph '' frontier R
  /-- The entire original disk image. -/
  disk_space : (marked 2).space = graph '' (j '' D)
  /-- The entire original rim image. -/
  rim_space : (marked 3).space = graph '' (j '' Q)
  /-- Exact original disk contact with the whole old frontier. -/
  disk_boundary_inter : (marked 2).space ∩ (marked 1).space = (marked 3).space
  /-- The model is the literal graph on the entire neighborhood. -/
  model_eq : ∀ x : neighborhood, (model x : index → ℝ × V3) = graph x
  /-- Continuity of the actual inverse on the complete carrier. -/
  inverse_continuous : ContinuousOn inverse ambient.space
  /-- The total inverse retains the actual homeomorphism inverse. -/
  inverse_eq : ∀ x : ambient.space, (inverse x : X) = (model.symm x : X)
  /-- Original-atlas PL certificates for that same inverse. -/
  inverse_originalPL :
    PolyhedralPLInCharts e (fun x => (inverse x : X)) ambient.space
  /-- The original parameter is affine on every common face. -/
  parameter_affine : ambient.AffineOnFaces parameter
  /-- Every original square parameter value is retained. -/
  parameter_original : ∀ z : D, parameter (graph (j z)) = (z : V2)
  /-- The original local affine chart projections are unchanged. -/
  projections : ∀ x ∈ neighborhood,
    ∃ (i : ι) (V : Set X) (a : (index → ℝ × V3) →ᴬ[ℝ] V3),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ graph) (e i) V
  /-- The whole actual disk remains in the original region. -/
  disk_in_region : MapsTo j D R
  /-- The single restricted original PL pair-chart family. -/
  chart : D → OpenPartialHomeomorph X C3
  /-- One constant normal label for each entire original chart. -/
  weight : D → ℝ
  /-- Each original parameter point lies in its selected chart. -/
  chart_point : ∀ z : D, j z ∈ (chart z).source
  /-- The original chart center is retained. -/
  chart_center : ∀ z : D, chart z (j z) = 0
  /-- Both whole original-atlas transition directions are PL. -/
  chart_compatible : ∀ z i,
    LocallyPiecewiseAffineOn ((e i).symm.trans (chart z))
      ((e i).symm.trans (chart z)).source ∧
    LocallyPiecewiseAffineOn ((chart z).symm.trans (e i))
      ((chart z).symm.trans (e i)).source
  /-- The complete original region/disk pair on each chart source. -/
  chart_model : ∀ z,
    ((chart z).source ⊆ interior R ∧
      ∀ x ∈ (chart z).source, x ∈ j '' D ↔ (chart z x).2 = 0) ∨
    ((∀ x ∈ (chart z).source, x ∈ R ↔ 0 ≤ (chart z x).1.1) ∧
      ∀ x ∈ (chart z).source, x ∈ j '' D ↔ 0 ≤ (chart z x).1.1 ∧ (chart z x).2 = 0)
  /-- Each label preserves both strict sides. -/
  weight_nonzero : ∀ z, weight z ≠ 0
  /-- Literal sign agreement on an actual relative original overlap. -/
  overlap : ∀ i k (z : D), j z ∈ (chart i).source ∩ (chart k).source →
    ∃ V : Set R, IsOpen V ∧ (⟨j z, disk_in_region z.property⟩ : R) ∈ V ∧
      MapsTo (Subtype.val : R → X) V ((chart i).source ∩ (chart k).source) ∧
      EqOn (fun y : R => sign (weight i * (chart i (y : X)).2))
        (fun y : R => sign (weight k * (chart k (y : X)).2)) V
  /-- One index from that same family for each actual disk vertex. -/
  chart_index : (marked 2).vertices → D
  /-- The selected source contains the whole transported star. -/
  star_source : ∀ p : (marked 2).vertices,
    MapsTo (fun x => (inverse x : X)) (ambient.closedStar p).space
      (chart (chart_index p)).source
  /-- The literal selected chart is affine on every whole star face. -/
  star_affine : ∀ p : (marked 2).vertices,
    (ambient.closedStar p).AffineOnFaces (fun x => chart (chart_index p) (inverse x))
  /-- Injectivity on the whole star, in the genuine chart model. -/
  star_injective : ∀ p : (marked 2).vertices,
    InjOn (fun x => chart (chart_index p) (inverse x)) (ambient.closedStar p).space
  /-- A genuine original open neighborhood inside each transported star. -/
  star_neighborhood : ∀ p : (marked 2).vertices,
    ∃ O : Set X, IsOpen O ∧ (inverse p : X) ∈ O ∧
      O ⊆ (chart (chart_index p)).source ∧
      O ⊆ (fun x => (inverse x : X)) '' (ambient.closedStar p).space
  /-- Interior is in the original three-dimensional chart target. -/
  star_interior : ∀ p : (marked 2).vertices,
    chart (chart_index p) (inverse p) ∈
      interior ((fun x => chart (chart_index p) (inverse x)) '' (ambient.closedStar p).space)

/-- The original compact PL domain and actual proper disk construct
the complete record with a single fixed labelled chart family.
No block, collar or cut premise is added. See rigidity018, section3. -/
theorem exists_original_proper_disk_triangulation [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (hR : IsCompact R) (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    Nonempty (OriginalProperDiskTriangulation e R j) := by
  classical
  obtain ⟨B, w, hB, hoverlap⟩ :=
    exists_original_proper_disk_normal_labels he hj hemb hDR hproper
  obtain ⟨s, F, C, K, A, H, g, u, hC, hRC, hFc, hFPL, hK, hA,
    hKs, hA0, hA1, hA2, hA3, hAint, hHF, hgc, hg, hgPL, huf, hu, hproj, hstars⟩ :=
    exists_intrinsic_proper_disk_chart_stars hR he hj hemb hDR hproper B
      (fun z => (hB z).1) (fun z i => ((hB z).2.2.1 i).1)
  choose z hsource hface hinj hneighborhood hinterior using
    fun p : (A 2).vertices => hstars p p.property
  exact ⟨{
    index := s
    graph := F
    neighborhood := C
    ambient := K
    marked := A
    model := H
    inverse := g
    parameter := u
    compact_neighborhood := hC
    region_interior := hRC
    graph_continuous := hFc
    graph_originalPL := hFPL
    finite := hK
    marked_le := fun i => (hA i).1
    marked_full := fun i => (hA i).2.2
    ambient_space := hKs
    region_space := hA0
    boundary_space := hA1
    disk_space := hA2
    rim_space := hA3
    disk_boundary_inter := hAint
    model_eq := hHF
    inverse_continuous := hgc
    inverse_eq := hg
    inverse_originalPL := hgPL
    parameter_affine := huf
    parameter_original := hu
    projections := hproj
    disk_in_region := hDR
    chart := B
    weight := w
    chart_point := fun z => (hB z).1
    chart_center := fun z => (hB z).2.1
    chart_compatible := fun z => (hB z).2.2.1
    chart_model := fun z => (hB z).2.2.2.1
    weight_nonzero := fun z => (hB z).2.2.2.2
    overlap := hoverlap
    chart_index := z
    star_source := hsource
    star_affine := hface
    star_injective := hinj
    star_neighborhood := hneighborhood
    star_interior := hinterior }⟩

end PoincareMT.M76
end
