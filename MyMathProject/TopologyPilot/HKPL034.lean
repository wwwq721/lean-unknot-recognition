-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL033

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.CompactZeroFiberBand
section
/-!
# A uniform compact neighborhood of the entire zero fiber

A continuous real height on a compact carrier has all sufficiently
small absolute-height points in any open neighborhood of its zero
fiber. This uses the entire compact complement, including interiors
of edges. See Alexander 1924, pp. 6--8 and M76 derivation 268.
-/

set_option autoImplicit false

open Set
open scoped Topology

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- An open neighborhood of a compact carrier's whole zero fiber
contains a uniform closed height band. The zero fiber and compact
complement may be empty. See M76 derivation 268. -/
theorem IsCompact.exists_pos_abs_le_subset_of_zero_fiber
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) {f : X → ℝ}
    (hf : ContinuousOn f K) (hzero : K ∩ {x | f x = 0} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, |f x| ≤ δ → x ∈ U := by
  have hcompact : IsCompact (f '' (K \ U)) :=
    (hK.diff hU).image_of_continuousOn (hf.mono sdiff_subset)
  have hnot : (0 : ℝ) ∉ f '' (K \ U) := by
    rintro ⟨x, hx, hfx⟩
    exact hx.2 (hzero ⟨hx.1, hfx⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hcompact.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨ε / 2, by positivity, ?_⟩
  intro x hx hfx
  by_contra hxU
  have hb : f x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  exact hball hb ⟨x, ⟨hx, hxU⟩, rfl⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.CollarLevelResidualGluing
section
/-!
# Comparing collar levels while fixing their common residual

Two finite PL charts of the same base identify their collar
pieces. Exact contact tests and agreement on those contacts
allow the comparison to be pasted with the residual identity.
See Alexander 1924, pp. 7--8, Hudson 1969, pp. 15--19 and
M76 derivation 231.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {V E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Charts of the same collar base extend to a finite PL
comparison fixing the residual pointwise when their contact
tests agree and the actual contact points are unchanged.
Both marked pieces are retained. See Alexander pp. 7--8 and
M76 derivation 231. -/
theorem IsFinitePL.exists_union_homeomorph_fixing_residual
    {S q : Set V} {T₀ T₁ R : Set E} {L₀ : S ≃ₜ T₀} (hL₀ : L₀.IsFinitePL)
    {L₁ : S ≃ₜ T₁} (hL₁ : L₁.IsFinitePL)
    (hcontact₀ : ∀ x : S, (L₀ x : E) ∈ R ↔ (x : V) ∈ q)
    (hcontact₁ : ∀ x : S, (L₁ x : E) ∈ R ↔ (x : V) ∈ q)
    (hcontact : ∀ x : S, (x : V) ∈ q → (L₀ x : E) = L₁ x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R) :
    ∃ F : (T₀ ∪ R : Set E) ≃ₜ (T₁ ∪ R : Set E), F.IsFinitePL ∧
      (∀ x : R, (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
      (∀ x : S, (F ⟨L₀ x, Or.inl (L₀ x).property⟩ : E) = L₁ x) ∧
      (∀ x : (T₀ ∪ R : Set E), (x : E) ∈ T₀ ↔ (F x : E) ∈ T₁) ∧
      ∀ x : (T₀ ∪ R : Set E), (x : E) ∈ R ↔ (F x : E) ∈ R := by
  let e := L₀.symm.trans L₁
  have he : e.IsFinitePL := hL₀.symm.trans hL₁
  have hR : (Homeomorph.refl R).IsFinitePL :=
    ⟨id, ⟨J, hJ, hJR, J.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  have hoverlap (x : T₀) : (x : E) ∈ R ↔ (e x : E) ∈ R := by
    have h₀ : (x : E) ∈ R ↔ (L₀.symm x : V) ∈ q := by
      simpa only [L₀.apply_symm_apply] using hcontact₀ (L₀.symm x)
    exact h₀.trans (hcontact₁ (L₀.symm x)).symm
  have hagree (x : E) (hx : x ∈ T₀) (hxR : x ∈ R) :
      (e ⟨x, hx⟩ : E) = (Homeomorph.refl R ⟨x, hxR⟩ : E) := by
    have h₀ : (L₀ (L₀.symm ⟨x, hx⟩) : E) = x :=
      congrArg Subtype.val (L₀.apply_symm_apply _)
    have hq : (L₀.symm ⟨x, hx⟩ : V) ∈ q :=
      (hcontact₀ _).mp (h₀.symm ▸ hxR)
    exact (hcontact _ hq).symm.trans h₀
  obtain ⟨F, hF, hF₀, hFR⟩ :=
    Homeomorph.exists_union_finitePL e (Homeomorph.refl R) he hR hoverlap hagree
  have hkeep (x : R) : F ⟨x, Or.inr x.property⟩ = ⟨x, Or.inr x.property⟩ :=
    Subtype.ext (hFR x)
  refine ⟨F, hF, hFR, ?_, ?_, ?_⟩
  · intro x
    simpa only [e, Homeomorph.trans_apply, L₀.symm_apply_apply] using hF₀ (L₀ x)
  · exact F.mem_subset_iff_of_extension e subset_union_left subset_union_left
      (fun x => Subtype.ext (hF₀ x))
  · exact F.mem_subset_iff_of_extension (Homeomorph.refl R)
      subset_union_right subset_union_right hkeep

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.AlexanderRecursiveRemainderTransport
section
/-!
# Joint height transport across the fixed residual

Two finite PL charts of one whole collar agree at their exact
residual contacts. The union-pasting construction gives one
map preserving height on the whole remainder, simultaneously
across every level. See Alexander 1924, pp. 7--8 and M76
derivation 256.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {V E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A common height on the two actual collar charts extends
over their fixed finite residual as one finite PL map. The
same map preserves both whole pieces and the height function
at every point. No regularity of the residual is inferred.
See Alexander pp. 7--8 and M76 derivation 256. -/
theorem IsFinitePL.exists_height_preserving_union_fixing_residual
    {S q : Set V} {T₀ T₁ R : Set E} {L₀ : S ≃ₜ T₀} (hL₀ : L₀.IsFinitePL)
    {L₁ : S ≃ₜ T₁} (hL₁ : L₁.IsFinitePL)
    (hcontact₀ : ∀ x : S, (L₀ x : E) ∈ R ↔ (x : V) ∈ q)
    (hcontact₁ : ∀ x : S, (L₁ x : E) ∈ R ↔ (x : V) ∈ q)
    (hcontact : ∀ x : S, (x : V) ∈ q → (L₀ x : E) = L₁ x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (A : E → ℝ) (hheight : ∀ x : S, A (L₁ x) = A (L₀ x)) :
    ∃ F : (T₀ ∪ R : Set E) ≃ₜ (T₁ ∪ R : Set E), F.IsFinitePL ∧
      (∀ x : (T₀ ∪ R : Set E), A (F x) = A x) ∧
      (∀ x : R, (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
      (∀ x : S, (F ⟨L₀ x, Or.inl (L₀ x).property⟩ : E) = L₁ x) ∧
      (∀ x : (T₀ ∪ R : Set E), (x : E) ∈ T₀ ↔ (F x : E) ∈ T₁) ∧
      ∀ x : (T₀ ∪ R : Set E), (x : E) ∈ R ↔ (F x : E) ∈ R := by
  obtain ⟨F, hF, hFR, hFC, hF₀, hFRmem⟩ :=
    hL₀.exists_union_homeomorph_fixing_residual hL₁ hcontact₀ hcontact₁
      hcontact J hJ hJR
  refine ⟨F, hF, ?_, hFR, hFC, hF₀, hFRmem⟩
  intro x
  rcases x.property with hx | hx
  · let p := L₀.symm ⟨x, hx⟩
    have hp : (L₀ p : E) = x := congrArg Subtype.val (L₀.apply_symm_apply _)
    have hxp : (⟨L₀ p, Or.inl (L₀ p).property⟩ : (T₀ ∪ R : Set E)) = x :=
      Subtype.ext hp
    have hFx : (F x : E) = L₁ p := hxp ▸ hFC p
    exact (congrArg A hFx).trans ((hheight p).trans (congrArg A hp))
  · exact congrArg A (hFR ⟨x, hx⟩)

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineSlabComplex
section
/-!
# Exact finite triangulations of closed affine slabs

Two weak affine halfspace cuts retain both boundary levels,
including empty slabs and constant heights. See Hudson 1969,
pp. 12--14 and M76 derivation 211.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The part of a finite polyhedron in any closed affine slab
has an exact finite triangulation. No regularity or ordering
of the two bounds is required. See M76 derivation 211. -/
theorem exists_finite_affineSlab_complex (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (a b : ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | A x ∈ Icc a b} := by
  classical
  let B := AffineMap.const ℝ E a - A
  let C := A - AffineMap.const ℝ E b
  obtain ⟨L, hL, hspace⟩ := K.exists_finite_triangulation_inter_halfspaces hK {B, C}
  refine ⟨L, hL, hspace.trans ?_⟩
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, mem_ofPred_eq]
  change (a - A x ≤ 0 ∧ A x - b ≤ 0) ↔ A x ∈ Icc a b
  simp only [sub_nonpos, mem_Icc]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.AlexanderRecursiveBandTransport
section
/-!
# Whole regular bands under one height-preserving PL map

The actual remainder comparison restricts to exact closed
bands and transports an existing finite PL product chart.
The inverse bottom restriction normalizes the transported
chart on its actual target bottom. See Alexander 1924,
p. 7, Hudson 1969, pp. 12--19 and M76 derivation 256.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Set E} {T : Set V} {F : S ≃ₜ T}

omit [FiniteDimensional ℝ V] in
/-- One finite PL map preserving affine height restricts to
every exact closed band, with its original pointwise formula.
Empty bands, equal bounds and constant heights are included.
See Hudson pp. 12--19 and M76 derivation 256. -/
theorem IsFinitePL.exists_affineBand_restriction (hF : F.IsFinitePL)
    (A : E →ᵃ[ℝ] ℝ) (B : V →ᵃ[ℝ] ℝ)
    (hheight : ∀ x : S, B (F x) = A x) (a b : ℝ) :
    ∃ G : (S ∩ {x | A x ∈ Icc a b} : Set E) ≃ₜ
        (T ∩ {y | B y ∈ Icc a b} : Set V), G.IsFinitePL ∧
      (∀ x, (G x : V) = F ⟨x, x.property.1⟩) ∧
      ∀ x, B (G x) = A x := by
  have hcopy := hF
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, hJS⟩ := K.exists_finite_affineSlab_complex hK A a b
  rw [hKS] at hJS
  have hmem (x : S) : (x : E) ∈ S ∩ {x | A x ∈ Icc a b} ↔
      (F x : V) ∈ T ∩ {y | B y ∈ Icc a b} := by
    simp only [mem_inter_iff, mem_ofPred_eq, x.property, (F x).property,
      true_and, hheight x]
  let G := F.restrictSubsets inter_subset_left inter_subset_left hmem
  exact ⟨G, hF.restrictSubsets inter_subset_left inter_subset_left hmem J hJ hJS,
    fun _ => rfl, fun x => hheight ⟨x, x.property.1⟩⟩

omit [FiniteDimensional ℝ V] in
/-- The exact affine-level restriction of one finite PL
height-preserving map retains its actual pointwise values.
No level regularity or nonemptiness is assumed.
See Hudson pp. 12--19 and M76 derivation 256. -/
theorem IsFinitePL.exists_affineLevel_restriction (hF : F.IsFinitePL)
    (A : E →ᵃ[ℝ] ℝ) (B : V →ᵃ[ℝ] ℝ)
    (hheight : ∀ x : S, B (F x) = A x) (a : ℝ) :
    ∃ G : (S ∩ {x | A x = a} : Set E) ≃ₜ (T ∩ {y | B y = a} : Set V),
      G.IsFinitePL ∧ ∀ x, (G x : V) = F ⟨x, x.property.1⟩ := by
  have hcopy := hF
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, hJS⟩ := K.exists_finite_affineLevel_complex hK A a
  rw [hKS] at hJS
  have hmem (x : S) : (x : E) ∈ S ∩ {x | A x = a} ↔
      (F x : V) ∈ T ∩ {y | B y = a} := by
    simp only [mem_inter_iff, mem_ofPred_eq, x.property, (F x).property,
      true_and, hheight x]
  exact ⟨F.restrictSubsets inter_subset_left inter_subset_left hmem,
    hF.restrictSubsets inter_subset_left inter_subset_left hmem J hJ hJS,
    fun _ => rfl⟩

/-- A whole height-preserving finite PL map transports an
existing closed-band product chart to one normalized on the
actual target bottom section. This needs an actual source
chart and makes no regularity inference from level counts.
See Alexander p. 7 and M76 derivation 256. -/
theorem IsFinitePL.exists_regularSlab_transport (hF : F.IsFinitePL)
    (A : E →ᵃ[ℝ] ℝ) (B : V →ᵃ[ℝ] ℝ)
    (hheight : ∀ x : S, B (F x) = A x) {a b : ℝ} (hab : a < b)
    (C : ((S ∩ {x | A x = a}) ×ˢ Icc a b : Set (E × ℝ)) ≃ₜ
      (S ∩ {x | A x ∈ Icc a b} : Set E))
    (hC : C.IsFinitePL) (hCheight : ∀ p, A (C p) = (p : E × ℝ).2)
    (hCbase : ∀ (x : E) (hx : x ∈ S ∩ {x | A x = a}),
      (C ⟨(x, a), ⟨hx, ⟨le_rfl, hab.le⟩⟩⟩ : E) = x) :
    ∃ G : ((T ∩ {y | B y = a}) ×ˢ Icc a b : Set (V × ℝ)) ≃ₜ
        (T ∩ {y | B y ∈ Icc a b} : Set V), G.IsFinitePL ∧
      (∀ p, B (G p) = (p : V × ℝ).2) ∧
      ∀ (y : V) (hy : y ∈ T ∩ {y | B y = a}),
        (G ⟨(y, a), ⟨hy, ⟨le_rfl, hab.le⟩⟩⟩ : V) = y := by
  obtain ⟨D, hD, hDval, hDheight⟩ := hF.exists_affineBand_restriction A B hheight a b
  obtain ⟨d, hd, hdval⟩ := hF.exists_affineLevel_restriction A B hheight a
  have hinterval := isFinitePLBallPair_Icc hab
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ := hinterval
  have hid : (Homeomorph.refl (Icc a b)).IsFinitePL :=
    ⟨id, ⟨J, hJ, hJI, J.affineOnFaces_affine (ContinuousAffineMap.id ℝ ℝ)⟩,
      fun _ => rfl⟩
  let P := (Homeomorph.Set.prod (T ∩ {y | B y = a}) (Icc a b)).trans
    ((d.symm.prodCongr (Homeomorph.refl (Icc a b))).trans
      (Homeomorph.Set.prod (S ∩ {x | A x = a}) (Icc a b)).symm)
  let G := P.trans (C.trans D)
  refine ⟨G, (hd.symm.prod hid).trans (hC.trans hD), ?_, ?_⟩
  · intro p
    exact (hDheight (C (P p))).trans (hCheight (P p))
  · intro y hy
    let p : ((T ∩ {y | B y = a}) ×ˢ Icc a b : Set (V × ℝ)) :=
      ⟨(y, a), ⟨hy, ⟨le_rfl, hab.le⟩⟩⟩
    let x := d.symm ⟨y, hy⟩
    have hC0 : (C (P p) : E) = x := hCbase x x.property
    change (D (C (P p)) : V) = y
    calc
      (D (C (P p)) : V) = F ⟨C (P p), (C (P p)).property.1⟩ := hDval _
      _ = F ⟨x, x.property.1⟩ := congrArg (fun z : S => (F z : V)) (Subtype.ext hC0)
      _ = d x := (hdval x).symm
      _ = y := congrArg Subtype.val (d.apply_symm_apply ⟨y, hy⟩)

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.FinitePLHeightIntervalRestriction
section
/-!
# Exact restrictions of finite PL height interval charts

A chart parametrized by actual affine height restricts to the exact
carrier inside any smaller closed height interval. Its old pointwise
values are retained. See Alexander 1924, pp. 6--8 and derivation 268.
-/

set_option autoImplicit false

open Set

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict a finite PL height chart to a smaller closed interval,
retaining its original values. The smaller interval may be empty.
See Alexander pp. 6--8 and M76 derivation 268. -/
theorem IsFinitePL.exists_heightInterval_restriction
    {N : Set E} {a b α β : ℝ} {d : Icc a b ≃ₜ N} (hd : d.IsFinitePL)
    (A : E →ᵃ[ℝ] ℝ) (hheight : ∀ t, A (d t) = (t : ℝ))
    (hsub : Icc α β ⊆ Icc a b) :
    ∃ c : Icc α β ≃ₜ (N ∩ {x | A x ∈ Icc α β} : Set E),
      c.IsFinitePL ∧ (∀ t, A (c t) = (t : ℝ)) ∧
      ∀ t, (c t : E) = d ⟨t, hsub t.property⟩ := by
  obtain ⟨C, hC, hCval, hCA⟩ :=
    hd.exists_affineBand_restriction (AffineMap.id ℝ ℝ) A hheight α β
  have hsource : Icc a b ∩ {x | (AffineMap.id ℝ ℝ) x ∈ Icc α β} = Icc α β := by
    ext x
    change (x ∈ Icc a b ∧ x ∈ Icc α β) ↔ x ∈ Icc α β
    exact ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  let c := (Homeomorph.setCongr hsource.symm).trans (C.trans (Homeomorph.setCongr rfl))
  exact ⟨c, hC.setCongr hsource rfl, fun t => hCA ⟨t, hsource.symm.subset t.property⟩,
    fun t => hCval ⟨t, hsource.symm.subset t.property⟩⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTwoSideHeightBand
section
/-!
# Complete two-side height bands of simple polygons

Two actual zero points with both height signs give a uniform
closed polygon band covered by two disjoint finite PL height
charts. Zero-height polygon vertices are allowed. See Alexander
1924, pp. 6--8 and the compact-complement argument in derivation 268.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- The whole sufficiently small height band of a simple polygon
with exactly two two-sided zero points consists of two disjoint
finite PL height intervals. The original zero points and any
prescribed positive upper bound are retained. See Alexander
pp. 6--8 and M76 derivation 268. -/
theorem exists_two_side_height_band
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (A : E →ᵃ[ℝ] ℝ) {p q : E} (hpq : p ≠ q)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {p, q})
    (hsigns : ∀ x ∈ P.boundary ℝ, A x = 0 →
      x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}) ∧
      x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ l r : Set E,
      Disjoint l r ∧ P.boundary ℝ ∩ {x | A x ∈ Icc (-δ) δ} = l ∪ r ∧
      ∃ d₀ : Icc (-δ) δ ≃ₜ l, ∃ d₁ : Icc (-δ) δ ≃ₜ r,
        d₀.IsFinitePL ∧ d₁.IsFinitePL ∧
        (∀ t, A (d₀ t) = (t : ℝ)) ∧ (∀ t, A (d₁ t) = (t : ℝ)) ∧
        (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₀ ⟨0, hz⟩ : E) = p) ∧
        (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₁ ⟨0, hz⟩ : E) = q) := by
  have hp := hzero.symm.subset (mem_insert p {q})
  have hq := hzero.symm.subset (mem_insert_of_mem p (mem_singleton q))
  obtain ⟨ap, bp, hap, hbp, Np, hNp, dp, hdp, hdpA, hdp0, hplocal⟩ :=
    P.exists_local_height_chart_of_both_signs hP hinj A hp.1 hp.2
      (hsigns p hp.1 hp.2).1 (hsigns p hp.1 hp.2).2
  obtain ⟨aq, bq, haq, hbq, Nq, hNq, dq, hdq, hdqA, hdq0, hqlocal⟩ :=
    P.exists_local_height_chart_of_both_signs hP hinj A hq.1 hq.2
      (hsigns q hq.1 hq.2).1 (hsigns q hq.1 hq.2).2
  have hNpc : IsCompact Np := isCompact_iff_compactSpace.mpr dp.compactSpace
  have hNqc : IsCompact Nq := isCompact_iff_compactSpace.mpr dq.compactSpace
  have hunique {N : Set E} {a b : ℝ} (d : Icc a b ≃ₜ N)
      (hdA : ∀ t, A (d t) = (t : ℝ)) {z : E}
      (hz : (0 : ℝ) ∈ Icc a b) (hd0 : (d ⟨0, hz⟩ : E) = z)
      {x : E} (hx : x ∈ N) (hAx : A x = 0) : x = z := by
    have ht : (d.symm ⟨x, hx⟩ : ℝ) = 0 := by
      rw [← hdA, d.apply_symm_apply]
      exact hAx
    calc
      x = (d (d.symm ⟨x, hx⟩) : E) :=
        (congrArg Subtype.val (d.apply_symm_apply ⟨x, hx⟩)).symm
      _ = d ⟨0, hz⟩ := congrArg (fun t => (d t : E)) (Subtype.ext ht)
      _ = z := hd0
  let U : Set E := interior {x | x ∈ P.boundary ℝ → x ∈ Np ∪ Nq}
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr
    (hplocal.mono fun x hx hxP => Or.inl (hx.mp hxP))
  have hqU : q ∈ U := mem_interior_iff_mem_nhds.mpr
    (hqlocal.mono fun x hx hxP => Or.inr (hx.mp hxP))
  have hzeroU : P.boundary ℝ ∩ {x | A x = 0} ⊆ U := by
    rw [hzero]
    exact pair_subset hpU hqU
  obtain ⟨η, hη, hηband⟩ :=
    P.isCompact_boundary.exists_pos_abs_le_subset_of_zero_fiber
      isOpen_interior A.continuous_of_finiteDimensional.continuousOn hzeroU
  have hnozero : (Np ∩ Nq) ∩ {x | A x = 0} ⊆ (∅ : Set E) := by
    intro x hx
    have hxp := hunique dp hdpA ⟨hap.le, hbp.le⟩ (hdp0 _) hx.1.1 hx.2
    have hxq := hunique dq hdqA ⟨haq.le, hbq.le⟩ (hdq0 _) hx.1.2 hx.2
    exact (hpq (hxp.symm.trans hxq)).elim
  obtain ⟨θ, hθ, hθband⟩ :=
    (hNpc.inter_right hNqc.isClosed).exists_pos_abs_le_subset_of_zero_fiber
      isOpen_empty A.continuous_of_finiteDimensional.continuousOn hnozero
  let δ := min ε (min η (min θ (min (-ap) (min bp (min (-aq) bq))))) / 2
  have hm : 0 < min ε (min η (min θ (min (-ap) (min bp (min (-aq) bq))))) := by
    simp only [lt_min_iff, neg_pos]
    exact ⟨hε, hη, hθ, hap, hbp, haq, hbq⟩
  have hδ : 0 < δ := half_pos hm
  have hδm : δ < min ε (min η (min θ (min (-ap) (min bp (min (-aq) bq))))) :=
    half_lt_self hm
  simp only [lt_min_iff] at hδm
  obtain ⟨hδε, hδη, hδθ, hδap, hδbp, hδaq, hδbq⟩ := hδm
  have hsubp : Icc (-δ) δ ⊆ Icc ap bp := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsubq : Icc (-δ) δ ⊆ Icc aq bq := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let l := Np ∩ {x | A x ∈ Icc (-δ) δ}
  let r := Nq ∩ {x | A x ∈ Icc (-δ) δ}
  have hdisj : Disjoint l r := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hθband x ⟨hx.1, hy.1⟩ ((abs_le.mpr hx.2).trans hδθ.le)
  have hcover : P.boundary ℝ ∩ {x | A x ∈ Icc (-δ) δ} = l ∪ r := by
    apply Subset.antisymm
    · intro x hx
      have hxU := hηband x hx.1 ((abs_le.mpr hx.2).trans hδη.le)
      rcases interior_subset hxU hx.1 with hxp | hxq
      · exact Or.inl ⟨hxp, hx.2⟩
      · exact Or.inr ⟨hxq, hx.2⟩
    · rintro x (hx | hx)
      · exact ⟨hNp hx.1, hx.2⟩
      · exact ⟨hNq hx.1, hx.2⟩
  obtain ⟨d₀, hd₀, hd₀A, hd₀val⟩ := hdp.exists_heightInterval_restriction A hdpA hsubp
  obtain ⟨d₁, hd₁, hd₁A, hd₁val⟩ := hdq.exists_heightInterval_restriction A hdqA hsubq
  exact ⟨δ, hδ, hδε, l, r, hdisj, hcover, d₀, d₁, hd₀, hd₁, hd₀A, hd₁A,
    fun hz => (hd₀val ⟨0, hz⟩).trans (hdp0 _),
    fun hz => (hd₁val ⟨0, hz⟩).trans (hdq0 _)⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexAffineHeightSigns
section
/-!
# Affine height approaches in convex models

An open segment toward a strictly lower or higher point supplies
the corresponding height approach. Carrier homeomorphisms with
the exact height formula transport either sign separately.
See Alexander 1924, pp. 7--8 and M76 derivation 256.
-/

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine height on a convex carrier approaches any point
from below whenever the carrier has a lower point. No interior
or compactness hypothesis is required. See Alexander pp. 7--8
and M76 derivation 256. -/
theorem Convex.mem_closure_lower_affine_height
    {C : Set E} (hC : Convex ℝ C) (A : E →ᵃ[ℝ] ℝ)
    {x z : E} (hx : x ∈ C) (hz : z ∈ C) (hlt : A z < A x) :
    x ∈ closure (C ∩ {y | A y < A x}) := by
  apply closure_mono _ (segment_subset_closure_openSegment (right_mem_segment ℝ z x))
  intro y hy
  refine ⟨hC.openSegment_subset hz hx hy, ?_⟩
  have hAy : A y ∈ openSegment ℝ (A z) (A x) := by
    rw [← image_openSegment ℝ A z x]
    exact mem_image_of_mem A hy
  exact (openSegment_subset_Ioo hlt hAy).2

/-- An affine height on a convex carrier approaches any point
from above whenever the carrier has a higher point.
See Alexander pp. 7--8 and M76 derivation 256. -/
theorem Convex.mem_closure_upper_affine_height
    {C : Set E} (hC : Convex ℝ C) (A : E →ᵃ[ℝ] ℝ)
    {x z : E} (hx : x ∈ C) (hz : z ∈ C) (hlt : A x < A z) :
    x ∈ closure (C ∩ {y | A x < A y}) := by
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using
    hC.mem_closure_lower_affine_height (-A) hx hz (neg_lt_neg hlt)

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An exact carrier height equation transports the lower
height approach without an ambient extension of the map.
See Alexander pp. 7--8 and M76 derivation 256. -/
theorem mem_lower_height_closure_of_height_preserving
    {S : Set X} {T : Set Y} (H : S ≃ₜ T) (A : X → ℝ) (B : Y → ℝ)
    (hheight : ∀ y : S, B (H y) = A y) (x : S)
    (hlo : (x : X) ∈ closure (S ∩ {y | A y < A x})) :
    (H x : Y) ∈ closure (T ∩ {y | B y < B (H x)}) := by
  have hxlo : x ∈ closure ((Subtype.val : S → X) ⁻¹' {y | A y < A x}) := by
    rwa [closure_subtype, Subtype.image_preimage_val]
  have hcont : Continuous (fun y : S => (H y : Y)) :=
    continuous_subtype_val.comp H.continuous
  apply hcont.continuousWithinAt.mem_closure hxlo
  intro y hy
  refine ⟨(H y).property, ?_⟩
  change B (H y) < B (H x)
  rw [hheight y, hheight x]
  exact hy

/-- An exact carrier height equation transports the upper
height approach without an ambient extension of the map.
See Alexander pp. 7--8 and M76 derivation 256. -/
theorem mem_upper_height_closure_of_height_preserving
    {S : Set X} {T : Set Y} (H : S ≃ₜ T) (A : X → ℝ) (B : Y → ℝ)
    (hheight : ∀ y : S, B (H y) = A y) (x : S)
    (hhi : (x : X) ∈ closure (S ∩ {y | A x < A y})) :
    (H x : Y) ∈ closure (T ∩ {y | B (H x) < B y}) := by
  simpa only [neg_lt_neg_iff] using H.mem_lower_height_closure_of_height_preserving
    (fun y => -A y) (fun y => -B y) (fun y => congrArg Neg.neg (hheight y)) x
      (by simpa only [neg_lt_neg_iff] using hhi)

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcCrossings
section
/-!
# Actual signed links after protected branch repair

The same face-affine endpoint map preserves all old strict vertex signs.
Old two-sided zero limits then give two-sided limits at every new zero,
including retained zero vertices. Signed graph connectivity gives exactly
two new link zeros and actual finite PL height charts on both branches.
This is the protected-link construction in Dehn039, section 4. It does not
assert an ambient crossed chart or a selected-arc tube.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private theorem exists_positive_face_vertex
    (s : Finset E) (A : E →ᵃ[ℝ] ℝ) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hA : 0 < A x) :
    ∃ v ∈ s, 0 < A v := by
  by_contra h
  push Not at h
  have hbound : convexHull ℝ (s : Set E) ⊆ {y | A y ≤ 0} :=
    convexHull_min (fun v hv => h v hv) ((convex_Iic (0 : ℝ)).affine_preimage A)
  exact hA.not_ge (hbound hx)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem positive_image_preconnected
    (K : SimplicialComplex ℝ E) [DecidableEq E]
    {f : E → F} (hf : K.AffineOnFaces f)
    (B : F →ᵃ[ℝ] ℝ)
    (hG : (K.vertexAbstractComplex.edgeGraph.induce
      {v : K.vertices | 0 < B (f (v : E))}).Preconnected) :
    IsPreconnected ((f '' K.space) ∩ {y | 0 < B y}) := by
  classical
  let V := {v : K.vertices // 0 < B (f (v : E))}
  let G := K.vertexAbstractComplex.edgeGraph.induce
    {v : K.vertices | 0 < B (f (v : E))}
  let S := (f '' K.space) ∩ {y | 0 < B y}
  have hconv : Convex ℝ {y | 0 < B y} := (convex_Ioi (0 : ℝ)).affine_preimage B
  have hface {s : Finset E} (hs : s ∈ K.faces) :
      convexHull ℝ (f '' (s : Set E)) ⊆ f '' K.space := by
    rw [← hf.image_convexHull hs]
    exact image_mono (K.convexHull_subset_space hs)
  have hedge (u v : V) (h : G.Adj u v) : JoinedIn S (f u.val) (f v.val) := by
    have he : ({(u.val : E), (v.val : E)} : Finset E) ∈ K.faces := by
      have h' := h.2
      change ({u.val, v.val} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at h'
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using h'
    apply JoinedIn.of_segment_subset
    intro y hy
    refine ⟨hface he ?_, hconv.segment_subset u.property v.property hy⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton, image_pair,
      convexHull_pair] using hy
  have hwalk (u v : V) (p : G.Walk u v) : JoinedIn S (f u.val) (f v.val) := by
    induction p with
    | @nil u =>
      exact JoinedIn.refl
        (show f u.val ∈ S from
          ⟨mem_image_of_mem f (K.vertices_subset_space u.val.property), u.property⟩)
    | @cons u v w h p ih => exact (hedge u v h).trans ih
  have hanchor (y : F) (hy : y ∈ S) :
      ∃ v : V, JoinedIn S (f v.val) y := by
    obtain ⟨x, hx, rfl⟩ := hy.1
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs
    have hAx : 0 < (B.comp a.toAffineMap) x := by
      change 0 < B (a x)
      rw [← ha hxs]
      exact hy.2
    obtain ⟨v, hv, hvB⟩ := exists_positive_face_vertex s (B.comp a.toAffineMap) hxs hAx
    have hvf : 0 < B (f v) := by
      rw [ha (subset_convexHull ℝ _ hv)]
      exact hvB
    have hvK : v ∈ K.vertices := K.face_subset_vertices hs hv
    refine ⟨⟨⟨v, hvK⟩, hvf⟩, JoinedIn.of_segment_subset ?_⟩
    intro y hyseg
    refine ⟨hface hs ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_image_of_mem f hv))
      (hf.mapsTo_convexHull hs Subset.rfl hxs) hyseg),
      hconv.segment_subset hvf hy.2 hyseg⟩
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hux⟩ := hanchor x hx
    have hpath : IsPathConnected S := by
      refine ⟨x, hx, ?_⟩
      intro y hy
      obtain ⟨v, hvy⟩ := hanchor y hy
      obtain ⟨p⟩ := hG u v
      exact hux.symm.trans ((hwalk u v p).trans hvy)
    exact hpath.isConnected.isPreconnected
  · change IsPreconnected S
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem repaired_zero_positive_approach
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : K.AffineOnFaces f) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    (hacc : ∀ x ∈ K.space, A x = 0 → x ∈ closure (K.space ∩ {y | 0 < A y}))
    {x : E} (hx : x ∈ K.space) (hxB : B (f x) = 0) :
    f x ∈ closure ((f '' K.space) ∩ {y | 0 < B y}) := by
  classical
  have hzero (v : E) (hv : v ∈ K.vertices) (hvB : B (f v) = 0) : A v = 0 := by
    rcases lt_trichotomy (A v) 0 with hn | hz | hp
    · exact ((hneg v hv hn).ne hvB).elim
    · exact hz
    · exact ((hpos v hv hp).ne' hvB).elim
  have hpositive : ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      ∃ v ∈ s, 0 < B (f v) := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    by_cases hp : ∃ v ∈ s, 0 < B (f v)
    · exact ⟨s, hs, hxs, hp⟩
    have hnonpos (v : E) (hv : v ∈ s) : B (f v) ≤ 0 :=
      le_of_not_gt (fun h => hp ⟨v, hv, h⟩)
    obtain ⟨a, ha⟩ := hf s hs
    let C : E →ᵃ[ℝ] ℝ := (-B).comp a.toAffineMap
    have hC (v : E) (hv : v ∈ s) : 0 ≤ C v := by
      change 0 ≤ -B (a v)
      rw [← ha (subset_convexHull ℝ _ hv)]
      exact neg_nonneg.mpr (hnonpos v hv)
    have hxC : C x = 0 := by
      change -B (a x) = 0
      rw [← ha hxs, hxB, neg_zero]
    have hxs0 := s.mem_convexHull_zero_vertices C hC hxs hxC
    have hxA : A x = 0 := by
      have hverts : (s : Set E) ∩ {v | C v = 0} ⊆ {v | A v = 0} := by
        intro v hv
        apply hzero v (K.face_subset_vertices hs hv.1)
        have hvB : B (a v) = 0 := neg_eq_zero.mp hv.2
        rwa [← ha (subset_convexHull ℝ _ hv.1)] at hvB
      exact convexHull_min hverts ((convex_singleton (0 : ℝ)).affine_preimage A) hxs0
    let T : Set (Finset E) := {t | t ∈ K.faces ∧ ∃ v ∈ t, 0 < A v}
    let U : Set E := ⋃ t ∈ T, convexHull ℝ (t : Set E)
    have hT : T.Finite := hK.subset (fun _ ht => ht.1)
    have hU : IsClosed U := hT.isClosed_biUnion
      (fun t _ => t.finite_toSet.isCompact_convexHull ℝ |>.isClosed)
    have hcover : K.space ∩ {y | 0 < A y} ⊆ U := by
      intro y hy
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy.1
      exact mem_iUnion₂.mpr
        ⟨t, ⟨ht, exists_positive_face_vertex t A hyt hy.2⟩, hyt⟩
    have hxU := closure_minimal hcover hU (hacc x hx hxA)
    obtain ⟨t, ⟨ht, v, hv, hvA⟩, hxt⟩ := mem_iUnion₂.mp hxU
    exact ⟨t, ht, hxt, v, hv, hpos v (K.face_subset_vertices ht hv) hvA⟩
  obtain ⟨s, hs, hxs, v, hv, hvB⟩ := hpositive
  have hface : convexHull ℝ (f '' (s : Set E)) ⊆ f '' K.space := by
    rw [← hf.image_convexHull hs]
    exact image_mono (K.convexHull_subset_space hs)
  have hlimit := (convex_convexHull ℝ (f '' (s : Set E))).mem_closure_upper_affine_height
    B (hf.mapsTo_convexHull hs Subset.rfl hxs)
    (subset_convexHull ℝ _ (mem_image_of_mem f hv)) (by simpa only [hxB] using hvB)
  have h := closure_mono (inter_subset_inter_left _ hface) hlimit
  simpa only [hxB] using h

/-- A concrete face-affine repair of an actual crossed polygon link
constructs its two new zeros, both whole signed intervals, and the two
finite PL height charts. Retained zero vertices are allowed. The old
two-zero and strict-sign facts must come from the actual old crossed
germ; relative position alone does not supply them. See Dehn039, section 4. -/
theorem exists_repaired_crossed_link_bands
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPK : P.boundary ℝ = K.space)
    {f : E → F} (hf : K.AffineOnFaces f) (hfi : InjOn f K.space)
    (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    (hzero : (K.space ∩ {x | A x = 0}).ncard = 2)
    (hnegn : ∃ x ∈ K.space, A x < 0) (hposn : ∃ x ∈ K.space, 0 < A x) :
    ∃ (m : ℕ) (Q : Polygon F (m + 3)) (a b : F),
      Function.Injective Q ∧ Q.HasSimplicialEdges ∧ Q.boundary ℝ = f '' K.space ∧
      a ≠ b ∧ (Q.boundary ℝ ∩ {y | B y = 0}) = {a, b} ∧
      IsFinitePLBallPair ℝ (Q.boundary ℝ ∩ {y | B y ≤ 0}) {a, b} ∧
      IsFinitePLBallPair ℝ (Q.boundary ℝ ∩ {y | 0 ≤ B y}) {a, b} ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ l r : Set F,
        Disjoint l r ∧ Q.boundary ℝ ∩ {y | B y ∈ Icc (-δ) δ} = l ∪ r ∧
        ∃ d₀ : Icc (-δ) δ ≃ₜ l, ∃ d₁ : Icc (-δ) δ ≃ₜ r,
          d₀.IsFinitePL ∧ d₁.IsFinitePL ∧
          (∀ t, B (d₀ t) = (t : ℝ)) ∧ (∀ t, B (d₁ t) = (t : ℝ)) ∧
          (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₀ ⟨0, hz⟩ : F) = a) ∧
          (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₁ ⟨0, hz⟩ : F) = b) := by
  classical
  obtain ⟨hnold, hpold, hzold⟩ := P.strict_sign_data hP hPi A
    A.continuous_of_finiteDimensional.continuousOn
    (by simpa only [hPK] using hzero)
    (by simpa only [hPK] using hnegn) (by simpa only [hPK] using hposn)
  rw [hPK] at hnold hpold hzold
  have hpgraph := K.preconnected_positive_vertex_graph_of_sign_preservation
    hK A (fun x => B (f x)) hpold.isPreconnected hpos hneg
      (fun v hv hz => (hzold v (K.vertices_subset_space hv) hz).2)
  have hnverts (v : E) (hv : v ∈ K.vertices) (h : 0 < (-A) v) :
      0 < (-B) (f v) := neg_pos.mpr (hneg v hv (neg_pos.mp h))
  have hpverts (v : E) (hv : v ∈ K.vertices) (h : (-A) v < 0) :
      (-B) (f v) < 0 := neg_neg_of_pos (hpos v hv (neg_lt_zero.mp h))
  have hnacc : ∀ x ∈ K.space, (-A) x = 0 →
      x ∈ closure (K.space ∩ {y | 0 < (-A) y}) := by
    intro x hx h
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      (hzold x hx (neg_eq_zero.mp h)).1
  have hngraph := K.preconnected_positive_vertex_graph_of_sign_preservation
    hK (-A) (fun x => (-B) (f x))
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hnold.isPreconnected)
      hnverts hpverts (fun v hv hz => hnacc v (K.vertices_subset_space hv) hz)
  have hpnew := positive_image_preconnected K hf B hpgraph
  have hnnew : IsPreconnected ((f '' K.space) ∩ {y | B y < 0}) := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      positive_image_preconnected K hf (-B) hngraph
  have hznew : ∀ y ∈ f '' K.space, B y = 0 →
      y ∈ closure ((f '' K.space) ∩ {z | B z < 0}) ∧
        y ∈ closure ((f '' K.space) ∩ {z | 0 < B z}) := by
    rintro _ ⟨x, hx, rfl⟩ hxB
    refine ⟨?_, repaired_zero_positive_approach K hK hf A B hpos hneg
      (fun z hz h => (hzold z hz h).2) hx hxB⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      repaired_zero_positive_approach K hK hf (-A) (-B) hnverts hpverts hnacc hx
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hxB)
  have hnewpos (C : E →ᵃ[ℝ] ℝ) (D : F →ᵃ[ℝ] ℝ)
      (hCD : ∀ v ∈ K.vertices, 0 < C v → 0 < D (f v))
      (hne : ∃ x ∈ K.space, 0 < C x) : ∃ y ∈ f '' K.space, 0 < D y := by
    obtain ⟨x, hx, hCx⟩ := hne
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨v, hv, hvC⟩ := exists_positive_face_vertex s C hxs hCx
    have hvK := K.face_subset_vertices hs hv
    exact ⟨f v, mem_image_of_mem f (K.vertices_subset_space hvK), hCD v hvK hvC⟩
  have hpnewn := hnewpos A B hpos hposn
  have hnnewn : ∃ y ∈ f '' K.space, B y < 0 := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      hnewpos (-A) (-B) hnverts
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hnegn)
  obtain ⟨m, Q, hQi, hQ, hQimage⟩ := P.exists_polygon_finitePL_image hP hPi
    (hf.finitePiecewiseAffineOn hK) hPK.subset (hfi.mono hPK.subset)
  have hQK : Q.boundary ℝ = f '' K.space := by simpa only [hPK] using hQimage
  have hzQ : (Q.boundary ℝ ∩ {y | B y = 0}).ncard = 2 := by
    apply Q.ncard_zero_eq_two_of_preconnected_signs hQ hQi B
      B.continuous_of_finiteDimensional.continuousOn
    · simpa only [hQK] using hnnew
    · simpa only [hQK] using hpnew
    · simpa only [hQK] using hznew
    · simpa only [hQK] using hnnewn
    · simpa only [hQK] using hpnewn
  obtain ⟨a, b, hab, hzeros⟩ := ncard_eq_two.mp hzQ
  obtain ⟨hminus, hplus⟩ := Q.isFinitePLBallPair_signed_halves hQ hQi B
    B.continuous_of_finiteDimensional.continuousOn hab hzeros
    (by simpa only [hQK] using hnnewn) (by simpa only [hQK] using hpnewn)
  refine ⟨m, Q, a, b, hQi, hQ, hQK, hab, hzeros, hminus, hplus, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδε, l, r, hdisj, hband, d₀, d₁, hd₀, hd₁, h₀, h₁, hzero₀, hzero₁⟩ :=
    Q.exists_two_side_height_band hQ hQi B hab hzeros
      (fun y hy hz => by
        have h := hznew y (hQK.subset hy) hz
        simpa only [hQK] using And.intro h.2 h.1) hε
  exact ⟨δ, hδ, hδε, l, r, hdisj, hband, d₀, d₁, hd₀, hd₁, h₀, h₁, hzero₀, hzero₁⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ClosedStarAlignedBall
section
/-!
# One actual vertex ball retaining all aligned sides

The same link rescaling and conical extension identify a full interior
star with a small convex body while retaining every originally aligned
linear plane and its closed sides. See Cairns 1940, pp.801--802,
Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- A full interior star has one actual convex ball chart preserving
all aligned planes and sides at once, as well as the entire original
link. The convex body's finite halfspace presentation is retained for
the marked half-ball restrictions. See derivation351. -/
theorem exists_finitePL_closedStar_chart_preserving_halfspaces
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (H : (K.closedStar 0).space ≃ₜ C),
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧ H.IsFinitePL ∧
      (∀ x : (K.closedStar 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ A : E →ₗ[ℝ] ℝ, (K.link 0).RespectsAffineHyperplane A.toAffineMap →
        ∀ x : (K.closedStar 0).space,
          (A (H x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (H x : E) ↔ 0 ≤ A (x : E)) := by
  obtain ⟨C, L, _, hC, hcv, hC0, hCU, hdisj, hlocal, hL, hrep, _, _⟩ :=
    K.exists_small_closedStar_halfspace_neighborhood hK hz isOpen_interior hint c
  have hwhole : (K.closedStar 0).space ∩ frontier C = frontier C := by
    apply inter_eq_right.mpr
    intro x hx
    have hxC := hC.isClosed.frontier_subset hx
    exact (hlocal.subset ⟨interior_subset (hCU hxC), hxC⟩).1
  obtain ⟨e, he, heA⟩ := K.exists_finitePL_link_convex_frontier_chart_preserving_halfspaces
    hK hC hcv hC0 hdisj L hL hrep
  let d := e.trans (Homeomorph.setCongr hwhole)
  have hd : d.IsFinitePL := he.setCongr rfl hwhole
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
    ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
  have hne : (K.link 0).space.Nonempty := ⟨d.symm ⟨x, hx⟩, (d.symm ⟨x, hx⟩).property⟩
  obtain ⟨g, H, hH, hHg, hg0, hbase, hray⟩ :=
    hd.exists_closedStar_extension_radial K hK hz hne hC hcv hC0
  have hsub := space_subset_of_le (K.link_le_closedStar 0)
  have hkeep (y : (K.link 0).space) :
      H ⟨y, hsub y.property⟩ = ⟨d y, hC.isClosed.frontier_subset (d y).property⟩ := by
    apply Subtype.ext
    exact (hHg ⟨y, hsub y.property⟩).trans (hbase y)
  refine ⟨C, L, H, hC, hcv, hC0, hL, hrep, hH,
    H.mem_subset_iff_of_extension d hsub hC.isClosed.frontier_subset hkeep, ?_⟩
  intro A hA y
  by_cases hy0 : (y : E) = 0
  · have hHy : (H y : E) = 0 := (hHg y).trans (by rw [hy0, hg0])
    constructor <;> rw [hHy, hy0]
  · obtain ⟨z, hzlink, r, hr, hyr⟩ := exists_linkPoint_smul y.property hy0
    have hval : (H y : E) = r • (d ⟨z, hzlink⟩ : E) := by
      rw [hHg y, hyr]
      exact hray ⟨z, hzlink⟩ r ⟨hr.1.le, hr.2⟩
    have hmarks := heA A hA ⟨z, hzlink⟩
    change (A (d ⟨z, hzlink⟩ : E) = 0 ↔ A z = 0) ∧
      (0 ≤ A (d ⟨z, hzlink⟩ : E) ↔ 0 ≤ A z) at hmarks
    rw [hval, hyr, map_smul, map_smul]
    simpa only [smul_eq_mul, mul_eq_zero, hr.1.ne', false_or,
      mul_nonneg_iff_of_pos_left hr.1] using hmarks

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.AlignedStarHalfBalls
section
/-!
# Actual marked half-balls in an aligned vertex star

Restrict one actual star chart by its aligned homogeneous halfspaces.
The target is a compact convex polyhedron, and its entire frontier
pulls back to the original link faces and active cut planes.
See Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]

/-- Closed aligned sides of an actual interior star form a finite
PL ball whenever they have a common strict direction. Its full rim
is the original link contact together with every active cut plane.
One or two cuts give the actual vertex half-balls used in351. -/
theorem isFinitePLBallPair_closedStar_inter_halfspaces
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) (A : κ → E →ₗ[ℝ] ℝ)
    (hA : ∀ j, (K.link 0).RespectsAffineHyperplane (A j).toAffineMap)
    (hpositive : ∃ v : E, ∀ j, 0 < A j v) :
    IsFinitePLBallPair E
      ((K.closedStar 0).space ∩ {x | ∀ j, 0 ≤ A j x})
      {x | x ∈ (K.closedStar 0).space ∧ (∀ j, 0 ≤ A j x) ∧
        (x ∈ (K.link 0).space ∨ ∃ j, A j x = 0)} := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨C, _, H, hC, hcv, hC0, _, _, hH, hboundary, hmarks⟩ :=
    K.exists_finitePL_closedStar_chart_preserving_halfspaces hK hz hint c
  obtain ⟨v, hv⟩ := hpositive
  have hnonzero (j : κ) : A j ≠ 0 := by
    intro he
    have h := hv j
    rw [he, LinearMap.zero_apply] at h
    exact lt_irrefl _ h
  let Q : Set E := {x | ∀ j, 0 ≤ A j x}
  have hQclosed : IsClosed Q := by
    change IsClosed {x | ∀ j, 0 ≤ A j x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_const (A j).continuous_of_finiteDimensional
  have hQcv : Convex ℝ Q := by
    change Convex ℝ {x | ∀ j, 0 ≤ A j x}
    simp only [ofPred_forall]
    exact convex_iInter fun j => (convex_Ici (0 : ℝ)).linear_preimage (A j)
  have hQint : interior Q = {x | ∀ j, 0 < A j x} := by
    have h := interior_finite_affine_halfspaces
      (fun j => -(A j).toAffineMap) (fun j => by simpa using hnonzero j)
    simpa only [Q, AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
      neg_nonpos, neg_lt_zero] using h
  let T := C ∩ Q
  have hT : IsCompact T := hC.inter_right hQclosed
  have hTint : interior T = interior C ∩ {x | ∀ j, 0 < A j x} := by
    change interior (C ∩ Q) = _
    rw [interior_inter, hQint]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC0
  let r := ε / (‖v‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrv : r * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hwC : r • v ∈ interior C := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact hrv
  have hne : (interior T).Nonempty := by
    refine ⟨r • v, hTint.symm.subset ⟨hwC, ?_⟩⟩
    intro j
    simpa only [map_smul, smul_eq_mul] using mul_pos hr (hv j)
  obtain ⟨g, ⟨J, hJ, hJC, hg⟩, hginv⟩ := hH.symm
  have hgfull : FinitePiecewiseAffineOn g C := ⟨J, hJ, hJC, hg⟩
  let F : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun j => -(A j).toAffineMap)
  have hF : {x | ∀ f ∈ F, f x ≤ 0} = Q := by
    ext x
    simp only [F, Q, mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_neg, Pi.neg_apply,
      LinearMap.coe_toAffineMap, neg_nonpos]
  obtain ⟨R, hR, hRs⟩ := J.exists_finite_triangulation_inter_halfspaces hJ F
  have hRT : R.space = T := by simpa only [hJC, hF] using hRs
  have hTball : IsFinitePLBallPair E T (frontier T) :=
    isFinitePLBallPair_of_compact_convex hT (hcv.inter hQcv) hne R hR hRT
  have hgin (x : E) (hx : x ∈ C) : g x ∈ (K.closedStar 0).space := by
    rw [← hginv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have hforward (x : E) (hx : x ∈ C) : (H ⟨g x, hgin x hx⟩ : E) = x := by
    have he : (⟨g x, hgin x hx⟩ : (K.closedStar 0).space) = H.symm ⟨x, hx⟩ :=
      Subtype.ext (hginv ⟨x, hx⟩).symm
    rw [he, H.apply_symm_apply]
  have hback (y : (K.closedStar 0).space) : g (H y) = y := by
    rw [← hginv (H y), H.symm_apply_apply]
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hginv] using hxy
    exact congrArg Subtype.val (H.symm.injective he)
  have hsource : g '' T = (K.closedStar 0).space ∩ Q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hgin x hx.1, ?_⟩
      intro j
      have h := (hmarks (A j) (hA j) ⟨g x, hgin x hx.1⟩).2
      rw [hforward x hx.1] at h
      exact h.mp (hx.2 j)
    · intro hy
      refine ⟨H ⟨y, hy.1⟩, ⟨(H ⟨y, hy.1⟩).property, ?_⟩, hback ⟨y, hy.1⟩⟩
      intro j
      exact ((hmarks (A j) (hA j) ⟨y, hy.1⟩).2).mpr (hy.2 j)
  have hfront (x : E) : x ∈ frontier T ↔
      x ∈ T ∧ (x ∈ frontier C ∨ ∃ j, A j x = 0) := by
    rw [frontier, hT.isClosed.closure_eq, hTint]
    change (x ∈ T ∧ ¬(x ∈ interior C ∧ ∀ j, 0 < A j x)) ↔ _
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_cases hi : x ∈ interior C
      · right
        obtain ⟨j, hj⟩ := not_forall.mp (fun h => hn ⟨hi, h⟩)
        exact ⟨j, le_antisymm (not_lt.mp hj) (hx.2 j)⟩
      · left
        rw [frontier, hC.isClosed.closure_eq]
        exact ⟨hx.1, hi⟩
    · rintro ⟨hx, hb | ⟨j, hj⟩⟩
      · exact ⟨hx, fun hi => hb.2 hi.1⟩
      · refine ⟨hx, fun hi => ?_⟩
        have h := hi.2 j
        rw [hj] at h
        exact lt_irrefl _ h
  have hrim : g '' frontier T =
      {x | x ∈ (K.closedStar 0).space ∧ (∀ j, 0 ≤ A j x) ∧
        (x ∈ (K.link 0).space ∨ ∃ j, A j x = 0)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxT, hxmark⟩ := (hfront x).mp hx
      have hy := hsource.subset (mem_image_of_mem g hxT)
      refine ⟨hy.1, hy.2, ?_⟩
      rcases hxmark with hxC | ⟨j, hj⟩
      · left
        apply (hboundary ⟨g x, hgin x hxT.1⟩).mpr
        rwa [hforward x hxT.1]
      · right
        refine ⟨j, ?_⟩
        have h := (hmarks (A j) (hA j) ⟨g x, hgin x hxT.1⟩).1
        rw [hforward x hxT.1] at h
        exact h.mp hj
    · rintro ⟨hyS, hyQ, hyb⟩
      let z : (K.closedStar 0).space := ⟨y, hyS⟩
      refine ⟨H z, (hfront _).mpr ⟨⟨(H z).property, ?_⟩, ?_⟩, hback z⟩
      · intro j
        exact ((hmarks (A j) (hA j) z).2).mpr (hyQ j)
      · rcases hyb with hyb | ⟨j, hj⟩
        · exact Or.inl ((hboundary z).mp hyb)
        · exact Or.inr ⟨j, ((hmarks (A j) (hA j) z).1).mpr hj⟩
  have hresult := hTball.image_of_subset hgfull (show T ⊆ C from inter_subset_left) hginj
  simpa only [hsource, hrim] using hresult

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.ClosedStarHalfspaceCuts
section
/-!
# Actual vertex half-balls with alignment constructed internally

Subdivide the original radial link along the finitely many cutting
planes and cone it back. Both the whole star and its original rim
remain unchanged. The aligned chart then recognizes their literal
halfspace intersections. See Hudson 1969, pp.12--19, 58--63 and
M76 derivation351.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]

/-- Finite homogeneous cuts of an actual interior vertex star are
PL balls with their full link-and-cut rims. The plane alignment is
constructed on the original link, so the caller supplies only the
actual finite star and a common strict direction. See derivation351. -/
theorem isFinitePLBallPair_closedStar_halfspace_cuts
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) (A : κ → E →ₗ[ℝ] ℝ)
    (hpositive : ∃ v : E, ∀ j, 0 < A j v) :
    IsFinitePLBallPair E
      ((K.closedStar 0).space ∩ {x | ∀ j, 0 ≤ A j x})
      {x | x ∈ (K.closedStar 0).space ∧ (∀ j, 0 ≤ A j x) ∧
        (x ∈ (K.link 0).space ∨ ∃ j, A j x = 0)} := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let L := K.link 0
  have hL : L.faces.Finite := finite_link_faces hK 0
  let N := hL.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hL.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  let F : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun j => (A j).toAffineMap)
  obtain ⟨R, hR, hRL, _, hRA⟩ :=
    L.exists_subdivision_respectsAffineHyperplanes hL hN F
  have hlin := hRL.linearIndependent_faces
    (fun _ hs => linearIndependent_of_mem_link_zero hs)
  have hrad : InjOn (NormedSpace.normalize : E → E) R.space :=
    K.injOn_normalize_link.mono hRL.space_eq.subset
  let J := R.coneAtZero hlin hrad
  have hJ : J.faces.Finite := finite_coneAtZero_faces hR hlin hrad
  have hJstar : J.closedStar 0 = J := R.closedStar_coneAtZero hlin hrad
  have hJlink : (J.link 0).space = (K.link 0).space := by
    rw [show J.link 0 = R from R.link_coneAtZero hlin hrad]
    exact hRL.space_eq
  have hstarint : (0 : E) ∈ interior (K.closedStar 0).space := by
    obtain ⟨ε, hε, hsub⟩ := K.exists_ball_inter_space_subset_closedStar hK hz
    have hV : interior K.space ∩ ball (0 : E) ε ⊆ (K.closedStar 0).space :=
      fun _ hx => hsub ⟨interior_subset hx.1, hx.2⟩
    exact interior_maximal hV (isOpen_interior.inter isOpen_ball)
      ⟨hint, mem_ball_self hε⟩
  have hne : L.space.Nonempty := by
    obtain ⟨C, _, H, hC, _, hC0, _, _, _, hboundary, _⟩ :=
      K.exists_finitePL_closedStar_chart_preserving_halfspaces hK hz hint c
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
      ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
    exact ⟨H.symm ⟨x, hC.isClosed.frontier_subset hx⟩,
      (hboundary _).mpr (by simpa only [H.apply_symm_apply] using hx)⟩
  have hJs : J.space = (K.closedStar 0).space := by
    rw [R.coneAtZero_space_eq_convexJoin hlin hrad (hRL.space_eq.symm ▸ hne),
      hRL.space_eq, ← coneAtZero_link_eq_closedStar K hz]
    exact ((K.link 0).coneAtZero_space_eq_convexJoin
      (fun _ hs => linearIndependent_of_mem_link_zero hs) K.injOn_normalize_link hne).symm
  have hzJ : (0 : E) ∈ J.vertices := zero_mem_coneAtZero_vertices hlin hrad
  have hJA (j : κ) : (J.link 0).RespectsAffineHyperplane (A j).toAffineMap := by
    rw [show J.link 0 = R from R.link_coneAtZero hlin hrad]
    exact hRA _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hresult := J.isFinitePLBallPair_closedStar_inter_halfspaces
    hJ hzJ (hJs.symm ▸ hstarint) c A hJA hpositive
  simpa only [hJstar, hJs, hJlink] using hresult

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.ClosedStarMarkedCutCharts
section
/-!
# One vertex chart for the actual finite cut family

Align the original radial link and cone it back without changing
either carrier. Retain the actual convex chart, its entire boundary,
and all chosen cut planes and sides for the relative block extension.
See Hudson 1969, pp.12--19, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]

/-- One finite PL chart of the original full star retains all cuts in
a finite family, with alignment constructed internally. Its full rim
is the original link. See Hudson pp.58--63 and derivation351. -/
theorem exists_finitePL_closedStar_chart_preserving_cut_family
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) (A : κ → E →ₗ[ℝ] ℝ) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (H : (K.closedStar 0).space ≃ₜ C),
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧ H.IsFinitePL ∧
      (∀ x : (K.closedStar 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ j (x : (K.closedStar 0).space),
        (A j (H x : E) = 0 ↔ A j (x : E) = 0) ∧
        (0 ≤ A j (H x : E) ↔ 0 ≤ A j (x : E)) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let L := K.link 0
  have hL : L.faces.Finite := finite_link_faces hK 0
  let n := hL.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hL.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  let F : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun j => (A j).toAffineMap)
  obtain ⟨R, hR, hRL, _, hRA⟩ :=
    L.exists_subdivision_respectsAffineHyperplanes hL hn F
  have hlin := hRL.linearIndependent_faces
    (fun _ hs => linearIndependent_of_mem_link_zero hs)
  have hrad : InjOn (NormedSpace.normalize : E → E) R.space :=
    K.injOn_normalize_link.mono hRL.space_eq.subset
  let J := R.coneAtZero hlin hrad
  have hJ : J.faces.Finite := finite_coneAtZero_faces hR hlin hrad
  have hJstar : J.closedStar 0 = J := R.closedStar_coneAtZero hlin hrad
  have hJlink : (J.link 0).space = (K.link 0).space := by
    rw [show J.link 0 = R from R.link_coneAtZero hlin hrad]
    exact hRL.space_eq
  have hstarint : (0 : E) ∈ interior (K.closedStar 0).space := by
    obtain ⟨ε, hε, hsub⟩ := K.exists_ball_inter_space_subset_closedStar hK hz
    have hV : interior K.space ∩ ball (0 : E) ε ⊆ (K.closedStar 0).space :=
      fun _ hx => hsub ⟨interior_subset hx.1, hx.2⟩
    exact interior_maximal hV (isOpen_interior.inter isOpen_ball)
      ⟨hint, mem_ball_self hε⟩
  have hne : L.space.Nonempty := by
    obtain ⟨C, _, H, hC, _, hC0, _, _, _, hboundary, _⟩ :=
      K.exists_finitePL_closedStar_chart_preserving_halfspaces hK hz hint c
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
      ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
    exact ⟨H.symm ⟨x, hC.isClosed.frontier_subset hx⟩,
      (hboundary _).mpr (by simpa only [H.apply_symm_apply] using hx)⟩
  have hJs : J.space = (K.closedStar 0).space := by
    rw [R.coneAtZero_space_eq_convexJoin hlin hrad (hRL.space_eq.symm ▸ hne),
      hRL.space_eq, ← coneAtZero_link_eq_closedStar K hz]
    exact ((K.link 0).coneAtZero_space_eq_convexJoin
      (fun _ hs => linearIndependent_of_mem_link_zero hs) K.injOn_normalize_link hne).symm
  have hzJ : (0 : E) ∈ J.vertices := zero_mem_coneAtZero_vertices hlin hrad
  have hJA (j : κ) : (J.link 0).RespectsAffineHyperplane (A j).toAffineMap := by
    rw [show J.link 0 = R from R.link_coneAtZero hlin hrad]
    exact hRA _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  obtain ⟨C, B, H, hC, hcv, hC0, hB, hrep, hH, hboundary, hmarks⟩ :=
    J.exists_finitePL_closedStar_chart_preserving_halfspaces
      hJ hzJ (hJs.symm ▸ hstarint) c
  have hsource : (J.closedStar 0).space = (K.closedStar 0).space := by
    rw [hJstar, hJs]
  let e := (Homeomorph.setCongr hsource.symm).trans H
  refine ⟨C, B, e, hC, hcv, hC0, hB, hrep, hH.setCongr hsource rfl, ?_, ?_⟩
  · intro x
    have h := hboundary ⟨x, hsource.symm.subset x.property⟩
    change ((x : E) ∈ (K.link 0).space) ↔
      (H ⟨x, hsource.symm.subset x.property⟩ : E) ∈ frontier C
    simpa only [hJlink] using h
  · intro j x
    exact hmarks (A j) (hJA j) ⟨x, hsource.symm.subset x.property⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CoordinateFourRegionIncidence
section
/-!
# Literal coordinate graph and four-region incidence

Weak signs in two coordinates give four closed regions and
four axis arcs. Total order proves coverage; opposite signs
give the exact graph contacts and pairwise intersections.
These fixed predicates retain the target labels used by the
prescribed patch gluing. See Alexander 1924, pp. 6--8 and
M76 derivation 286s.
-/

set_option autoImplicit false

open Set

namespace CoordinateFourRegions

/-- A true label selects the nonpositive side and a false
label selects the nonnegative side. See derivation 286s. -/
def weakSign (i : Bool) (r : ℝ) : Prop := if i then r ≤ 0 else 0 ≤ r

/-- The false-first arcs lie in the height plane; the
true-first arcs lie in the transverse plane. The second
label retains the other coordinate's weak sign.
See Alexander pp. 6--8 and derivation 286s. -/
def arc (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) : Set ((ℝ × ℝ) × ℝ) :=
  F ∩ {x | if i.1 then x.2 = 0 ∧ weakSign i.2 x.1.1
    else x.1.1 = 0 ∧ weakSign i.2 x.2}

/-- A region retains the chosen height and transverse
weak signs on the whole original carrier. See derivation 286s. -/
def region (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) : Set ((ℝ × ℝ) × ℝ) :=
  F ∩ {x | weakSign i.1 x.1.1 ∧ weakSign i.2 x.2}

/-- The complete original graph is the union of the two
coordinate-plane sections of the carrier. See derivation 286s. -/
def graph (F : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  F ∩ ({x | x.1.1 = 0} ∪ {x | x.2 = 0})

private theorem weakSign_zero (i : Bool) : weakSign i 0 := by
  cases i <;> exact le_rfl

private theorem zero_of_different_signs {i j : Bool} (hij : i ≠ j) {r : ℝ}
    (hi : weakSign i r) (hj : weakSign j r) : r = 0 := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact le_antisymm hj hi
  · exact le_antisymm hi hj
  · exact (hij rfl).elim

private theorem axis_subset_arc (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) :
    F ∩ {x | x.1.1 = 0 ∧ x.2 = 0} ⊆ arc F i := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases i with ⟨i, j⟩
  cases i
  · exact ⟨hx.2.1, hx.2.2 ▸ weakSign_zero j⟩
  · exact ⟨hx.2.2, hx.2.1 ▸ weakSign_zero j⟩

/-- Every two distinct original coordinate arcs meet exactly
on the common coordinate axis, including every actual axis
point of the carrier. See Alexander pp. 6--8 and derivation 286s. -/
theorem arc_inter_of_ne (F : Set ((ℝ × ℝ) × ℝ)) {i j : Bool × Bool}
    (hij : i ≠ j) : arc F i ∩ arc F j = F ∩ {x | x.1.1 = 0 ∧ x.2 = 0} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    refine ⟨hx.1, ?_⟩
    rcases i with ⟨i₀, i₁⟩
    rcases j with ⟨j₀, j₁⟩
    cases i₀ <;> cases j₀
    · have hside : i₁ ≠ j₁ := fun h => hij (Prod.ext rfl h)
      exact ⟨hx.2.1, zero_of_different_signs hside hx.2.2 hy.2.2⟩
    · exact ⟨hx.2.1, hy.2.1⟩
    · exact ⟨hy.2.1, hx.2.1⟩
    · have hside : i₁ ≠ j₁ := fun h => hij (Prod.ext rfl h)
      exact ⟨zero_of_different_signs hside hx.2.2 hy.2.2, hx.2.1⟩
  · exact fun x hx => ⟨axis_subset_arc F i hx, axis_subset_arc F j hx⟩

/-- The whole graph contact of each literal region is its
complete two-arc rim. See Alexander pp. 6--8 and derivation 286s. -/
theorem region_inter_graph (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) :
    region F i ∩ graph F = arc F (false, i.2) ∪ arc F (true, i.1) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    rcases hy.2 with hheight | hsurface
    · exact Or.inl ⟨hx.1, hheight, hx.2.2⟩
    · exact Or.inr ⟨hx.1, hsurface, hx.2.1⟩
  · rintro x (hx | hx)
    · exact ⟨⟨hx.1, hx.2.1 ▸ weakSign_zero i.1, hx.2.2⟩,
        hx.1, Or.inl hx.2.1⟩
    · exact ⟨⟨hx.1, hx.2.2, hx.2.1 ▸ weakSign_zero i.2⟩,
        hx.1, Or.inr hx.2.1⟩

/-- Any two distinct coordinate regions meet only on their
complete stated rims. See Alexander pp. 6--8 and derivation 286s. -/
theorem region_contacts (F : Set ((ℝ × ℝ) × ℝ)) :
    Pairwise (fun i j => region F i ∩ region F j ⊆
      arc F (false, i.2) ∪ arc F (true, i.1)) := by
  intro i j hij x hx
  by_cases hheight : i.1 = j.1
  · have hsurface : i.2 ≠ j.2 := fun h => hij (Prod.ext hheight h)
    exact Or.inr ⟨hx.1.1,
      zero_of_different_signs hsurface hx.1.2.2 hx.2.2.2, hx.1.2.1⟩
  · exact Or.inl ⟨hx.1.1,
      zero_of_different_signs hheight hx.1.2.1 hx.2.2.1, hx.1.2.2⟩

/-- The four actual coordinate regions cover the complete
original carrier. See Alexander pp. 6--8 and derivation 286s. -/
theorem iUnion_region (F : Set ((ℝ × ℝ) × ℝ)) : (⋃ i, region F i) = F := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact hxi.1
  · intro x hx
    rcases le_total 0 x.1.1 with ht | ht <;> rcases le_total 0 x.2 with hz | hz
    · exact mem_iUnion.mpr ⟨(false, false), hx, ht, hz⟩
    · exact mem_iUnion.mpr ⟨(false, true), hx, ht, hz⟩
    · exact mem_iUnion.mpr ⟨(true, false), hx, ht, hz⟩
    · exact mem_iUnion.mpr ⟨(true, true), hx, ht, hz⟩

/-- The four full coordinate arcs cover exactly the original
graph. See Alexander pp. 6--8 and derivation 286s. -/
theorem iUnion_arc (F : Set ((ℝ × ℝ) × ℝ)) : (⋃ i, arc F i) = graph F := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨⟨i, j⟩, hxi⟩ := mem_iUnion.mp hx
    refine ⟨hxi.1, ?_⟩
    cases i
    · exact Or.inl hxi.2.1
    · exact Or.inr hxi.2.1
  · rintro x ⟨hx, hzero⟩
    rcases hzero with ht | hz
    · rcases le_total 0 x.2 with h | h
      · exact mem_iUnion.mpr ⟨(false, false), hx, ht, h⟩
      · exact mem_iUnion.mpr ⟨(false, true), hx, ht, h⟩
    · rcases le_total 0 x.1.1 with h | h
      · exact mem_iUnion.mpr ⟨(true, false), hx, hz, h⟩
      · exact mem_iUnion.mpr ⟨(true, true), hx, hz, h⟩

/-- The two arcs of each kind cover its complete original
coordinate-plane section. See derivation 286s. -/
theorem arc_kind_union (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool) :
    arc F (i, false) ∪ arc F (i, true) =
      F ∩ {x | if i then x.2 = 0 else x.1.1 = 0} := by
  cases i
  · ext x
    change ((x ∈ F ∧ x.1.1 = 0 ∧ 0 ≤ x.2) ∨ (x ∈ F ∧ x.1.1 = 0 ∧ x.2 ≤ 0)) ↔
      (x ∈ F ∧ x.1.1 = 0)
    constructor
    · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
    · intro hx
      exact (le_total 0 x.2).elim
        (fun h => Or.inl ⟨hx.1, hx.2, h⟩) (fun h => Or.inr ⟨hx.1, hx.2, h⟩)
  · ext x
    change ((x ∈ F ∧ x.2 = 0 ∧ 0 ≤ x.1.1) ∨ (x ∈ F ∧ x.2 = 0 ∧ x.1.1 ≤ 0)) ↔
      (x ∈ F ∧ x.2 = 0)
    constructor
    · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
    · intro hx
      exact (le_total 0 x.1.1).elim
        (fun h => Or.inl ⟨hx.1, hx.2, h⟩) (fun h => Or.inr ⟨hx.1, hx.2, h⟩)

/-- Union over the transverse labels retains the complete
chosen height side of the original carrier. See derivation 286s. -/
theorem region_height_union (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool) :
    region F (i, false) ∪ region F (i, true) = F ∩ {x | weakSign i x.1.1} := by
  ext x
  change ((x ∈ F ∧ weakSign i x.1.1 ∧ 0 ≤ x.2) ∨
    (x ∈ F ∧ weakSign i x.1.1 ∧ x.2 ≤ 0)) ↔ (x ∈ F ∧ weakSign i x.1.1)
  constructor
  · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  · intro hx
    exact (le_total 0 x.2).elim
      (fun h => Or.inl ⟨hx.1, hx.2, h⟩) (fun h => Or.inr ⟨hx.1, hx.2, h⟩)

/-- Union over the height labels retains the complete chosen
transverse side of the original carrier. See derivation 286s. -/
theorem region_transverse_union (F : Set ((ℝ × ℝ) × ℝ)) (j : Bool) :
    region F (false, j) ∪ region F (true, j) = F ∩ {x | weakSign j x.2} := by
  ext x
  change ((x ∈ F ∧ 0 ≤ x.1.1 ∧ weakSign j x.2) ∨
    (x ∈ F ∧ x.1.1 ≤ 0 ∧ weakSign j x.2)) ↔ (x ∈ F ∧ weakSign j x.2)
  constructor
  · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.2⟩)
  · intro hx
    exact (le_total 0 x.1.1).elim
      (fun h => Or.inl ⟨hx.1, h, hx.2⟩) (fun h => Or.inr ⟨hx.1, h, hx.2⟩)

end CoordinateFourRegions
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexFrontierFourRegions
section
/-!
# Four actual frontier regions for a surface link and a plane

A simple polygon on a convex polyhedral frontier meeting an
affine plane in exactly two points cuts each actual hemisphere
along its proper signed arc. The four resulting disks retain
all complete rims and all six pairwise intersections. See
Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual signed hemispheres and a simple polygon with
exactly two plane intersections determine four finite PL disks.
Each full rim, every equator contact and every pairwise disk
intersection is retained. The equator arcs and all disks are
constructed internally. See Alexander pp. 6--8 and
M76 derivation 248. -/
theorem exists_convex_frontier_four_regions (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hspace : K.space = C) (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ interior C) (hqA : A q = 0)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (hPC : P.boundary ℝ ⊆ frontier C)
    {a b : E} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    ∃ U V d₀₀ d₀₁ d₁₀ d₁₁ : Set E,
      IsFinitePLBallPair ℝ U {a, b} ∧ IsFinitePLBallPair ℝ V {a, b} ∧
      U ∪ V = frontier C ∩ {x | A x = 0} ∧ U ∩ V = {a, b} ∧
      IsFinitePLBallPair (ℝ × ℝ) d₀₀ (U ∪ (P.boundary ℝ ∩ {x | 0 ≤ A x})) ∧
      IsFinitePLBallPair (ℝ × ℝ) d₀₁ ((P.boundary ℝ ∩ {x | 0 ≤ A x}) ∪ V) ∧
      IsFinitePLBallPair (ℝ × ℝ) d₁₀ (U ∪ (P.boundary ℝ ∩ {x | A x ≤ 0})) ∧
      IsFinitePLBallPair (ℝ × ℝ) d₁₁ ((P.boundary ℝ ∩ {x | A x ≤ 0}) ∪ V) ∧
      d₀₀ ∪ d₀₁ = frontier C ∩ {x | 0 ≤ A x} ∧
      d₁₀ ∪ d₁₁ = frontier C ∩ {x | A x ≤ 0} ∧
      d₀₀ ∩ d₀₁ = P.boundary ℝ ∩ {x | 0 ≤ A x} ∧
      d₁₀ ∩ d₁₁ = P.boundary ℝ ∩ {x | A x ≤ 0} ∧
      d₀₀ ∩ (frontier C ∩ {x | A x = 0}) = U ∧
      d₀₁ ∩ (frontier C ∩ {x | A x = 0}) = V ∧
      d₁₀ ∩ (frontier C ∩ {x | A x = 0}) = U ∧
      d₁₁ ∩ (frontier C ∩ {x | A x = 0}) = V ∧
      d₀₀ ∩ d₁₀ = U ∧ d₀₁ ∩ d₁₁ = V ∧
      d₀₀ ∩ d₁₁ = {a, b} ∧ d₀₁ ∩ d₁₀ = {a, b} ∧
      (d₀₀ ∪ d₀₁) ∪ (d₁₀ ∪ d₁₁) = frontier C := by
  let R := frontier C ∩ {x | A x = 0}
  let Hpos := frontier C ∩ {x | 0 ≤ A x}
  let Hneg := frontier C ∩ {x | A x ≤ 0}
  let Wpos := P.boundary ℝ ∩ {x | 0 ≤ A x}
  let Wneg := P.boundary ℝ ∩ {x | A x ≤ 0}
  have hmid (x : E) : A (midpoint ℝ q x) = A x / 2 := by
    rw [A.map_midpoint, midpoint_eq_smul_add, hqA, zero_add]
    simp only [invOf_eq_inv, smul_eq_mul]
    ring
  have hmidint (x : E) (hx : x ∈ P.boundary ℝ) : midpoint ℝ q x ∈ interior C :=
    hcv.openSegment_interior_self_subset_interior hq
      (hC.isClosed.frontier_subset (hPC hx)) (midpoint_mem_openSegment q x)
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simpa [Module.finrank_prod] using hdim
  have hnegative : ∃ x ∈ interior C, A x < 0 := by
    obtain ⟨x, hx, hxA⟩ := hneg
    exact ⟨midpoint ℝ q x, hmidint x hx, by rw [hmid]; linarith⟩
  have hpositive : ∃ x ∈ interior C, 0 < A x := by
    obtain ⟨x, hx, hxA⟩ := hpos
    exact ⟨midpoint ℝ q x, hmidint x hx, by rw [hmid]; linarith⟩
  have hHpos : IsFinitePLBallPair (ℝ × ℝ) Hpos R :=
    K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hspace A
      hnegative ⟨q, hq, hqA⟩ hdim'
  have hHneg : IsFinitePLBallPair (ℝ × ℝ) Hneg R := by
    have hn : ∃ x ∈ interior C, (-A) x < 0 := by
      obtain ⟨x, hx, hxA⟩ := hpositive
      exact ⟨x, hx, by change -A x < 0; exact neg_neg_of_pos hxA⟩
    have hz : ∃ x ∈ interior C, (-A) x = 0 :=
      ⟨q, hq, by change -A q = 0; rw [hqA, neg_zero]⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_nonneg, neg_eq_zero] using
      K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hspace (-A) hn hz hdim'
  have ha : a ∈ R := by
    have ha' := hzero.symm.subset (show a ∈ ({a, b} : Set E) by simp)
    exact ⟨hPC ha'.1, ha'.2⟩
  have hb : b ∈ R := by
    have hb' := hzero.symm.subset (show b ∈ ({a, b} : Set E) by simp)
    exact ⟨hPC hb'.1, hb'.2⟩
  obtain ⟨U, V, hU, hV, hUV, hUVi⟩ := hHpos.exists_boundary_arcs ha hb hab
  obtain ⟨hWneg, hWpos⟩ := P.isFinitePLBallPair_signed_halves hP hinj A
    A.continuous_of_finiteDimensional.continuousOn hab hzero hneg hpos
  have hproperPos : Wpos \ {a, b} ⊆ Hpos \ R := by
    intro x hx
    refine ⟨⟨hPC hx.1.1, hx.1.2⟩, ?_⟩
    exact fun hr => hx.2 (hzero.subset ⟨hx.1.1, hr.2⟩)
  have hproperNeg : Wneg \ {a, b} ⊆ Hneg \ R := by
    intro x hx
    refine ⟨⟨hPC hx.1.1, hx.1.2⟩, ?_⟩
    exact fun hr => hx.2 (hzero.subset ⟨hx.1.1, hr.2⟩)
  obtain ⟨d₀₀, d₀₁, h₀₀, h₀₁, hposUnion, hposInter, h₀₀R, h₀₁R⟩ :=
    hHpos.exists_proper_arc_cut hU hV hWpos hab hUVi.subset hUV hproperPos
  obtain ⟨d₁₀, d₁₁, h₁₀, h₁₁, hnegUnion, hnegInter, h₁₀R, h₁₁R⟩ :=
    hHneg.exists_proper_arc_cut hU hV hWneg hab hUVi.subset hUV hproperNeg
  have h₀₀pos : d₀₀ ⊆ Hpos := subset_union_left.trans hposUnion.subset
  have h₀₁pos : d₀₁ ⊆ Hpos := subset_union_right.trans hposUnion.subset
  have h₁₀neg : d₁₀ ⊆ Hneg := subset_union_left.trans hnegUnion.subset
  have h₁₁neg : d₁₁ ⊆ Hneg := subset_union_right.trans hnegUnion.subset
  have hcross {D₀ D₁ U₀ U₁ : Set E} (hD₀ : D₀ ⊆ Hpos) (hD₁ : D₁ ⊆ Hneg)
      (hD₀R : D₀ ∩ R = U₀) (hD₁R : D₁ ∩ R = U₁) : D₀ ∩ D₁ = U₀ ∩ U₁ := by
    ext x
    constructor
    · intro hx
      have hxR : x ∈ R :=
        ⟨(hD₀ hx.1).1, le_antisymm (hD₁ hx.2).2 (hD₀ hx.1).2⟩
      exact ⟨hD₀R.subset ⟨hx.1, hxR⟩, hD₁R.subset ⟨hx.2, hxR⟩⟩
    · intro hx
      exact ⟨(hD₀R.symm.subset hx.1).1, (hD₁R.symm.subset hx.2).1⟩
  refine ⟨U, V, d₀₀, d₀₁, d₁₀, d₁₁, hU, hV, hUV, hUVi,
    h₀₀, h₀₁, h₁₀, h₁₁, hposUnion, hnegUnion, hposInter, hnegInter,
    h₀₀R, h₀₁R, h₁₀R, h₁₁R, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inter_self] using hcross h₀₀pos h₁₀neg h₀₀R h₁₀R
  · simpa only [inter_self] using hcross h₀₁pos h₁₁neg h₀₁R h₁₁R
  · exact (hcross h₀₀pos h₁₁neg h₀₀R h₁₁R).trans hUVi
  · exact (hcross h₀₁pos h₁₀neg h₀₁R h₁₀R).trans ((inter_comm V U).trans hUVi)
  · rw [hposUnion, hnegUnion]
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      rcases le_total 0 (A x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.FinitePLGraphExtension
section
/-!
# Extending one graph map across a finite family of balls

All ball boundaries lie in one marked graph. Extend restrictions
of that same graph map and use exact graph contacts to glue the
actual ball maps. See Hudson 1969, pp. 15--19, Alexander 1924,
pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- One finite PL graph map extends over a finite family of
actual ball pairs when every pairwise contact lies in the
graph and each ball meets the graph in its complete boundary.
The extension retains the whole graph map and every ball.
See Hudson pp. 15--19 and M76 derivation 248. -/
theorem IsFinitePLBallPair.exists_iUnion_extension_of_graph
    {ι : Type*} [Finite ι] (S B : ι → Set E) (T C : ι → Set F)
    (hS : ∀ i, IsFinitePLBallPair V (S i) (B i))
    (hT : ∀ i, IsFinitePLBallPair V (T i) (C i))
    {g : Set E} {h : Set F}
    (hSgraph : ∀ i, S i ∩ g = B i) (hTgraph : ∀ i, T i ∩ h = C i)
    (hSpair : Pairwise (fun i j => S i ∩ S j ⊆ g))
    (hTpair : Pairwise (fun i j => T i ∩ T j ⊆ h))
    (hgunion : g ⊆ ⋃ i, S i) (hhunion : h ⊆ ⋃ i, T i)
    (e : g ≃ₜ h) (he : e.IsFinitePL)
    (hmem : ∀ i (x : g), (x : E) ∈ B i ↔ (e x : F) ∈ C i) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.IsFinitePL ∧
      (∀ x : g, H ⟨x, hgunion x.property⟩ =
        ⟨e x, hhunion (e x).property⟩) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) := by
  classical
  have hbG (i : ι) : B i ⊆ g := by
    rw [← hSgraph i]
    exact inter_subset_right
  have hcH (i : ι) : C i ⊆ h := by
    rw [← hTgraph i]
    exact inter_subset_right
  have hex (i : ι) : ∃ f : S i ≃ₜ T i, f.IsFinitePL ∧
      (∀ x : B i, (f ⟨x, (hS i).1 x.property⟩ : F) = e ⟨x, hbG i x.property⟩) ∧
      (∀ x : S i, (x : E) ∈ B i ↔ (f x : F) ∈ C i) := by
    have hcopy := hS i
    have hecopy := he
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ := hcopy
    obtain ⟨_, ⟨J, hJ, hJg, _⟩, _⟩ := hecopy
    obtain ⟨L, hL, hLB⟩ := K.exists_finite_triangulation_inter J hK hJ
    rw [hKS, hJg, hSgraph i] at hLB
    let eb := e.restrictSubsets (hbG i) (hcH i) (hmem i)
    have heb : eb.IsFinitePL :=
      he.restrictSubsets (hbG i) (hcH i) (hmem i) L hL hLB
    obtain ⟨f, hf, hfb, hboundary⟩ := (hS i).exists_extension (hT i) eb heb
    exact ⟨f, hf, fun x => congrArg Subtype.val (hfb x), hboundary⟩
  choose f hf hkeep hboundary using hex
  have hoverlap (i j : ι) (x : S i) : (x : E) ∈ S j ↔ (f i x : F) ∈ T j := by
    by_cases hij : i = j
    · subst j
      exact iff_of_true x.property (f i x).property
    constructor
    · intro hxj
      have hxg : (x : E) ∈ g := hSpair hij ⟨x.property, hxj⟩
      have hxiB : (x : E) ∈ B i := (hSgraph i).subset ⟨x.property, hxg⟩
      have hxjB : (x : E) ∈ B j := (hSgraph j).subset ⟨hxj, hxg⟩
      have hye : (f i x : F) = e ⟨x, hxg⟩ := hkeep i ⟨x, hxiB⟩
      rw [hye]
      exact (hT j).1 ((hmem j ⟨x, hxg⟩).mp hxjB)
    · intro hyj
      have hyh : (f i x : F) ∈ h := hTpair hij ⟨(f i x).property, hyj⟩
      have hyiC : (f i x : F) ∈ C i := (hTgraph i).subset ⟨(f i x).property, hyh⟩
      have hyjC : (f i x : F) ∈ C j := (hTgraph j).subset ⟨hyj, hyh⟩
      have hxiB : (x : E) ∈ B i := (hboundary i x).mpr hyiC
      have hxg : (x : E) ∈ g := hbG i hxiB
      have hye : (f i x : F) = e ⟨x, hxg⟩ := hkeep i ⟨x, hxiB⟩
      rw [hye] at hyjC
      exact (hS j).1 ((hmem j ⟨x, hxg⟩).mpr hyjC)
  have hagree (i j : ι) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      (f i ⟨x, hi⟩ : F) = f j ⟨x, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    have hxg : x ∈ g := hSpair hij ⟨hi, hj⟩
    have hxiB : x ∈ B i := (hSgraph i).subset ⟨hi, hxg⟩
    have hxjB : x ∈ B j := (hSgraph j).subset ⟨hj, hxg⟩
    exact (hkeep i ⟨x, hxiB⟩).trans (hkeep j ⟨x, hxjB⟩).symm
  obtain ⟨H, hH, hHkeep⟩ := Homeomorph.exists_iUnion_finitePL S T f hf hoverlap hagree
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hgunion x.property)
    have hxiB : (x : E) ∈ B i := (hSgraph i).subset ⟨hi, x.property⟩
    exact Subtype.ext ((hHkeep i ⟨x, hi⟩).trans (hkeep i ⟨x, hxiB⟩))
  · intro i x
    exact H.mem_subset_iff_of_extension (f i)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y => Subtype.ext (hHkeep i y)) x

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLFourDiskGluing
section
/-!
# Simultaneous finite PL maps of four actual disk regions

The four marked arcs are mapped first, in one endpoint order.
Each region is then extended from its full two-arc boundary.
All four regions, all four arcs and both marks survive gluing.
See Hudson 1969, pp. 15--19, Alexander 1924, pp. 6--7 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

/-- The complete rims and pairwise region contacts determine
each whole graph contact and graph coverage, with the original
four-region labels. See Alexander pp. 6--8 and derivation 294. -/
theorem four_disk_graph_contacts {X : Type*} (U S : Bool × Bool → Set X)
    (hS : ∀ i, U (false, i.2) ∪ U (true, i.1) ⊆ S i)
    (hSi : Pairwise (fun i j => S i ∩ S j ⊆ U (false, i.2) ∪ U (true, i.1))) :
    (∀ i, S i ∩ (⋃ j, U j) = U (false, i.2) ∪ U (true, i.1)) ∧
      Pairwise (fun i j => S i ∩ S j ⊆ ⋃ j, U j) ∧
      (⋃ j, U j) ⊆ ⋃ i, S i := by
  have hrim (i : Bool × Bool) : U (false, i.2) ∪ U (true, i.1) ⊆ ⋃ j, U j := by
    intro x hx
    exact hx.elim (fun h => mem_iUnion.mpr ⟨(false, i.2), h⟩)
      (fun h => mem_iUnion.mpr ⟨(true, i.1), h⟩)
  refine ⟨?_, fun i j hij => (hSi hij).trans (hrim i), ?_⟩
  · intro i
    apply Subset.antisymm
    · rintro x ⟨hxi, hxU⟩
      obtain ⟨⟨k, l⟩, hxl⟩ := mem_iUnion.mp hxU
      cases k with
      | false =>
        by_cases hi : i = (false, l)
        · subst i
          exact Or.inl hxl
        · exact hSi hi ⟨hxi, hS (false, l) (Or.inl hxl)⟩
      | true =>
        by_cases hi : i = (l, false)
        · subst i
          exact Or.inr hxl
        · exact hSi hi ⟨hxi, hS (l, false) (Or.inr hxl)⟩
    · exact fun x hx => ⟨hS i hx, hrim i hx⟩
  · intro x hx
    obtain ⟨⟨k, l⟩, hxl⟩ := mem_iUnion.mp hx
    cases k with
    | false => exact mem_iUnion.mpr ⟨(false, l), hS (false, l) (Or.inl hxl)⟩
    | true => exact mem_iUnion.mpr ⟨(l, false), hS (l, false) (Or.inr hxl)⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Four actual disk pairs bounded by the two crossing pairs
of marked arcs allow one finite PL map retaining every arc,
every disk and both marks. Pairwise disk contacts must lie
in the complete stated rims. See M76 derivation 248. -/
theorem exists_finitePL_four_disk_gluing
    (A D : Bool × Bool → Set E) (B T : Bool × Bool → Set F)
    {a b : E} {c d : F} (hab : a ≠ b) (hcd : c ≠ d)
    (hA : ∀ i, IsFinitePLBallPair ℝ (A i) {a, b})
    (hB : ∀ i, IsFinitePLBallPair ℝ (B i) {c, d})
    (hAi : Pairwise (fun i j => A i ∩ A j = {a, b}))
    (hBi : Pairwise (fun i j => B i ∩ B j = {c, d}))
    (hD : ∀ i, IsFinitePLBallPair (ℝ × ℝ) (D i) (A (false, i.2) ∪ A (true, i.1)))
    (hT : ∀ i, IsFinitePLBallPair (ℝ × ℝ) (T i) (B (false, i.2) ∪ B (true, i.1)))
    (hDi : Pairwise (fun i j => D i ∩ D j ⊆ A (false, i.2) ∪ A (true, i.1)))
    (hTi : Pairwise (fun i j => T i ∩ T j ⊆ B (false, i.2) ∪ B (true, i.1))) :
    ∃ H : (⋃ i, D i) ≃ₜ (⋃ i, T i), H.IsFinitePL ∧
      (∀ i (x : ⋃ i, D i), (x : E) ∈ D i ↔ (H x : F) ∈ T i) ∧
      (∀ i (x : ⋃ i, D i), (x : E) ∈ A i ↔ (H x : F) ∈ B i) ∧
      (∀ x : ⋃ i, D i, (H x : F) = c ↔ (x : E) = a) ∧
      (∀ x : ⋃ i, D i, (H x : F) = d ↔ (x : E) = b) := by
  obtain ⟨hDgraph, hDpair, hAD⟩ := four_disk_graph_contacts A D (fun i => (hD i).1) hDi
  obtain ⟨hTgraph, hTpair, hBT⟩ := four_disk_graph_contacts B T (fun i => (hT i).1) hTi
  obtain ⟨e, he, heArc, hea, heb⟩ := exists_finitePL_marked_graph A B hA hB hab hcd hAi hBi
  have hmem (i : Bool × Bool) (x : ⋃ j, A j) :
      (x : E) ∈ A (false, i.2) ∪ A (true, i.1) ↔
        (e x : F) ∈ B (false, i.2) ∪ B (true, i.1) :=
    or_congr (heArc (false, i.2) x) (heArc (true, i.1) x)
  obtain ⟨H, hH, hkeep, hpieces⟩ := IsFinitePLBallPair.exists_iUnion_extension_of_graph
    D (fun i => A (false, i.2) ∪ A (true, i.1))
    T (fun i => B (false, i.2) ∪ B (true, i.1))
    hD hT hDgraph hTgraph hDpair hTpair hAD hBT e he hmem
  have hgraph := H.mem_subset_iff_of_extension e hAD hBT hkeep
  have hval (x : ⋃ j, A j) : (H ⟨x, hAD x.property⟩ : F) = e x :=
    congrArg Subtype.val (hkeep x)
  have hArcs (i : Bool × Bool) (x : ⋃ j, D j) : (x : E) ∈ A i ↔ (H x : F) ∈ B i := by
    constructor
    · intro hxi
      have hxg : (x : E) ∈ ⋃ j, A j := mem_iUnion.mpr ⟨i, hxi⟩
      have hyi := (heArc i ⟨x, hxg⟩).mp hxi
      rwa [← hval] at hyi
    · intro hyi
      have hyg : (H x : F) ∈ ⋃ j, B j := mem_iUnion.mpr ⟨i, hyi⟩
      have hxg := (hgraph x).mpr hyg
      apply (heArc i ⟨x, hxg⟩).mpr
      rwa [← hval]
  have haG : a ∈ ⋃ j, A j := mem_iUnion.mpr ⟨(false, false), (hA _).1 (by simp)⟩
  have hbG : b ∈ ⋃ j, A j := mem_iUnion.mpr ⟨(false, false), (hA _).1 (by simp)⟩
  have haH : (H ⟨a, hAD haG⟩ : F) = c :=
    (hval ⟨a, haG⟩).trans ((hea ⟨a, haG⟩).mpr rfl)
  have hbH : (H ⟨b, hAD hbG⟩ : F) = d :=
    (hval ⟨b, hbG⟩).trans ((heb ⟨b, hbG⟩).mpr rfl)
  refine ⟨H, hH, hpieces, hArcs, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (H.injective (Subtype.ext (hx.trans haH.symm)))
    · intro hx
      have h : x = ⟨a, hAD haG⟩ := Subtype.ext hx
      simpa only [h] using haH
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (H.injective (Subtype.ext (hx.trans hbH.symm)))
    · intro hx
      have h : x = ⟨b, hAD hbG⟩ := Subtype.ext hx
      simpa only [h] using hbH

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexFrontierMarkedDecomposition
section
/-!
# The actual four-region diagram with compatible marked labels

The equator and surface-link arcs share one endpoint order.
The actual disk regions provide the full incidence hypotheses
for one simultaneous graph extension. See Alexander 1924,
pp. 6--8, Hudson 1969, pp. 15--19 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Construct the marked four-arc and four-disk diagram on
the actual convex frontier. The first arc label distinguishes
equator from surface link; the first disk label distinguishes
the positive from the negative height hemisphere. All source
incidences for graph extension are proved internally.
See Alexander pp. 6--8 and M76 derivation 248. -/
theorem exists_convex_frontier_marked_decomposition (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hspace : K.space = C) (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ interior C) (hqA : A q = 0)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (hPC : P.boundary ℝ ⊆ frontier C)
    {a b : E} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    ∃ arc disk : Bool × Bool → Set E,
      (∀ i, IsFinitePLBallPair ℝ (arc i) {a, b}) ∧
      Pairwise (fun i j => arc i ∩ arc j = {a, b}) ∧
      (∀ i, IsFinitePLBallPair (ℝ × ℝ) (disk i)
        (arc (false, i.2) ∪ arc (true, i.1))) ∧
      Pairwise (fun i j => disk i ∩ disk j ⊆ arc (false, i.2) ∪ arc (true, i.1)) ∧
      (⋃ i, disk i) = frontier C ∧
      arc (false, false) ∪ arc (false, true) = frontier C ∩ {x | A x = 0} ∧
      arc (true, false) ∪ arc (true, true) = P.boundary ℝ ∧
      disk (false, false) ∪ disk (false, true) = frontier C ∩ {x | 0 ≤ A x} ∧
      disk (true, false) ∪ disk (true, true) = frontier C ∩ {x | A x ≤ 0} := by
  obtain ⟨U, V, d₀₀, d₀₁, d₁₀, d₁₁, hU, hV, hUV, hUVi,
      h₀₀, h₀₁, h₁₀, h₁₁, hposUnion, hnegUnion, hposInter, hnegInter,
      _, _, _, _, hUinter, hVinter, hdiag₀, hdiag₁, hwhole⟩ :=
    K.exists_convex_frontier_four_regions hK hC hcv hspace hdim A hq hqA
      P hP hinj hPC hab hzero hneg hpos
  let Wpos := P.boundary ℝ ∩ {x | 0 ≤ A x}
  let Wneg := P.boundary ℝ ∩ {x | A x ≤ 0}
  obtain ⟨hWneg, hWpos⟩ := P.isFinitePLBallPair_signed_halves hP hinj A
    A.continuous_of_finiteDimensional.continuousOn hab hzero hneg hpos
  have hsignInter : Wpos ∩ Wneg = {a, b} := by
    apply Subset.antisymm
    · intro x hx
      exact hzero.subset ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩
    · exact fun x hx => ⟨hWpos.1 hx, hWneg.1 hx⟩
  have hcross {T W : Set E}
      (hT : IsFinitePLBallPair ℝ T {a, b}) (hW : IsFinitePLBallPair ℝ W {a, b})
      (hTR : T ⊆ frontier C ∩ {x | A x = 0}) (hWP : W ⊆ P.boundary ℝ) :
      T ∩ W = {a, b} := by
    apply Subset.antisymm
    · exact fun x hx => hzero.subset ⟨hWP hx.2, (hTR hx.1).2⟩
    · exact fun x hx => ⟨hT.1 hx, hW.1 hx⟩
  have hUpos : U ∩ Wpos = {a, b} :=
    hcross hU hWpos (subset_union_left.trans hUV.subset) inter_subset_left
  have hUneg : U ∩ Wneg = {a, b} :=
    hcross hU hWneg (subset_union_left.trans hUV.subset) inter_subset_left
  have hVpos : V ∩ Wpos = {a, b} :=
    hcross hV hWpos (subset_union_right.trans hUV.subset) inter_subset_left
  have hVneg : V ∩ Wneg = {a, b} :=
    hcross hV hWneg (subset_union_right.trans hUV.subset) inter_subset_left
  let arc : Bool × Bool → Set E := fun i => match i with
    | (false, false) => U
    | (false, true) => V
    | (true, false) => Wpos
    | (true, true) => Wneg
  let disk : Bool × Bool → Set E := fun i => match i with
    | (false, false) => d₀₀
    | (false, true) => d₀₁
    | (true, false) => d₁₀
    | (true, true) => d₁₁
  have hArc (i : Bool × Bool) : IsFinitePLBallPair ℝ (arc i) {a, b} := by
    rcases i with ⟨i, j⟩
    cases i <;> cases j
    · exact hU
    · exact hV
    · exact hWpos
    · exact hWneg
  have hArcInter : Pairwise (fun i j => arc i ∩ arc j = {a, b}) := by
    intro i j hij
    rcases i with ⟨i₀, i₁⟩
    rcases j with ⟨j₀, j₁⟩
    cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁
    all_goals first
      | exact (hij rfl).elim
      | exact hUVi
      | exact (inter_comm V U).trans hUVi
      | exact hUpos
      | exact (inter_comm Wpos U).trans hUpos
      | exact hUneg
      | exact (inter_comm Wneg U).trans hUneg
      | exact hVpos
      | exact (inter_comm Wpos V).trans hVpos
      | exact hVneg
      | exact (inter_comm Wneg V).trans hVneg
      | exact hsignInter
      | exact (inter_comm Wneg Wpos).trans hsignInter
  have hDisk (i : Bool × Bool) : IsFinitePLBallPair (ℝ × ℝ) (disk i)
      (arc (false, i.2) ∪ arc (true, i.1)) := by
    rcases i with ⟨i, j⟩
    cases i <;> cases j
    · exact h₀₀
    · simpa only [arc, disk, union_comm] using h₀₁
    · exact h₁₀
    · simpa only [arc, disk, union_comm] using h₁₁
  have hDiskInter : Pairwise (fun i j =>
      disk i ∩ disk j ⊆ arc (false, i.2) ∪ arc (true, i.1)) := by
    intro i j hij
    have hmarks : ({a, b} : Set E) ⊆ arc (false, i.2) ∪ arc (true, i.1) :=
      (hArc (false, i.2)).1.trans subset_union_left
    rcases i with ⟨i₀, i₁⟩
    rcases j with ⟨j₀, j₁⟩
    cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁
    all_goals first
      | exact (hij rfl).elim
      | exact hposInter.subset.trans subset_union_right
      | exact ((inter_comm d₀₁ d₀₀).trans hposInter).subset.trans subset_union_right
      | exact hnegInter.subset.trans subset_union_right
      | exact ((inter_comm d₁₁ d₁₀).trans hnegInter).subset.trans subset_union_right
      | exact hUinter.subset.trans subset_union_left
      | exact ((inter_comm d₁₀ d₀₀).trans hUinter).subset.trans subset_union_left
      | exact hVinter.subset.trans subset_union_left
      | exact ((inter_comm d₁₁ d₀₁).trans hVinter).subset.trans subset_union_left
      | exact hdiag₀.subset.trans hmarks
      | exact ((inter_comm d₁₁ d₀₀).trans hdiag₀).subset.trans hmarks
      | exact hdiag₁.subset.trans hmarks
      | exact ((inter_comm d₁₀ d₀₁).trans hdiag₁).subset.trans hmarks
  have hDiskUnion : (⋃ i, disk i) = frontier C := by
    rw [← hwhole]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i, j⟩, hx⟩ := mem_iUnion.mp hx
      cases i <;> cases j
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · rintro ((hx | hx) | (hx | hx))
      · exact mem_iUnion.mpr ⟨(false, false), hx⟩
      · exact mem_iUnion.mpr ⟨(false, true), hx⟩
      · exact mem_iUnion.mpr ⟨(true, false), hx⟩
      · exact mem_iUnion.mpr ⟨(true, true), hx⟩
  have hLinkUnion : Wpos ∪ Wneg = P.boundary ℝ := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      rcases le_total 0 (A x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  exact ⟨arc, disk, hArc, hArcInter, hDisk, hDiskInter,
    hDiskUnion, hUV, hLinkUnion, hposUnion, hnegUnion⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcCrossedStar
section
/-!
# The full ambient crossed star after branch repair

The two sign-changing link contacts give four actual disk regions on
the link sphere. Map their common arcs once, extend each whole region,
and cone the resulting link map over the original ambient closed star.
Both complete sheets and the sides of the original flat sheet are
retained. This is the interior-star construction in Dehn derivation039,
section4; the original-branch identification and whole-arc tube remain
separate. See Hudson 1969, pp.15--19, 58--63 and Hatcher, pp.45--48.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

private theorem exists_crossed_convex_frontier
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (hC0 : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {n : ℕ} (P : Polygon ((ℝ × ℝ) × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPC : P.boundary ℝ ⊆ frontier C)
    {a b : (ℝ × ℝ) × ℝ} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | x.2 = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, x.2 < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < x.2) :
    ∃ e : frontier C ≃ₜ frontier C, e.IsFinitePL ∧
      (∀ x : frontier C, (x : (ℝ × ℝ) × ℝ).2 = 0 ↔
        (e x : (ℝ × ℝ) × ℝ).1.1 = 0) ∧
      (∀ x : frontier C, 0 ≤ (x : (ℝ × ℝ) × ℝ).2 ↔
        0 ≤ (e x : (ℝ × ℝ) × ℝ).1.1) ∧
      ∀ x : frontier C, (x : (ℝ × ℝ) × ℝ) ∈ P.boundary ℝ ↔
        (e x : (ℝ × ℝ) × ℝ).2 = 0 := by
  classical
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  obtain ⟨arc, disk, hArc, hAi, hDisk, hDi, hcover, hequator,
      hsurface, hpositive, _⟩ :=
    K.exists_convex_frontier_marked_decomposition hK hC hcv hKC
      (by simp [Module.finrank_prod]) A.toAffineMap hC0 rfl
      P hP hinj hPC hab hzero hneg hpos
  obtain ⟨hn, hnC⟩ := hC.gauge_inv_smul_mem_frontier hcv hC0
    (show (((0, -1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  obtain ⟨hp, hpC⟩ := hC.gauge_inv_smul_mem_frontier hcv hC0
    (show (((0, 1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  let c := -(gauge C (((0, -1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  let d := (gauge C (((0, 1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  have hc : c < 0 := neg_neg_of_pos hn
  have hd : 0 < d := hp
  have hcC : ((0, c), 0) ∈ frontier C := by simpa [c, smul_eq_mul] using hnC
  have hdC : ((0, d), 0) ∈ frontier C := by simpa [d, smul_eq_mul] using hpC
  have hcd : (((0, c), 0) : (ℝ × ℝ) × ℝ) ≠ ((0, d), 0) := by
    intro h
    exact (hc.trans hd).ne (congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) h)
  obtain ⟨hB0, hB1, hT⟩ := K.isFinitePLBallPair_coordinate_frontier_quadrants
    hK hC hcv hKC hC0 hc hd hcC hdC
  let B := CoordinateFourRegions.arc (frontier C)
  let T := CoordinateFourRegions.region (frontier C)
  have hB (i : Bool × Bool) : IsFinitePLBallPair ℝ (B i)
      {((0, c), 0), ((0, d), 0)} := by
    rcases i with ⟨i, j⟩
    cases i
    · exact hB0 j
    · exact hB1 j
  have hBi : Pairwise (fun i j => B i ∩ B j = {((0, c), 0), ((0, d), 0)}) := by
    intro i j hij
    exact (CoordinateFourRegions.arc_inter_of_ne (frontier C) hij).trans
      (hcv.frontier_inter_coordinate_planes_eq_poles hC0 hc hd hcC hdC)
  have hT' (i : Bool × Bool) : IsFinitePLBallPair (ℝ × ℝ) (T i)
      (B (false, i.2) ∪ B (true, i.1)) := hT i.1 i.2
  obtain ⟨H, hH, hregions, harcs, _, _⟩ := exists_finitePL_four_disk_gluing
    arc disk B T hab hcd hArc hB hAi hBi hDisk hT' hDi
      (CoordinateFourRegions.region_contacts (frontier C))
  have htarget : (⋃ i, T i) = frontier C :=
    CoordinateFourRegions.iUnion_region (frontier C)
  let e := (Homeomorph.setCongr hcover.symm).trans
    (H.trans (Homeomorph.setCongr htarget))
  have hEarc (i : Bool × Bool) (x : frontier C) :
      (x : (ℝ × ℝ) × ℝ) ∈ arc i ↔ (e x : (ℝ × ℝ) × ℝ) ∈ B i :=
    harcs i ⟨x, hcover.symm.subset x.property⟩
  have hEregion (i : Bool × Bool) (x : frontier C) :
      (x : (ℝ × ℝ) × ℝ) ∈ disk i ↔ (e x : (ℝ × ℝ) × ℝ) ∈ T i :=
    hregions i ⟨x, hcover.symm.subset x.property⟩
  have hBzero : B (false, false) ∪ B (false, true) =
      frontier C ∩ {x | x.1.1 = 0} :=
    CoordinateFourRegions.arc_kind_union (frontier C) false
  have hBsurface : B (true, false) ∪ B (true, true) =
      frontier C ∩ {x | x.2 = 0} :=
    CoordinateFourRegions.arc_kind_union (frontier C) true
  have hTpositive : T (false, false) ∪ T (false, true) =
      frontier C ∩ {x | 0 ≤ x.1.1} :=
    CoordinateFourRegions.region_height_union (frontier C) false
  refine ⟨e, hH.setCongr hcover htarget, ?_, ?_, ?_⟩
  · intro x
    have h := or_congr (hEarc (false, false) x) (hEarc (false, true) x)
    change (x.val ∈ arc (false, false) ∪ arc (false, true)) ↔
      ((e x).val ∈ B (false, false) ∪ B (false, true)) at h
    rw [hequator, hBzero] at h
    change (x.val ∈ frontier C ∧ x.val.2 = 0) ↔
      ((e x).val ∈ frontier C ∧ (e x).val.1.1 = 0) at h
    simpa only [x.property, (e x).property, true_and] using h
  · intro x
    have h := or_congr (hEregion (false, false) x) (hEregion (false, true) x)
    change (x.val ∈ disk (false, false) ∪ disk (false, true)) ↔
      ((e x).val ∈ T (false, false) ∪ T (false, true)) at h
    rw [hpositive, hTpositive] at h
    change (x.val ∈ frontier C ∧ 0 ≤ x.val.2) ↔
      ((e x).val ∈ frontier C ∧ 0 ≤ (e x).val.1.1) at h
    simpa only [x.property, (e x).property, true_and] using h
  · intro x
    have h := or_congr (hEarc (true, false) x) (hEarc (true, true) x)
    change (x.val ∈ arc (true, false) ∪ arc (true, true)) ↔
      ((e x).val ∈ B (true, false) ∪ B (true, true)) at h
    rw [hsurface, hBsurface] at h
    change (x.val ∈ P.boundary ℝ) ↔
      ((e x).val ∈ frontier C ∧ (e x).val.2 = 0) at h
    simpa only [(e x).property, true_and] using h

/-- Construct the whole ambient crossed-star map from the actual simple
moving link and its two sign-changing contacts with the flat sheet.
Both sheet equations hold on the entire original closed star, not only
near the link or on selected rays. The common center, complete link rim,
opposite-sheet sides and radial formulas are retained. The original
branch consumer must still identify its literal moving sheet with this
cone. See Dehn derivation039 section4 and Hudson pp.58--63. -/
theorem exists_original_crossed_star
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    (hz : (0 : (ℝ × ℝ) × ℝ) ∈ K.vertices)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior K.space)
    {n : ℕ} (P : Polygon ((ℝ × ℝ) × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPK : P.boundary ℝ ⊆ (K.link 0).space)
    {a b : (ℝ × ℝ) × ℝ} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | x.2 = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, x.2 < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < x.2) :
    ∃ (C : Set ((ℝ × ℝ) × ℝ)) (g : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ))
      (H : (K.closedStar 0).space ≃ₜ C)
      (e : (K.link 0).space ≃ₜ frontier C),
      IsCompact C ∧ Convex ℝ C ∧ (0 : (ℝ × ℝ) × ℝ) ∈ interior C ∧
      H.IsFinitePL ∧ e.IsFinitePL ∧
      (∀ x, (H x : (ℝ × ℝ) × ℝ) = g x) ∧ g 0 = 0 ∧
      (∀ x : (K.link 0).space, g x = e x) ∧
      (∀ (x : (K.link 0).space) (r : ℝ), r ∈ Icc 0 1 →
        g (r • (x : (ℝ × ℝ) × ℝ)) = r • (e x : (ℝ × ℝ) × ℝ)) ∧
      (∀ x : (K.closedStar 0).space,
        (x : (ℝ × ℝ) × ℝ) ∈ (K.link 0).space ↔
          (H x : (ℝ × ℝ) × ℝ) ∈ frontier C) ∧
      (∀ x : (K.closedStar 0).space, (x : (ℝ × ℝ) × ℝ).2 = 0 ↔
        (H x : (ℝ × ℝ) × ℝ).1.1 = 0) ∧
      (∀ x : (K.closedStar 0).space, 0 ≤ (x : (ℝ × ℝ) × ℝ).2 ↔
        0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      ∀ x : (K.closedStar 0).space,
        (x : (ℝ × ℝ) × ℝ) ∈ convexJoin ℝ {0} (P.boundary ℝ) ↔
          (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  classical
  let Z : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨C, _, S, hC, hcv, hC0, _, _, hS, hboundary, hcuts⟩ :=
    K.exists_finitePL_closedStar_chart_preserving_cut_family
      hK hz hint c (fun _ : Unit => Z)
  have hsub : (K.link 0).space ⊆ (K.closedStar 0).space :=
    SimplicialComplex.space_subset_of_le (K.link_le_closedStar 0)
  let e0 := S.restrictSubsets hsub hC.isClosed.frontier_subset hboundary
  have he0 : e0.IsFinitePL := hS.restrictSubsets hsub hC.isClosed.frontier_subset
    hboundary (K.link 0) (SimplicialComplex.finite_link_faces hK 0) rfl
  obtain ⟨f, hf, hef⟩ := he0
  have hfi : InjOn f (K.link 0).space := by
    intro x hx y hy hxy
    have hexy : e0 ⟨x, hx⟩ = e0 ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e0.injective hexy)
  have hmarks (x : (K.link 0).space) :
      ((f x).2 = 0 ↔ (x : (ℝ × ℝ) × ℝ).2 = 0) ∧
      (0 ≤ (f x).2 ↔ 0 ≤ (x : (ℝ × ℝ) × ℝ).2) := by
    have h := hcuts () ⟨x, hsub x.property⟩
    change ((e0 x : (ℝ × ℝ) × ℝ).2 = 0 ↔ x.val.2 = 0) ∧
      (0 ≤ (e0 x : (ℝ × ℝ) × ℝ).2 ↔ 0 ≤ x.val.2) at h
    rwa [hef x] at h
  obtain ⟨m, Q, hQi, hQ, hQb⟩ :=
    P.exists_polygon_finitePL_image hP hinj hf hPK (hfi.mono hPK)
  have hQC : Q.boundary ℝ ⊆ frontier C := by
    rw [hQb]
    rintro y ⟨x, hx, rfl⟩
    rw [← hef ⟨x, hPK hx⟩]
    exact (e0 ⟨x, hPK hx⟩).property
  have haP : a ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  have hbP : b ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  have hfAB : f a ≠ f b := fun h => hab (hfi (hPK haP) (hPK hbP) h)
  have hQzero : Q.boundary ℝ ∩ {x | x.2 = 0} = {f a, f b} := by
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, hx, rfl⟩ := hQb.subset hy
      have hx0 := (hmarks ⟨x, hPK hx⟩).1.mp hy0
      have hxpair := hzero.subset ⟨hx, hx0⟩
      rcases mem_insert_iff.mp hxpair with hxa | hxb
      · exact mem_insert_iff.mpr (Or.inl (congrArg f hxa))
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
          (congrArg f (mem_singleton_iff.mp hxb))))
    · intro hy
      rcases mem_insert_iff.mp hy with hya | hyb
      · subst y
        exact ⟨hQb.symm.subset (mem_image_of_mem f haP),
          (hmarks ⟨a, hPK haP⟩).1.mpr (hzero.symm.subset (by simp)).2⟩
      · have hyb' := mem_singleton_iff.mp hyb
        subst y
        exact ⟨hQb.symm.subset (mem_image_of_mem f hbP),
          (hmarks ⟨b, hPK hbP⟩).1.mpr (hzero.symm.subset (by simp)).2⟩
  have hQneg : ∃ x ∈ Q.boundary ℝ, x.2 < 0 := by
    obtain ⟨x, hx, hn⟩ := hneg
    refine ⟨f x, hQb.symm.subset (mem_image_of_mem f hx), ?_⟩
    exact lt_of_not_ge (fun h => hn.not_ge ((hmarks ⟨x, hPK hx⟩).2.mp h))
  have hQpos : ∃ x ∈ Q.boundary ℝ, 0 < x.2 := by
    obtain ⟨x, hx, hp⟩ := hpos
    have hnonneg := (hmarks ⟨x, hPK hx⟩).2.mpr hp.le
    have hne : (f x).2 ≠ 0 := fun h => hp.ne' ((hmarks ⟨x, hPK hx⟩).1.mp h)
    exact ⟨f x, hQb.symm.subset (mem_image_of_mem f hx), lt_of_le_of_ne hnonneg hne.symm⟩
  obtain ⟨_, ⟨J, hJ, hJC, _⟩, _⟩ := hS.symm
  obtain ⟨d, hd, hd0, hdp, hdP⟩ := exists_crossed_convex_frontier J hJ
    hC hcv hJC hC0 Q hQ hQi hQC hfAB hQzero hQneg hQpos
  let e := e0.trans d
  have he : e.IsFinitePL := (show e0.IsFinitePL from ⟨f, hf, hef⟩).trans hd
  have hEzero (x : (K.link 0).space) : x.val.2 = 0 ↔ (e x).val.1.1 = 0 := by
    have h0 : (e0 x).val.2 = 0 ↔ x.val.2 = 0 := by
      rw [hef x]
      exact (hmarks x).1
    exact h0.symm.trans (hd0 (e0 x))
  have hEpos (x : (K.link 0).space) : 0 ≤ x.val.2 ↔ 0 ≤ (e x).val.1.1 := by
    have hp : 0 ≤ (e0 x).val.2 ↔ 0 ≤ x.val.2 := by
      rw [hef x]
      exact (hmarks x).2
    exact hp.symm.trans (hdp (e0 x))
  have hEP (x : (K.link 0).space) : x.val ∈ P.boundary ℝ ↔ (e x).val.2 = 0 := by
    have hmem : x.val ∈ P.boundary ℝ ↔ (e0 x).val ∈ Q.boundary ℝ := by
      rw [hef x, hQb]
      constructor
      · exact mem_image_of_mem f
      · rintro ⟨y, hy, hxy⟩
        exact hfi (hPK hy) x.property hxy ▸ hy
    exact hmem.trans (hdP (e0 x))
  have hne : (K.link 0).space.Nonempty := ⟨a, hPK haP⟩
  obtain ⟨g, H, hH, hHg, hg0, hbase, hray⟩ :=
    he.exists_closedStar_extension_radial K hK hz hne hC hcv hC0
  have hkeep (x : (K.link 0).space) :
      H ⟨x, hsub x.property⟩ = ⟨e x, hC.isClosed.frontier_subset (e x).property⟩ := by
    apply Subtype.ext
    exact (hHg ⟨x, hsub x.property⟩).trans (hbase x)
  have hwhole (x : (K.closedStar 0).space) :
      (x.val.2 = 0 ↔ (H x).val.1.1 = 0) ∧
      (0 ≤ x.val.2 ↔ 0 ≤ (H x).val.1.1) := by
    by_cases hx0 : x.val = 0
    · have hHx : (H x).val = 0 := (hHg x).trans (by rw [hx0, hg0])
      simp [hx0, hHx]
    · obtain ⟨z, hzlink, r, hr, hxr⟩ :=
        SimplicialComplex.exists_linkPoint_smul x.property hx0
      have hval : (H x).val = r • (e ⟨z, hzlink⟩).val := by
        rw [hHg x, hxr]
        exact hray ⟨z, hzlink⟩ r ⟨hr.1.le, hr.2⟩
      rw [hval, hxr]
      change (r * z.2 = 0 ↔ r * (e ⟨z, hzlink⟩).val.1.1 = 0) ∧
        (0 ≤ r * z.2 ↔ 0 ≤ r * (e ⟨z, hzlink⟩).val.1.1)
      simpa only [mul_eq_zero,
        hr.1.ne', false_or, mul_nonneg_iff_of_pos_left hr.1] using
        ⟨hEzero ⟨z, hzlink⟩, hEpos ⟨z, hzlink⟩⟩
  refine ⟨C, g, H, e, hC, hcv, hC0, hH, he, hHg, hg0, hbase, hray,
    H.mem_subset_iff_of_extension e hsub hC.isClosed.frontier_subset hkeep,
    fun x => (hwhole x).1, fun x => (hwhole x).2, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨z, hzP, r, hr, hxr⟩ := (mem_convexJoin_zero_iff _ _).mp hx
    have hval : (H x).val = r • (e ⟨z, hPK hzP⟩).val := by
      rw [hHg x, hxr]
      exact hray ⟨z, hPK hzP⟩ r hr
    rw [hval]
    change r * (e ⟨z, hPK hzP⟩).val.2 = 0
    rw [(hEP ⟨z, hPK hzP⟩).mp hzP, mul_zero]
  · intro hx
    by_cases hx0 : x.val = 0
    · exact (mem_convexJoin_zero_iff _ _).mpr
        ⟨a, haP, 0, by simp, by simpa only [zero_smul] using hx0⟩
    · obtain ⟨z, hzlink, r, hr, hxr⟩ :=
        SimplicialComplex.exists_linkPoint_smul x.property hx0
      have hval : (H x).val = r • (e ⟨z, hzlink⟩).val := by
        rw [hHg x, hxr]
        exact hray ⟨z, hzlink⟩ r ⟨hr.1.le, hr.2⟩
      have hez : (e ⟨z, hzlink⟩).val.2 = 0 := by
        rw [hval] at hx
        change r * (e ⟨z, hzlink⟩).val.2 = 0 at hx
        exact (mul_eq_zero.mp hx).resolve_left hr.1.ne'
      exact (mem_convexJoin_zero_iff _ _).mpr
        ⟨z, (hEP ⟨z, hzlink⟩).mpr hez, r, ⟨hr.1.le, hr.2⟩, hxr⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.EmbeddedImageReparameterization
section
/-!
# Reparameterizing a face-affine map through an actual embedded image

A carrier inverse of one face-affine embedding transfers a
second map to the same image faces. Its complete geometric
image is unchanged. See Hudson 1969, pp. 15--19 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : SimplicialComplex ℝ E} {f : E → F} {g : E → G} {u : F → E}

/-- A second face-affine map stays affine after transferring
the source through an actual embedding and its carrier inverse.
The same image faces are used. See Hudson pp. 15--19 and
M76 derivation 248. -/
theorem AffineOnFaces.comp_inverse_on_embeddedImage
    (hf : K.AffineOnFaces f) (hg : K.AffineOnFaces g)
    (hinj : InjOn f K.space) (hleft : LeftInvOn u f K.space) :
    (hf.embeddedImage hinj).AffineOnFaces (g ∘ u) := by
  classical
  apply (hf.inverse_on_embeddedImage hinj hleft).comp_of_face_images hg
  intro t ht
  rw [hf.embeddedImage_faces hinj] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [hleft (K.subset_space hs hx)]
  exact hx

omit [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] in
/-- Transfer through an actual carrier inverse preserves
injectivity of a second map on the whole carrier.
See Hudson pp. 15--19 and M76 derivation 248. -/
theorem AffineOnFaces.injOn_comp_inverse_on_embeddedImage
    (hf : K.AffineOnFaces f) (hinjf : InjOn f K.space)
    (hinjg : InjOn g K.space) (hleft : LeftInvOn u f K.space) :
    InjOn (g ∘ u) (hf.embeddedImage hinjf).space := by
  rw [hf.embeddedImage_space hinjf]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  change g (u (f x)) = g (u (f y)) at hxy
  rw [hleft hx, hleft hy] at hxy
  exact congrArg f (hinjg hx hy hxy)

/-- Reparameterization through a face-affine embedding and
its carrier inverse retains the entire second image complex,
including every finite face. See Hudson pp. 15--19 and
M76 derivation 248. -/
theorem AffineOnFaces.embeddedImage_comp_inverse
    (hf : K.AffineOnFaces f) (hg : K.AffineOnFaces g)
    (hinjf : InjOn f K.space) (hinjg : InjOn g K.space)
    (hleft : LeftInvOn u f K.space)
    (hcomp : (hf.embeddedImage hinjf).AffineOnFaces (g ∘ u))
    (hinjcomp : InjOn (g ∘ u) (hf.embeddedImage hinjf).space) :
    hcomp.embeddedImage hinjcomp = hg.embeddedImage hinjg := by
  classical
  have hfaces (s : Finset E) (hs : s ∈ K.faces) :
      (s.image f).image (g ∘ u) = s.image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    change g (u (f x)) = g x
    rw [hleft (K.subset_space hs hx)]
  ext t
  rw [hcomp.embeddedImage_faces hinjcomp, hf.embeddedImage_faces hinjf,
    hg.embeddedImage_faces hinjg]
  constructor
  · rintro ⟨s, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, (hfaces r hr).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.image f, ⟨s, hs, rfl⟩, hfaces s hs⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcBranchLinks
section
/-!
# Retaining the actual branch parameter through protected repair

Extend the supplied finite PL parameter over the ambient carrier and
refine its affine formulas before choosing the sign margin or motion.
The actual planar image then constructs the complete old branch links;
the same endpoint map constructs their exact moved links. No original
face affinity is inferred from an unrefined finite PL inverse.
See Dehn derivation039 sections3--4 and Hudson1969, pp.12--19,58--63.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace PoincareMT.M76.Dehn

private theorem exists_link_polygon_of_affine_parameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E → ℝ × ℝ} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    {v : E} (hv : v ∈ K.vertices) (hint : q v ∈ interior (q '' K.space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = (K.link v).space := by
  classical
  let L := hq.embeddedImage hi
  have hL : L.faces.Finite := hq.embeddedImage_finite hi hK
  have hvL : q v ∈ L.vertices := by
    rw [hq.embeddedImage_vertices hi]
    exact ⟨v, hv, rfl⟩
  have hintL : q v ∈ interior L.space := by
    rw [hq.embeddedImage_space hi]
    exact hint
  have hball := L.isFinitePLBallPair_closedStar_of_interior hL hvL hintL
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨n, P, hPi, hP, hPb⟩ := hball.exists_polygon_boundary
  let u := Function.invFunOn q K.space
  have hu : FinitePiecewiseAffineOn u L.space :=
    (hq.invFunOn_embeddedImage hi).finitePiecewiseAffineOn hL
  have hui : InjOn u L.space := by
    rw [hq.embeddedImage_space hi]
    exact Function.invFunOn_injOn_image q K.space
  have hsub : P.boundary ℝ ⊆ L.space := by
    rw [hPb]
    exact SimplicialComplex.space_subset_of_le
      (show L.link (q v) ≤ L from fun _ hs => hs.1)
  obtain ⟨m, Q, hQi, hQ, hQb⟩ :=
    P.exists_polygon_finitePL_image hP hPi hu hsub (hui.mono hsub)
  have hlink : (L.link (q v)).space = q '' (K.link v).space :=
    hq.embeddedImage_link_space hi hv
  have hlinksub : (K.link v).space ⊆ K.space :=
    SimplicialComplex.space_subset_of_le (show K.link v ≤ K from fun _ hs => hs.1)
  refine ⟨m, Q, hQi, hQ, ?_⟩
  rw [hQb, hPb, hlink]
  exact hi.invFunOn_image hlinksub

/-- Construct protected branch repair with the literal planar parameter
affine on the fixed source refinement. Both original and moved interior
links are constructed as full simple polygons. The same actual endpoint
image is a subcomplex of the ambient image; all old strict signs, exact
zero-face tests, protected faces and general-position alternatives are
retained. This supplies branch/link identification data, not the old
crossed-germ signs or a selected-arc tube. See Dehn039 sections3--4. -/
theorem exists_parameterized_protected_branch_repair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (hP₀P : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (hfront : P.space ∩ frontier J.space ⊆ P₀.space)
    (q : E → ℝ × ℝ) (hq : FinitePiecewiseAffineOn q P.space)
    (hqi : InjOn q P.space)
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0) :
    ∃ R K K₀ L : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision J ∧ K ≤ R ∧ K.space = P.space ∧
      K.AffineOnFaces q ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {x | ell x = 0} ∧
      (∀ v ∈ K.vertices, q v ∈ interior (q '' P.space) →
        ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
          Q.HasSimplicialEdges ∧ Q.boundary ℝ = (K.link v).space) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ R.vertices, ell v ≠ 0 → δ ≤ |ell v|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
          R.AffineOnFaces (H.map 1) ∧
          (∀ v ∈ R.vertices, ell v ≠ 0 → ∀ t,
            |ell (H.map t v) - ell v| < |ell v| / 2 ∧
              (0 < ell (H.map t v) ↔ 0 < ell v) ∧
              (ell (H.map t v) < 0 ↔ ell v < 0)) ∧
          (∀ v ∈ K.vertices,
            ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0) ∧
          (∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
            s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0) ∧
          (∀ s ∈ K.faces, s ∉ K₀.faces → ∀ t ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
                (convexHull ℝ (t : Set E))) ∧
          ∃ B A : SimplicialComplex ℝ E,
            B.faces.Finite ∧ B.space = J.space ∧ A ≤ B ∧
            A.space = H.map 1 '' P.space ∧ K₀ ≤ A ∧
            A.AffineOnFaces (q ∘ (H.map 1).symm) ∧
            InjOn (q ∘ (H.map 1).symm) A.space ∧
            (∀ v ∈ K.vertices,
              (A.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
              (A.closedStar (H.map 1 v)).space = H.map 1 '' (K.closedStar v).space) ∧
            ∀ v ∈ K.vertices, q v ∈ interior (q '' P.space) →
              ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
                Q.HasSimplicialEdges ∧ Q.boundary ℝ = (A.link (H.map 1 v)).space := by
  classical
  obtain ⟨u, ⟨T, hT, hTJ, huT⟩, huq, _, _⟩ :=
    hq.exists_supported_extension J hJ hPJ isOpen_univ (subset_univ _)
  obtain ⟨N, hN, hNJ, hNT⟩ := J.exists_common_finite_subdivision T hJ hT hTJ.symm
  have huN : N.AffineOnFaces u := hNT.affineOnFaces huT
  have hNs : N.space = J.space := hNJ.space_eq
  have hrepair := exists_protected_branch_repair N P P₀ hN hP hP₀
    (hNs.symm ▸ hcv) hP₀P (fun x hx => hNs.symm.subset (hPJ hx))
    (by simpa only [hNs] using hfront) ell hell
  rw [hNs] at hrepair
  obtain ⟨R, K, K₀, L, hR, hRN, hKR, hKs, hK₀K, hK₀s, hfull,
    hL, hLs, δ, hδ, hmargin, hmotions⟩ := hrepair
  have hK : K.faces.Finite := hR.subset hKR
  have hqK : K.AffineOnFaces q :=
    (show K.AffineOnFaces u from fun s hs =>
      (hRN.affineOnFaces huN) s (hKR hs)).congr
        (fun x hx => huq (hKs.subset hx))
  have hqiK : InjOn q K.space := hqi.mono hKs.subset
  have hlinks (v : E) (hv : v ∈ K.vertices)
      (hvint : q v ∈ interior (q '' P.space)) :
      ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
        Q.HasSimplicialEdges ∧ Q.boundary ℝ = (K.link v).space :=
    exists_link_polygon_of_affine_parameter K hK hqK hqiK hv (by rwa [hKs])
  refine ⟨R, K, K₀, L, hR, hRN.trans hNJ, hKR, hKs, hqK, hK₀K,
    hK₀s, hfull, hL, hLs, hlinks, δ, hδ, hmargin, ?_⟩
  intro ε hε
  obtain ⟨H, hH, hsigns, hzeros, hfaces, _, hposition⟩ := hmotions ε hε
  have hHK : K.AffineOnFaces (H.map 1) := fun s hs => hH s (hKR hs)
  have hHiR : InjOn (H.map 1) R.space := (H.map 1).injective.injOn
  have hHiK : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let B := hH.embeddedImage hHiR
  let A := hHK.embeddedImage hHiK
  have hB : B.faces.Finite := hH.embeddedImage_finite hHiR hR
  have hBs : B.space = J.space := by
    rw [hH.embeddedImage_space hHiR, (hRN.trans hNJ).space_eq, H.carrier 1]
  have hAB : A ≤ B := by
    intro s hs
    change s ∈ (hHK.embeddedImage hHiK).faces at hs
    change s ∈ (hH.embeddedImage hHiR).faces
    rw [hHK.embeddedImage_faces hHiK] at hs
    rw [hH.embeddedImage_faces hHiR]
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨t, hKR ht, rfl⟩
  have hAs : A.space = H.map 1 '' P.space := by
    rw [hHK.embeddedImage_space hHiK, hKs]
  have hprotected : K₀ ≤ A := hHK.protected_le_embeddedImage hHiK hK₀K
    (fun x hx => H.fixed_protected 1 x (hK₀s.subset hx))
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ => (H.map 1).symm_apply_apply x
  have hparam : A.AffineOnFaces (q ∘ (H.map 1).symm) :=
    hHK.comp_inverse_on_embeddedImage hqK hHiK hleft
  have hparami : InjOn (q ∘ (H.map 1).symm) A.space :=
    hHK.injOn_comp_inverse_on_embeddedImage hHiK hqiK hleft
  have hparameterImage : (q ∘ (H.map 1).symm) '' A.space = q '' P.space := by
    rw [hAs, image_image]
    congr 1
    funext x
    exact congrArg q ((H.map 1).symm_apply_apply x)
  refine ⟨H, hH, hsigns, hzeros, hfaces, hposition, B, A,
    hB, hBs, hAB, hAs, hprotected, hparam, hparami, ?_, ?_⟩
  · intro v hv
    exact ⟨hHK.embeddedImage_link_space hHiK hv,
      hHK.embeddedImage_closedStar_space hHiK hv⟩
  · intro v hv hvint
    have hvA : H.map 1 v ∈ A.vertices := by
      rw [hHK.embeddedImage_vertices hHiK]
      exact ⟨v, hv, rfl⟩
    apply exists_link_polygon_of_affine_parameter A (hB.subset hAB) hparam hparami hvA
    change q ((H.map 1).symm (H.map 1 v)) ∈ interior ((q ∘ (H.map 1).symm) '' A.space)
    rw [(H.map 1).symm_apply_apply, hparameterImage]
    exact hvint

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FinitePLEqualityLoci
section
/-!
# Exact finite polyhedra for finite PL equality loci

Pull back finite affine inequalities on every actual affine source
piece and take their exact finite union. Fibers and equality loci
on products follow without injectivity or a dimension assertion.
These are the closed local pieces of the actual double relation
in Dehn032, section7. See Hudson1969, pp.12--19.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite affine inequalities pull back to an exact finite
polyhedron under a finite PL map on its entire stated source.
Empty pieces and constant formulas are allowed. See Dehn032,
section7, and Hudson pp.12--19. -/
theorem FinitePiecewiseAffineOn.exists_finite_halfspace_preimage
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (H : Finset (F →ᵃ[ℝ] ℝ)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = S ∩ {x | ∀ A ∈ H, A (f x) ≤ 0} := by
  classical
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  let : Finite K.faces := hK.to_subtype
  have hpiece (s : K.faces) : ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.space = convexHull ℝ (s.val : Set E) ∩
        {x | ∀ A ∈ H, A (f x) ≤ 0} := by
    obtain ⟨a, ha⟩ := hfaces s.val s.property
    obtain ⟨Hsource, hHsource⟩ :=
      s.val.exists_affine_halfspaces_convexHull (K.indep s.property)
    have hcompact := s.val.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨C, hC, hCs⟩ :=
      hcompact.exists_finite_triangulation_of_halfspaces Hsource hHsource
    let pull := H.image (fun A => A.comp a.toAffineMap)
    obtain ⟨L, hL, hLs⟩ := C.exists_finite_triangulation_inter_halfspaces hC pull
    refine ⟨L, hL, hLs.trans ?_⟩
    rw [hCs]
    ext x
    constructor
    · rintro ⟨hx, hconstraints⟩
      refine ⟨hx, fun A hA => ?_⟩
      have h := hconstraints (A.comp a.toAffineMap)
        (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
      change A (a x) ≤ 0 at h
      rwa [← ha hx] at h
    · rintro ⟨hx, hconstraints⟩
      refine ⟨hx, ?_⟩
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      change A (a x) ≤ 0
      rw [← ha hx]
      exact hconstraints A hA
  choose L hL hLs using hpiece
  obtain ⟨J, hJ, hJs, _⟩ :=
    SimplicialComplex.exists_finite_triangulation_iUnion L hL
  refine ⟨J, hJ, hJs.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    rw [hLs s] at hs
    exact ⟨K.convexHull_subset_space s.property hs.1, hs.2⟩
  · rintro ⟨hx, hconstraints⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    refine mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    rw [hLs]
    exact ⟨hxs, hconstraints⟩

/-- Every full fiber of a finite PL map has an exact finite
triangulation, including empty and positive-dimensional fibers.
See Dehn032, section7, and Hudson pp.12--19. -/
theorem FinitePiecewiseAffineOn.exists_finite_fiber_complex
    [FiniteDimensional ℝ F] {f : E → F} {S : Set E}
    (hf : FinitePiecewiseAffineOn f S) (c : F) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = S ∩ {x | f x = c} := by
  classical
  obtain ⟨H, hH⟩ := ({c} : Finset F).exists_affine_halfspaces_convexHull
    (affineIndependent_of_subsingleton ℝ _)
  have hconstraints (x : E) : (∀ A ∈ H, A (f x) ≤ 0) ↔ f x = c := by
    change f x ∈ {y | ∀ A ∈ H, A y ≤ 0} ↔ f x = c
    rw [← hH]
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
  obtain ⟨L, hL, hLs⟩ := hf.exists_finite_halfspace_preimage H
  exact ⟨L, hL, hLs.trans (by ext x; simp only [mem_inter_iff,
    mem_ofPred_eq, hconstraints])⟩

/-- The complete equality locus of two finite PL maps on their
product source is an actual finite polyhedron. Distinctness is
not imposed here; disjoint local source patches supply it in
the double-relation construction. See Dehn032, section7. -/
theorem FinitePiecewiseAffineOn.exists_finite_product_equalizer
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : E → G} {g : F → G} {S : Set E} {T : Set F}
    (hf : FinitePiecewiseAffineOn f S) (hg : FinitePiecewiseAffineOn g T) :
    ∃ L : SimplicialComplex ℝ (E × F), L.faces.Finite ∧
      L.space = {z | z.1 ∈ S ∧ z.2 ∈ T ∧ f z.1 = g z.2} := by
  let difference : G × G →ᴬ[ℝ] G :=
    (ContinuousLinearMap.fst ℝ G G - ContinuousLinearMap.snd ℝ G G).toContinuousAffineMap
  have hdiff := (hf.prodMap hg).postcomp difference
  obtain ⟨L, hL, hLs⟩ := hdiff.exists_finite_fiber_complex 0
  refine ⟨L, hL, hLs.trans ?_⟩
  ext z
  change ((z.1 ∈ S ∧ z.2 ∈ T) ∧ f z.1 - g z.2 = 0) ↔
    z.1 ∈ S ∧ z.2 ∈ T ∧ f z.1 = g z.2
  simp only [sub_eq_zero, and_assoc]

end Geometry
end
