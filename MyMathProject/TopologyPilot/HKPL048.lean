-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL036
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL040
import MyMathProject.TopologyPilot.HKPL041
import MyMathProject.TopologyPilot.HKPL044
import MyMathProject.TopologyPilot.HKPL045
import MyMathProject.TopologyPilot.HKPL047

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ResolutionTubeFibers
section
set_option maxHeartbeats 1200000
/-!
# Target fibers inside the original complete tube

The full old tube preimage and the actual source contacts determine which
retained points can meet a replacement strip. Tube injectivity then reduces
target equalities to the literal polygonal coordinate formulas.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- The complete negative arm with its original longitudinal parameter. -/
def minusArmPoint (t : I01) : source := ⟨(t, -1), t.property, by norm_num⟩

/-- The complete positive arm with its original longitudinal parameter. -/
def plusArmPoint (t : I01) : source := ⟨(t, 1), t.property, by norm_num⟩

theorem minusArmPoint_injective : Function.Injective minusArmPoint := by
  intro s t h
  exact Subtype.ext (congrArg (fun x : source ↦ x.val.1) h)

theorem plusArmPoint_injective : Function.Injective plusArmPoint := by
  intro s t h
  exact Subtype.ext (congrArg (fun x : source ↦ x.val.1) h)

/-- Restrict the original full tube-preimage identity to any retained piece. -/
theorem retained_tube_preimage
    {E X : Type*} {S A B0 B1 W0 W1 : Set E} {f : E → X} {U : Set X}
    (hfull : S ∩ f ⁻¹' U = B0 ∪ B1) (hAS : A ⊆ S)
    (h0 : A ∩ B0 = W0) (h1 : A ∩ B1 = W1) :
    A ∩ f ⁻¹' U = W0 ∪ W1 := by
  calc
    A ∩ f ⁻¹' U = A ∩ (S ∩ f ⁻¹' U) := by rw [← inter_assoc, inter_eq_left.mpr hAS]
    _ = A ∩ (B0 ∪ B1) := by rw [hfull]
    _ = W0 ∪ W1 := by rw [inter_union_distrib_left, h0, h1]

/-- Each replacement parametrization remains injective in the actual embedded tube. -/
theorem replacement_target_injective {X : Type*} {τ : C3 → X}
    (hτ : InjOn τ tube) {b : ℝ} (hb : b ≤ 1) (positive : Bool) :
    Function.Injective (fun p : source ↦ τ (strip b positive p)) ∧
      Function.Injective (fun p : source ↦ τ (alternate b positive p)) := by
  constructor
  · intro p q h
    exact Subtype.ext ((embedding_maps b positive).1.injective
      (hτ ((mapsTo_tube hb positive).1 p.property)
        ((mapsTo_tube hb positive).1 q.property) h))
  · intro p q h
    exact Subtype.ext ((embedding_maps b positive).2.injective
      (hτ ((mapsTo_tube hb positive).2 p.property)
        ((mapsTo_tube hb positive).2 q.property) h))

/-- The two actual alternate replacement strips have disjoint target images. -/
theorem alternate_target_disjoint {X : Type*} {τ : C3 → X}
    (hτ : InjOn τ tube) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Disjoint (range (fun p : source ↦ τ (alternate b false p)))
      (range (fun p : source ↦ τ (alternate b true p))) := by
  apply disjoint_left.mpr
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have heq := hτ ((mapsTo_tube hb1 true).2 q.property)
    ((mapsTo_tube hb1 false).2 p.property) hq
  exact disjoint_left.mp (separated_pairs hb0).2.2 ⟨q, rfl⟩ ⟨p, heq.symm⟩

/-- A retained piece with a single tube contact meets an embedded replacement
only along the prescribed whole arm, with its unique original parameter. -/
theorem retained_replacement_fiber
    {E X Y : Type*} {A : Set E} {f : E → X} {τ : C3 → X}
    {r : Y → C3} {p : I01 → E} {arm : I01 → Y}
    (hpre : A ∩ f ⁻¹' (τ '' tube) = range p)
    (hr : ∀ y, r y ∈ tube) (hinj : Function.Injective (τ ∘ r))
    (harm : Function.Injective arm) (hp : ∀ t, f (p t) = τ (r (arm t)))
    (x : A) (y : Y) : f x = τ (r y) ↔
    ∃! t : I01, (x : E) = p t ∧ y = arm t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩
    have hy : arm t = y := hinj ((hp t).symm.trans ((congrArg f ht).trans h))
    exact ⟨t, ⟨ht.symm, hy.symm⟩, fun u hu ↦ harm (hu.2.symm.trans hy.symm)⟩
  · rintro ⟨t, ht, _⟩
    rw [ht.1, ht.2, hp]

/-- A retained piece with no old tube contact cannot meet any replacement. -/
theorem retained_replacement_ne
    {E X Y : Type*} {A : Set E} {f : E → X} {τ : C3 → X} {r : Y → C3}
    (hpre : A ∩ f ⁻¹' (τ '' tube) = ∅) (hr : ∀ y, r y ∈ tube)
    (x : A) (y : Y) : f x ≠ τ (r y) := by
  intro h
  exact Set.notMem_empty _ (hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩)

/-- The second contact of a middle piece is excluded by the actual target
separation of the two replacement strips. -/
theorem retained_two_replacement_fiber
    {E X Y Y' : Type*} {A : Set E} {f : E → X} {τ : C3 → X}
    {r : Y → C3} {r' : Y' → C3} {p q : I01 → E}
    {arm : I01 → Y} {arm' : I01 → Y'}
    (hpre : A ∩ f ⁻¹' (τ '' tube) = range p ∪ range q)
    (hr : ∀ y, r y ∈ tube) (hinj : Function.Injective (τ ∘ r))
    (harm : Function.Injective arm) (hp : ∀ t, f (p t) = τ (r (arm t)))
    (hq : ∀ t, f (q t) = τ (r' (arm' t)))
    (hdisj : Disjoint (range (τ ∘ r)) (range (τ ∘ r')))
    (x : A) (y : Y) : f x = τ (r y) ↔
    ∃! t : I01, (x : E) = p t ∧ y = arm t := by
  constructor
  · intro h
    rcases hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩ with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hy : arm t = y := hinj ((hp t).symm.trans ((congrArg f ht).trans h))
      exact ⟨t, ⟨ht.symm, hy.symm⟩, fun u hu ↦ harm (hu.2.symm.trans hy.symm)⟩
    · exact False.elim (disjoint_left.mp hdisj ⟨y, rfl⟩
        ⟨arm' t, (hq t).symm.trans ((congrArg f ht).trans h)⟩)
  · rintro ⟨t, ht, _⟩
    rw [ht.1, ht.2, hp]

/-- A single retained contact on the other replacement has disjoint target image. -/
theorem retained_opposite_replacement_ne
    {E X Y Y' : Type*} {A : Set E} {f : E → X} {τ : C3 → X}
    {r : Y → C3} {r' : Y' → C3} {q : I01 → E} {arm' : I01 → Y'}
    (hpre : A ∩ f ⁻¹' (τ '' tube) = range q) (hr : ∀ y, r y ∈ tube)
    (hq : ∀ t, f (q t) = τ (r' (arm' t)))
    (hdisj : Disjoint (range (τ ∘ r)) (range (τ ∘ r')))
    (x : A) (y : Y) : f x ≠ τ (r y) := by
  intro h
  obtain ⟨t, ht⟩ := hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩
  exact disjoint_left.mp hdisj ⟨y, rfl⟩
    ⟨arm' t, (hq t).symm.trans ((congrArg f ht).trans h)⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.UpperResolutionSourceFibers
section
set_option maxHeartbeats 1200000
/-!
# All pairwise source fibers of the normalized upper resolution

The actual normalized copies identify only the two prescribed whole arms.
The two old exterior disks stay disjoint. These statements concern source
points of the same normalized map, before its target double curves are counted.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.UpperResolutionSources

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1

variable {EA EC X : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {SA : Set EA} {SC : Set EC} {Sstrip : Set P2}
  {pA : I01 → EA} {pC : I01 → EC} {pminus pplus : I01 → Sstrip}
  {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
  (s : UpperResolutionSources SA SC Sstrip pA pC pminus pplus fA fS fC g)

/-- The first attaching fiber survives the whole second attachment and normalization. -/
theorem left_middle_eq_iff (x : SA) (y : Sstrip) :
    s.jA x = s.jS y ↔ ∃! t : I01, (x : EA) = pA t ∧ y = pminus t := by
  have heq : s.jA x = s.jS y ↔ (s.nA x : P2) = s.nS y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      have h2 := (rightDiskCopy_isEmbedding s.m).injective h1
      exact congrArg Subtype.val h2
    · intro h
      have h1 : rightDiskCopy s.nA x = leftDiskCopy s.nS y := Subtype.ext h
      exact congrArg (fun z ↦ (s.H.symm (rightDiskCopy s.m z) : V2)) h1
  exact heq.trans (s.fiberAS x y)

/-- The second attaching fiber identifies exactly the complete opposite arm. -/
theorem middle_right_eq_iff (y : Sstrip) (z : SC) :
    s.jS y = s.jC z ↔ ∃! t : I01, y = pplus t ∧ (z : EC) = pC t := by
  have heq : s.jS y = s.jC z ↔
      (s.m (leftDiskCopy s.nS y) : P2) = s.nC z := by
    constructor
    · intro h
      exact congrArg Subtype.val (s.H.symm.injective (Subtype.ext h))
    · intro h
      exact congrArg (fun z ↦ (s.H.symm z : V2)) (Subtype.ext h)
  rw [heq, s.fiberC]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨s.nS.injective (Subtype.ext h), hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨rfl, hz⟩

/-- Distinct strip arms prevent an identification of the two old exterior copies. -/
theorem disjoint_outer (harms : Disjoint (range pminus) (range pplus)) :
    Disjoint (range s.jA) (range s.jC) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨x, rfl⟩ ⟨z, hz⟩
  have houter : (s.m (rightDiskCopy s.nA x) : P2) = s.nC z :=
    congrArg Subtype.val (s.H.symm.injective (Subtype.ext hz.symm))
  obtain ⟨t, ht, _⟩ := (s.fiberC (rightDiskCopy s.nA x) z).mp houter
  obtain ⟨u, hu, _⟩ := (s.fiberAS x (pplus t)).mp ht.1
  exact Set.disjoint_left.mp harms ⟨u, hu.2.symm⟩ ⟨t, rfl⟩

end PoincareMT.M76.Dehn.UpperResolutionSources
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.UpperResolutionTargetFibers
section
set_option maxHeartbeats 1200000
/-!
# No new target fibers in the normalized upper resolution

The original full tube preimage and the retained source contacts force every
target equality involving the new strip to be an actual prescribed source
identification. All distinct target fibers therefore remain on old pieces.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Every point of the complete new strip has a singleton target fiber in
the actual normalized disk, including its prescribed attaching arms. -/
theorem upper_strip_target_fiber
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pC : I01 → E}
    (s : UpperResolutionSources A C source pA pC minusArmPoint plusArmPoint
      f (τ ∘ strip (1 / 4) true) f g)
    (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = B0 ∪ B1) (hAS : A ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (y : source) {z : V2} (hz : z ∈ D) :
    g z = g (s.jS y) ↔ z = s.jS y := by
  constructor
  · intro h
    have hinj := (replacement_target_injective hτ (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      true).1
    have hAtube : A ∩ f ⁻¹' (τ '' tube) = range pA := by
      simpa only [union_empty] using retained_tube_preimage hfull hAS hA0 hA1
    have hCtube : C ∩ f ⁻¹' (τ '' tube) = range pC := by
      simpa only [empty_union] using retained_tube_preimage hfull hCS hC0 hC1
    have hkeepA (x : A) : g (s.jA x) = f x := s.keepA x
    have hkeepS (x : source) : g (s.jS x) = τ (strip (1 / 4) true x) := s.keepS x
    have hkeepC (x : C) : g (s.jC x) = f x := s.keepC x
    rcases s.cover.symm.subset hz with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · rw [hkeepA, hkeepS] at h
      have hx : (x : E) ∈ A ∩ f ⁻¹' (τ '' tube) :=
        ⟨x.property, ⟨strip (1 / 4) true y,
          (mapsTo_tube (by norm_num : (1 / 4 : ℝ) ≤ 1) true).1 y.property, h.symm⟩⟩
      obtain ⟨t, ht⟩ := hAtube.subset hx
      have hy : minusArmPoint t = y := hinj (by
        change τ (strip (1 / 4) true ((t : ℝ), -1)) = τ (strip (1 / 4) true y)
        rw [(arm_endpoints (by norm_num : (1 / 4 : ℝ) < 1) (t : ℝ)).1, ← hA, ht]
        exact h)
      apply (s.left_middle_eq_iff x y).mpr
      exact ⟨t, ⟨ht.symm, hy.symm⟩,
        fun u hu ↦ minusArmPoint_injective (hu.2.symm.trans hy.symm)⟩
    · rw [hkeepS, hkeepS] at h
      exact congrArg s.jS (hinj h)
    · rw [hkeepC, hkeepS] at h
      have hx : (x : E) ∈ C ∩ f ⁻¹' (τ '' tube) :=
        ⟨x.property, ⟨strip (1 / 4) true y,
          (mapsTo_tube (by norm_num : (1 / 4 : ℝ) ≤ 1) true).1 y.property, h.symm⟩⟩
      obtain ⟨t, ht⟩ := hCtube.subset hx
      have hy : plusArmPoint t = y := hinj (by
        change τ (strip (1 / 4) true ((t : ℝ), 1)) = τ (strip (1 / 4) true y)
        rw [(arm_endpoints (by norm_num : (1 / 4 : ℝ) < 1) (t : ℝ)).2.1, ← hC, ht]
        exact h)
      apply Eq.symm
      apply (s.middle_right_eq_iff y x).mpr
      exact ⟨t, ⟨hy.symm, ht.symm⟩,
        fun u hu ↦ plusArmPoint_injective (hu.1.symm.trans hy.symm)⟩
  · rintro rfl
    rfl

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.RetainedDoubleRelation
section
set_option maxHeartbeats 1200000
/-!
# Exact transport of retained target double relations

Join actual copies of disjoint old source pieces. Once all other source
points have singleton target fibers, the whole new double relation is
exactly the image of the old relation restricted to the retained source.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- The actual copy map on the disjoint union of two retained old subsets. -/
noncomputable def joinSourceCopies {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) : (A ∪ B : Set E) → Y := by
  classical
  exact Sum.elim jA jB ∘ Equiv.Set.union hAB

theorem joinSourceCopies_left {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) (x : (A ∪ B : Set E)) (hx : (x : E) ∈ A) :
    joinSourceCopies hAB jA jB x = jA ⟨x, hx⟩ := by
  classical
  simp only [joinSourceCopies, Function.comp_apply, Equiv.Set.union_apply_left hAB hx,
    Sum.elim_inl]

theorem joinSourceCopies_right {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) (x : (A ∪ B : Set E)) (hx : (x : E) ∈ B) :
    joinSourceCopies hAB jA jB x = jB ⟨x, hx⟩ := by
  classical
  simp only [joinSourceCopies, Function.comp_apply, Equiv.Set.union_apply_right hAB hx,
    Sum.elim_inr]

theorem joinSourceCopies_range {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) :
    range (joinSourceCopies hAB jA jB) = range jA ∪ range jB := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rcases x.property with hx | hx
    · exact Or.inl ⟨⟨x, hx⟩, (joinSourceCopies_left hAB jA jB x hx).symm⟩
    · exact Or.inr ⟨⟨x, hx⟩, (joinSourceCopies_right hAB jA jB x hx).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨⟨x, Or.inl x.property⟩, joinSourceCopies_left hAB jA jB _ x.property⟩
    · exact ⟨⟨x, Or.inr x.property⟩, joinSourceCopies_right hAB jA jB _ x.property⟩

theorem joinSourceCopies_injective {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) {jA : A → Y} {jB : B → Y}
    (hA : Function.Injective jA) (hB : Function.Injective jB)
    (himages : Disjoint (range jA) (range jB)) :
    Function.Injective (joinSourceCopies hAB jA jB) := by
  intro x y h
  rcases x.property with hx | hx <;> rcases y.property with hy | hy
  · rw [joinSourceCopies_left hAB jA jB x hx, joinSourceCopies_left hAB jA jB y hy] at h
    exact Subtype.ext (congrArg (fun z : A ↦ (z : E)) (hA h))
  · rw [joinSourceCopies_left hAB jA jB x hx, joinSourceCopies_right hAB jA jB y hy] at h
    exact False.elim (disjoint_left.mp himages ⟨⟨x, hx⟩, rfl⟩ ⟨⟨y, hy⟩, h.symm⟩)
  · rw [joinSourceCopies_right hAB jA jB x hx, joinSourceCopies_left hAB jA jB y hy] at h
    exact False.elim (disjoint_left.mp himages ⟨⟨y, hy⟩, h.symm⟩ ⟨⟨x, hx⟩, rfl⟩)
  · rw [joinSourceCopies_right hAB jA jB x hx, joinSourceCopies_right hAB jA jB y hy] at h
    exact Subtype.ext (congrArg (fun z : B ↦ (z : E)) (hB h))

theorem joinSourceCopies_target {E Y X : Type*} {A B : Set E}
    (hAB : Disjoint A B) {jA : A → Y} {jB : B → Y} {f : E → X} {g : Y → X}
    (hA : ∀ x : A, g (jA x) = f x) (hB : ∀ x : B, g (jB x) = f x)
    (x : (A ∪ B : Set E)) : g (joinSourceCopies hAB jA jB x) = f x := by
  rcases x.property with hx | hx
  · rw [joinSourceCopies_left hAB jA jB x hx]
    exact hA ⟨x, hx⟩
  · rw [joinSourceCopies_right hAB jA jB x hx]
    exact hB ⟨x, hx⟩

/-- Exact equality of actual distinct-point relations, without any count
or supplied relation on the newly constructed map. -/
theorem retained_double_relation_eq
    {E Y X : Type*} {K : Set E} {D N : Set Y} {f : E → X} {g : Y → X}
    (j : K → Y) (hj : Function.Injective j)
    (hcover : range j ∪ N = D) (hkeep : ∀ x : K, g (j x) = f x)
    (hsingle : ∀ z ∈ N, ∀ w ∈ D, g w = g z → w = z) :
    {v : Y × Y | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (j v.1, j v.2)) ''
        {v : K × K | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} := by
  ext v
  constructor
  · rintro ⟨hv0, hv1, heq, hne⟩
    have hn0 : v.1 ∉ N := fun hz ↦ hne (hsingle v.1 hz v.2 hv1 heq.symm).symm
    have hn1 : v.2 ∉ N := fun hz ↦ hne (hsingle v.2 hz v.1 hv0 heq)
    obtain ⟨x, hx⟩ := (hcover.symm.subset hv0).resolve_right hn0
    obtain ⟨y, hy⟩ := (hcover.symm.subset hv1).resolve_right hn1
    refine ⟨(x, y), ⟨?_, ?_⟩, Prod.ext hx hy⟩
    · rw [← hkeep, ← hkeep, hx, hy]
      exact heq
    · intro hxy
      exact hne (hx.symm.trans ((congrArg j (Subtype.ext hxy)).trans hy))
  · rintro ⟨⟨x, y⟩, ⟨heq, hne⟩, rfl⟩
    refine ⟨hcover.subset (Or.inl ⟨x, rfl⟩), hcover.subset (Or.inl ⟨y, rfl⟩), ?_, ?_⟩
    · simpa only [hkeep] using heq
    · intro hxy
      exact hne (congrArg Subtype.val (hj hxy))

/-- The actual source double locus is exactly the transported old double
locus restricted to the retained source, including when both are empty. -/
theorem retained_double_locus_eq
    {E Y X : Type*} {K : Set E} {D N : Set Y} {f : E → X} {g : Y → X}
    (j : K → Y) (hj : Function.Injective j)
    (hcover : range j ∪ N = D) (hkeep : ∀ x : K, g (j x) = f x)
    (hsingle : ∀ z ∈ N, ∀ w ∈ D, g w = g z → w = z) :
    {z : Y | z ∈ D ∧ ∃ w ∈ D, g z = g w ∧ z ≠ w} =
      j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} := by
  have hrel := retained_double_relation_eq j hj hcover hkeep hsingle
  ext z
  constructor
  · rintro ⟨hz, w, hw, heq, hne⟩
    obtain ⟨⟨x, y⟩, hxy, hv⟩ := hrel.subset (show
      (z, w) ∈ {v : Y × Y | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2}
      from ⟨hz, hw, heq, hne⟩)
    exact ⟨x, ⟨y, hxy⟩, congrArg Prod.fst hv⟩
  · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
    have hxy := hrel.symm.subset ⟨(x, y), ⟨heq, hne⟩, rfl⟩
    exact ⟨hxy.1, j y, hxy.2.1, hxy.2.2⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.UpperResolutionDoubleRelation
section
set_option maxHeartbeats 1200000
/-!
# Exact retained double relation of the normalized upper candidate

The actual source-copy map on the two retained exterior disks transports
exactly the old distinct-point target relation and its projected double
locus. Every replacement-strip fiber is proved singleton from the original
full tube-preimage equation and prescribed source contacts.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- The complete actual upper double relation and double locus are images
of precisely the old relation restricted to the retained outer disks. -/
theorem upper_retained_double_relation
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pC : I01 → E}
    (s : UpperResolutionSources A C source pA pC minusArmPoint plusArmPoint
      f (τ ∘ strip (1 / 4) true) f g)
    (hAC : Disjoint A C) (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = B0 ∪ B1) (hAS : A ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t)) :
    let j := joinSourceCopies hAC s.jA s.jC
    Function.Injective j ∧ range j = range s.jA ∪ range s.jC ∧
      (∀ x : (A ∪ C : Set E), g (j x) = f x) ∧
      {v : V2 × V2 | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : (A ∪ C : Set E) × (A ∪ C : Set E) ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} ∧
      {z : V2 | z ∈ D ∧ ∃ w ∈ D, g z = g w ∧ z ≠ w} =
        j '' {x : (A ∪ C : Set E) | ∃ y : (A ∪ C : Set E), f x = f y ∧ (x : E) ≠ y} := by
  let j := joinSourceCopies hAC s.jA s.jC
  have harms : Disjoint (range minusArmPoint) (range plusArmPoint) := by
    apply disjoint_left.mpr
    rintro z ⟨u, rfl⟩ ⟨v, hv⟩
    have hbad := congrArg (fun x : source ↦ x.val.2) hv
    norm_num [minusArmPoint, plusArmPoint] at hbad
  have hj : Function.Injective j := joinSourceCopies_injective hAC
    s.embeddings.1.injective s.embeddings.2.2.injective (s.disjoint_outer harms)
  have hrange : range j = range s.jA ∪ range s.jC := joinSourceCopies_range hAC _ _
  have hkeep (x : (A ∪ C : Set E)) : g (j x) = f x :=
    joinSourceCopies_target hAC s.keepA s.keepC x
  have hcover : range j ∪ range s.jS = D := by
    rw [hrange, ← s.cover]
    ac_rfl
  have hsingle : ∀ z ∈ range s.jS, ∀ w ∈ D, g w = g z → w = z := by
    rintro z ⟨y, rfl⟩ w hw h
    exact (upper_strip_target_fiber s hτ hfull hAS hCS hA0 hA1 hC0 hC1 hA hC y hw).mp h
  exact ⟨hj, hrange, hkeep, retained_double_relation_eq j hj hcover hkeep hsingle,
    retained_double_locus_eq j hj hcover hkeep hsingle⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.AlternateResolutionSourceFibers
section
set_option maxHeartbeats 1200000
/-!
# The four normalized alternate source seams

All four complete prescribed attaching intervals retain their unique original
parameters through the actual subsequent attachments and normalization.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.AlternateResolutionSources

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

variable {EA EM EC X : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {SA : Set EA} {SM : Set EM} {SC : Set EC} {Sstrip : Set P2}
  {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
  {pminus pplus : I01 → Sstrip}
  {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
  {g : V2 → X}
  (s : AlternateResolutionSources SA SM SC Sstrip pA pL pR pC pminus pplus
    fA fL fM fR fC g)

theorem A_left_eq_iff (x : SA) (y : Sstrip) :
    s.jA x = s.jL y ↔ ∃! t : I01, (x : EA) = pA t ∧ y = pplus t := by
  have heq : s.jA x = s.jL y ↔ (s.nA x : P2) = s.nL y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      have h2 := (rightDiskCopy_isEmbedding s.mR).injective h1
      have h3 := (rightDiskCopy_isEmbedding s.nAML).injective h2
      exact congrArg Subtype.val ((rightDiskCopy_isEmbedding s.mL).injective h3)
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm (rightDiskCopy s.mR
        (rightDiskCopy s.nAML (rightDiskCopy s.mL z))) : V2)) (Subtype.ext h)
  exact heq.trans (s.fiberAL x y)

theorem left_middle_eq_iff (x : Sstrip) (y : SM) :
    s.jL x = s.jM y ↔ ∃! t : I01, x = pminus t ∧ (y : EM) = pL t := by
  have heq : s.jL x = s.jM y ↔ (s.mL (leftDiskCopy s.nL x) : P2) = s.nM y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      have h2 := (rightDiskCopy_isEmbedding s.mR).injective h1
      exact congrArg Subtype.val ((rightDiskCopy_isEmbedding s.nAML).injective h2)
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm (rightDiskCopy s.mR
        (rightDiskCopy s.nAML z)) : V2)) (Subtype.ext h)
  rw [heq, s.fiberM]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨s.nL.injective (Subtype.ext h), hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩

theorem middle_right_eq_iff (x : SM) (y : Sstrip) :
    s.jM x = s.jR y ↔ ∃! t : I01, (x : EM) = pR t ∧ y = pminus t := by
  have heq : s.jM x = s.jR y ↔ (s.nAML (leftDiskCopy s.nM x) : P2) = s.nR y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      exact congrArg Subtype.val ((rightDiskCopy_isEmbedding s.mR).injective h1)
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm (rightDiskCopy s.mR z) : V2)) (Subtype.ext h)
  rw [heq, s.fiberR]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨congrArg Subtype.val (s.nM.injective (Subtype.ext h)), hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨congrArg (fun z : SM ↦ (s.nM z : P2)) (Subtype.ext h), hy⟩

theorem right_C_eq_iff (x : Sstrip) (y : SC) :
    s.jR x = s.jC y ↔ ∃! t : I01, x = pplus t ∧ (y : EC) = pC t := by
  have heq : s.jR x = s.jC y ↔ (s.mR (leftDiskCopy s.nR x) : P2) = s.nC y := by
    constructor
    · intro h
      exact congrArg Subtype.val (s.H.symm.injective (Subtype.ext h))
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm z : V2)) (Subtype.ext h)
  rw [heq, s.fiberC]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨s.nR.injective (Subtype.ext h), hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩

theorem disjoint_A_middle (harms : Disjoint (range pminus) (range pplus)) :
    Disjoint (range s.jA) (range s.jM) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := s.H.symm.injective (Subtype.ext hy.symm)
  have h2 := (rightDiskCopy_isEmbedding s.mR).injective h1
  have h3 := congrArg Subtype.val ((rightDiskCopy_isEmbedding s.nAML).injective h2)
  obtain ⟨t, ht, _⟩ := (s.fiberM (rightDiskCopy s.nA x) y).mp h3
  obtain ⟨u, hu, _⟩ := (s.fiberAL x (pminus t)).mp ht.1
  exact disjoint_left.mp harms ⟨t, rfl⟩ ⟨u, hu.2.symm⟩

theorem disjoint_A_C (harms : Disjoint (range pminus) (range pplus)) :
    Disjoint (range s.jA) (range s.jC) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := congrArg Subtype.val (s.H.symm.injective (Subtype.ext hy.symm))
  obtain ⟨t, ht, _⟩ := (s.fiberC
    (rightDiskCopy s.nAML (rightDiskCopy s.mL (rightDiskCopy s.nA x))) y).mp h1
  obtain ⟨u, hu, _⟩ := (s.fiberR
    (rightDiskCopy s.mL (rightDiskCopy s.nA x)) (pplus t)).mp ht.1
  exact disjoint_left.mp harms ⟨u, hu.2.symm⟩ ⟨t, rfl⟩

theorem disjoint_middle_C (harms : Disjoint (range pminus) (range pplus)) :
    Disjoint (range s.jM) (range s.jC) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := congrArg Subtype.val (s.H.symm.injective (Subtype.ext hy.symm))
  obtain ⟨t, ht, _⟩ := (s.fiberC (rightDiskCopy s.nAML (leftDiskCopy s.nM x)) y).mp h1
  obtain ⟨u, hu, _⟩ := (s.fiberR (leftDiskCopy s.nM x) (pplus t)).mp ht.1
  exact disjoint_left.mp harms ⟨u, hu.2.symm⟩ ⟨t, rfl⟩

end PoincareMT.M76.Dehn.AlternateResolutionSources
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.AlternateResolutionTargetFibers
section
set_option maxHeartbeats 1200000
/-!
# No new target fibers in the alternate resolution

The full old tube-preimage equation and exact exterior contacts identify all
retained/replacement target contacts. Each whole replacement strip has only
singleton fibers in the same normalized candidate.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Both complete alternate strips have singleton target fibers, derived
from the original tube preimage and all six actual source contacts. -/
theorem alternate_strip_target_fibers
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A M C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pL pR pC : I01 → E}
    (s : AlternateResolutionSources A M C source pA pL pR pC minusArmPoint plusArmPoint
      f (τ ∘ alternate (1 / 4) false) f (τ ∘ alternate (1 / 4) true) f g)
    (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = B0 ∪ B1)
    (hAS : A ⊆ S) (hMS : M ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hM0 : M ∩ B0 = range pR) (hM1 : M ∩ B1 = range pL)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (y : source) {z : V2} (hz : z ∈ D) :
    (g z = g (s.jL y) ↔ z = s.jL y) ∧ (g z = g (s.jR y) ↔ z = s.jR y) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hinjL := (replacement_target_injective hτ hb.le false).2
  have hinjR := (replacement_target_injective hτ hb.le true).2
  have hsep := alternate_target_disjoint hτ (by norm_num : (0 : ℝ) < 1 / 4) hb.le
  have hmL (y : source) : alternate (1 / 4) false y ∈ tube :=
    (mapsTo_tube hb.le false).2 y.property
  have hmR (y : source) : alternate (1 / 4) true y ∈ tube :=
    (mapsTo_tube hb.le true).2 y.property
  have hAtube : A ∩ f ⁻¹' (τ '' tube) = range pA := by
    simpa only [union_empty] using retained_tube_preimage hfull hAS hA0 hA1
  have hCtube : C ∩ f ⁻¹' (τ '' tube) = range pC := by
    simpa only [empty_union] using retained_tube_preimage hfull hCS hC0 hC1
  have hMtube : M ∩ f ⁻¹' (τ '' tube) = range pL ∪ range pR := by
    simpa only [union_comm] using retained_tube_preimage hfull hMS hM0 hM1
  have hAc (t : I01) : f (pA t) = τ (alternate (1 / 4) false (plusArmPoint t)) := by
    simpa only [plusArmPoint, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.2] using hA t
  have hLc (t : I01) : f (pL t) = τ (alternate (1 / 4) false (minusArmPoint t)) := by
    simpa only [minusArmPoint, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.1] using hL t
  have hRc (t : I01) : f (pR t) = τ (alternate (1 / 4) true (minusArmPoint t)) := by
    simpa only [minusArmPoint, (arm_endpoints hb (t : ℝ)).2.2.2.2.1] using hR t
  have hCc (t : I01) : f (pC t) = τ (alternate (1 / 4) true (plusArmPoint t)) := by
    simpa only [plusArmPoint, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.1] using hC t
  have hAL := retained_replacement_fiber hAtube hmL hinjL plusArmPoint_injective hAc
  have hML := retained_two_replacement_fiber
    (r' := fun y : source ↦ alternate (1 / 4) true y) hMtube hmL hinjL
    minusArmPoint_injective hLc hRc hsep
  have hMR := retained_two_replacement_fiber
    (r' := fun y : source ↦ alternate (1 / 4) false y)
    (hMtube.trans (union_comm _ _)) hmR hinjR
    minusArmPoint_injective hRc hLc hsep.symm
  have hCR := retained_replacement_fiber hCtube hmR hinjR plusArmPoint_injective hCc
  have hAR := retained_opposite_replacement_ne
    (r' := fun y : source ↦ alternate (1 / 4) false y) hAtube hmR hAc hsep.symm
  have hCL := retained_opposite_replacement_ne
    (r' := fun y : source ↦ alternate (1 / 4) true y) hCtube hmL hCc hsep
  have hkeepA (x : A) : g (s.jA x) = f x := s.keepA x
  have hkeepL (x : source) : g (s.jL x) = τ (alternate (1 / 4) false x) := s.keepL x
  have hkeepM (x : M) : g (s.jM x) = f x := s.keepM x
  have hkeepR (x : source) : g (s.jR x) = τ (alternate (1 / 4) true x) := s.keepR x
  have hkeepC (x : C) : g (s.jC x) = f x := s.keepC x
  constructor
  · constructor
    · intro h
      rcases s.cover.symm.subset hz with
        ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · rw [hkeepA, hkeepL] at h
        exact (s.A_left_eq_iff x y).mpr ((hAL x y).mp h)
      · rw [hkeepL, hkeepL] at h
        exact congrArg s.jL (hinjL h)
      · rw [hkeepM, hkeepL] at h
        apply Eq.symm
        apply (s.left_middle_eq_iff y x).mpr
        simpa only [and_comm] using (hML x y).mp h
      · rw [hkeepR, hkeepL] at h
        exact False.elim (disjoint_left.mp hsep ⟨y, rfl⟩ ⟨x, h⟩)
      · rw [hkeepC, hkeepL] at h
        exact False.elim (hCL x y h)
    · rintro rfl
      rfl
  · constructor
    · intro h
      rcases s.cover.symm.subset hz with
        ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · rw [hkeepA, hkeepR] at h
        exact False.elim (hAR x y h)
      · rw [hkeepL, hkeepR] at h
        exact False.elim (disjoint_left.mp hsep ⟨x, h⟩ ⟨y, rfl⟩)
      · rw [hkeepM, hkeepR] at h
        exact (s.middle_right_eq_iff x y).mpr ((hMR x y).mp h)
      · rw [hkeepR, hkeepR] at h
        exact congrArg s.jR (hinjR h)
      · rw [hkeepC, hkeepR] at h
        apply Eq.symm
        apply (s.right_C_eq_iff y x).mpr
        simpa only [and_comm] using (hCR x y).mp h
    · rintro rfl
      rfl

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.AlternateResolutionDoubleRelation
section
set_option maxHeartbeats 1200000
/-!
# Exact retained double relation of the normalized alternate candidate

The three actual retained exterior copies transport the complete old target
relation restricted to their union. Neither replacement strip contributes
any distinct-point fiber. The projected source double locus is also exact.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- The same normalized alternate map has precisely the double relation
and double locus transported from the union of the three old exteriors. -/
theorem alternate_retained_double_relation
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A M C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pL pR pC : I01 → E}
    (s : AlternateResolutionSources A M C source pA pL pR pC minusArmPoint plusArmPoint
      f (τ ∘ alternate (1 / 4) false) f (τ ∘ alternate (1 / 4) true) f g)
    (hAM : Disjoint A M) (hAC : Disjoint A C) (hMC : Disjoint M C)
    (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = B0 ∪ B1)
    (hAS : A ⊆ S) (hMS : M ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hM0 : M ∩ B0 = range pR) (hM1 : M ∩ B1 = range pL)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t)) :
    let jAM := joinSourceCopies hAM s.jA s.jM
    let j := joinSourceCopies (disjoint_union_left.mpr ⟨hAC, hMC⟩) jAM s.jC
    Function.Injective j ∧ range j = (range s.jA ∪ range s.jM) ∪ range s.jC ∧
      (∀ x : ((A ∪ M) ∪ C : Set E), g (j x) = f x) ∧
      {v : V2 × V2 | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : ((A ∪ M) ∪ C : Set E) × ((A ∪ M) ∪ C : Set E) ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} ∧
      {z : V2 | z ∈ D ∧ ∃ w ∈ D, g z = g w ∧ z ≠ w} =
        j '' {x : ((A ∪ M) ∪ C : Set E) |
          ∃ y : ((A ∪ M) ∪ C : Set E), f x = f y ∧ (x : E) ≠ y} := by
  let jAM := joinSourceCopies hAM s.jA s.jM
  have hAMC : Disjoint (A ∪ M) C := disjoint_union_left.mpr ⟨hAC, hMC⟩
  let j := joinSourceCopies hAMC jAM s.jC
  have harms : Disjoint (range minusArmPoint) (range plusArmPoint) := by
    apply disjoint_left.mpr
    rintro z ⟨u, rfl⟩ ⟨v, hv⟩
    have hbad := congrArg (fun x : source ↦ x.val.2) hv
    norm_num [minusArmPoint, plusArmPoint] at hbad
  have hjAM : Function.Injective jAM := joinSourceCopies_injective hAM
    s.embeddings.1.injective s.embeddings.2.2.1.injective (s.disjoint_A_middle harms)
  have hAMimage : range jAM = range s.jA ∪ range s.jM := joinSourceCopies_range hAM _ _
  have himages : Disjoint (range jAM) (range s.jC) := by
    rw [hAMimage]
    exact disjoint_union_left.mpr ⟨s.disjoint_A_C harms, s.disjoint_middle_C harms⟩
  have hj : Function.Injective j := joinSourceCopies_injective hAMC
    hjAM s.embeddings.2.2.2.2.injective himages
  have hrange : range j = (range s.jA ∪ range s.jM) ∪ range s.jC := by
    rw [joinSourceCopies_range, hAMimage]
  have hkeepAM (x : (A ∪ M : Set E)) : g (jAM x) = f x :=
    joinSourceCopies_target hAM s.keepA s.keepM x
  have hkeep (x : ((A ∪ M) ∪ C : Set E)) : g (j x) = f x :=
    joinSourceCopies_target hAMC hkeepAM s.keepC x
  have hcover : range j ∪ (range s.jL ∪ range s.jR) = D := by
    rw [hrange, ← s.cover]
    ac_rfl
  have hsingle : ∀ z ∈ range s.jL ∪ range s.jR, ∀ w ∈ D, g w = g z → w = z := by
    rintro z (⟨y, rfl⟩ | ⟨y, rfl⟩) w hw h
    · exact (alternate_strip_target_fibers s hτ hfull hAS hMS hCS hA0 hA1 hM0 hM1
        hC0 hC1 hA hL hR hC y hw).1.mp h
    · exact (alternate_strip_target_fibers s hτ hfull hAS hMS hCS hA0 hA1 hM0 hM1
        hC0 hC1 hA hL hR hC y hw).2.mp h
  exact ⟨hj, hrange, hkeep, retained_double_relation_eq j hj hcover hkeep hsingle,
    retained_double_locus_eq j hj hcover hkeep hsingle⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.JoinedSourceContinuity
section
set_option maxHeartbeats 1200000
/-!
# Continuity of the actual joined retained source maps

Closed-piece gluing proves continuity of the same joined source-copy maps
used in the exact double-relation equations. For the normalized candidates,
closedness follows from the original finite PL disk pairs.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

/-- Join continuous maps on two disjoint closed source pieces. -/
theorem joinSourceCopies_continuous
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {A B : Set E}
    (hAB : Disjoint A B) (hA : IsClosed A) (hB : IsClosed B)
    {jA : A → Y} {jB : B → Y} (hcA : Continuous jA) (hcB : Continuous jB) :
    Continuous (joinSourceCopies hAB jA jB) := by
  let A' : Set (A ∪ B : Set E) := Subtype.val ⁻¹' A
  let B' : Set (A ∪ B : Set E) := Subtype.val ⁻¹' B
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hB' : IsClosed B' := hB.preimage continuous_subtype_val
  have hcA' : ContinuousOn (joinSourceCopies hAB jA jB) A' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : A' ↦ jA ⟨x.val.val, x.property⟩) :=
      hcA.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    apply hc.congr
    intro x
    exact (joinSourceCopies_left hAB jA jB x.val x.property).symm
  have hcB' : ContinuousOn (joinSourceCopies hAB jA jB) B' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : B' ↦ jB ⟨x.val.val, x.property⟩) :=
      hcB.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    apply hc.congr
    intro x
    exact (joinSourceCopies_right hAB jA jB x.val x.property).symm
  have hcover : A' ∪ B' = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    exact x.property
  have hc := hcA'.union_of_isClosed hcB' hA' hB'
  rw [hcover] at hc
  exact continuousOn_univ.mp hc

/-- The same retained-copy map of the upper candidate is continuous. -/
theorem UpperResolutionSources.retainedCopy_continuous
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A QA C QC : Set E} {Sstrip : Set (ℝ × ℝ)}
    {pA pC : Icc (0 : ℝ) 1 → E} {pminus pplus : Icc (0 : ℝ) 1 → Sstrip}
    {fA fC : E → X} {fS : (ℝ × ℝ) → X} {g : (Fin 2 → ℝ) → X}
    (s : UpperResolutionSources A C Sstrip pA pC pminus pplus fA fS fC g)
    (hA : IsFinitePLBallPair (ℝ × ℝ) A QA) (hC : IsFinitePLBallPair (ℝ × ℝ) C QC)
    (hAC : Disjoint A C) : Continuous (joinSourceCopies hAC s.jA s.jC) :=
  joinSourceCopies_continuous hAC hA.isCompact.isClosed hC.isCompact.isClosed
    s.embeddings.1.continuous s.embeddings.2.2.continuous

/-- The same retained-copy map of the alternate candidate is continuous. -/
theorem AlternateResolutionSources.retainedCopy_continuous
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A QA M QM C QC : Set E} {Sstrip : Set (ℝ × ℝ)}
    {pA pL pR pC : Icc (0 : ℝ) 1 → E} {pminus pplus : Icc (0 : ℝ) 1 → Sstrip}
    {fA fM fC : E → X} {fL fR : (ℝ × ℝ) → X} {g : (Fin 2 → ℝ) → X}
    (s : AlternateResolutionSources A M C Sstrip pA pL pR pC pminus pplus fA fL fM fR fC g)
    (hA : IsFinitePLBallPair (ℝ × ℝ) A QA) (hM : IsFinitePLBallPair (ℝ × ℝ) M QM)
    (hC : IsFinitePLBallPair (ℝ × ℝ) C QC)
    (hAM : Disjoint A M) (hAC : Disjoint A C) (hMC : Disjoint M C) :
    Continuous (joinSourceCopies (disjoint_union_left.mpr ⟨hAC, hMC⟩)
      (joinSourceCopies hAM s.jA s.jM) s.jC) :=
  joinSourceCopies_continuous (disjoint_union_left.mpr ⟨hAC, hMC⟩)
    (hA.isCompact.isClosed.union hM.isCompact.isClosed) hC.isCompact.isClosed
    (joinSourceCopies_continuous hAM hA.isCompact.isClosed hM.isCompact.isClosed
      s.embeddings.1.continuous s.embeddings.2.2.1.continuous)
    s.embeddings.2.2.2.2.continuous

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalNormalizedResolutionFibers
section
set_option maxHeartbeats 1200000
/-!
# Retained double loci of the actual original normalized candidates

The source-selected signs and full original tube preimage determine all
contacts. The actual joined source-copy maps preserve the original map,
boundary membership and the complete distinct-point fiber relation.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Exact transport facts for one actual retained-copy map. -/
structure RetainedSquareMapFacts {X : Type*} (f g : V2 → X)
    (S : Set V2) (j : S → V2) : Prop where
  old_subset : S ⊆ D2
  injective : Function.Injective j
  continuous : Continuous j
  mapsTo : ∀ x, j x ∈ D2
  keep : ∀ x, g (j x) = f x
  boundary : ∀ x, j x ∈ Q2 ↔ (x : V2) ∈ Q2
  double_relation :
    {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : S × S ↦ (j v.1, j v.2)) ''
        {v | f v.1 = f v.2 ∧ (v.1 : V2) ≠ v.2}
  double_locus :
    {z : V2 | z ∈ D2 ∧ ∃ w ∈ D2, g z = g w ∧ z ≠ w} =
      j '' {x : S | ∃ y : S, f x = f y ∧ (x : V2) ≠ y}

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}

/-- The actual joined upper exterior copies. -/
noncomputable def OriginalNormalizedResolutionPairData.retainedUpperCopy
    (P : OriginalNormalizedResolutionPairData e D) : (D.A ∪ D.C : Set V2) → V2 :=
  joinSourceCopies D.disjointAC P.sourceU.jA P.sourceU.jC

/-- The actual joined three exterior copies of the alternate candidate. -/
noncomputable def OriginalNormalizedResolutionPairData.retainedAlternateCopy
    (P : OriginalNormalizedResolutionPairData e D) : ((D.A ∪ D.M) ∪ D.C : Set V2) → V2 :=
  joinSourceCopies (disjoint_union_left.mpr ⟨D.disjointAC, D.disjointMC⟩)
    (joinSourceCopies D.disjointAM P.sourceV.jA P.sourceV.jM) P.sourceV.jC

/-- Both exact retained-copy transports follow from the original tube
embedding on its carrier, its full source preimage and the old sheet formulas. -/
theorem OriginalNormalizedResolutionPairData.retained_fibers
    (P : OriginalNormalizedResolutionPairData e D)
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    RetainedSquareMapFacts f P.gU (D.A ∪ D.C) P.retainedUpperCopy ∧
      RetainedSquareMapFacts f P.gV ((D.A ∪ D.M) ∪ D.C) P.retainedAlternateCopy := by
  have hAS : D.A ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : D.M ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : D.C ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inr hx))
  have hUS : D.A ∪ D.C ⊆ D2 := union_subset hAS hCS
  have hVS : (D.A ∪ D.M) ∪ D.C ⊆ D2 := union_subset (union_subset hAS hMS) hCS
  let τ' := τ ∘ tubeArmOrientation D.s0 D.s1
  have hτ' : InjOn τ' tube := by
    intro x hx y hy hxy
    apply tubeArmOrientation_injective D.s0 D.s1
    exact hτ ((tubeArmOrientation_mem_tube D.s0 D.s1 x).mpr hx)
      ((tubeArmOrientation_mem_tube D.s0 D.s1 y).mpr hy) hxy
  have hfull' : D2 ∩ f ⁻¹' (τ' '' tube) = (c false '' source) ∪ (c true '' source) := by
    simpa only [τ', reoriented_tube_image] using hfull
  have hrange (i s : Bool) : c i '' arm (farArmParameter s) =
      range (fun t : I01 ↦ c i ((t : ℝ), farArmParameter s)) := by
    ext y
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have he : u = farArmParameter s := hu
      subst u
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨((t : ℝ), farArmParameter s), ⟨t.property, rfl⟩, rfl⟩
  have hA0 : D.A ∩ (c false '' source) =
      range (fun t : I01 ↦ c false ((t : ℝ), farArmParameter (!D.s0))) := by
    rw [inter_comm, D.strip0A, hrange]
  have hA1 : D.A ∩ (c true '' source) = ∅ := disjoint_iff_inter_eq_empty.mp D.oppositeA
  have hM0 : D.M ∩ (c false '' source) =
      range (fun t : I01 ↦ c false ((t : ℝ), farArmParameter D.s0)) := by
    rw [inter_comm, D.strip0M, hrange]
  have hM1 : D.M ∩ (c true '' source) =
      range (fun t : I01 ↦ c true ((t : ℝ), farArmParameter D.s1)) := by
    rw [inter_comm, D.strip1M, hrange]
  have hC0 : D.C ∩ (c false '' source) = ∅ := disjoint_iff_inter_eq_empty.mp D.oppositeC
  have hC1 : D.C ∩ (c true '' source) =
      range (fun t : I01 ↦ c true ((t : ℝ), farArmParameter (!D.s1))) := by
    rw [inter_comm, D.strip1C, hrange]
  have hcorners := reoriented_tube_old_arm_equations f (c false) (c true) τ h0 h1 D.s0 D.s1
  obtain ⟨hinjU, hrangeU, hkeepU, hrelU, hlocusU⟩ :=
    upper_retained_double_relation P.sourceU D.disjointAC hτ' hfull' hAS hCS hA0 hA1 hC0 hC1
      (fun t ↦ (hcorners t).1) (fun t ↦ (hcorners t).2.2.2)
  obtain ⟨hinjV, hrangeV, hkeepV, hrelV, hlocusV⟩ :=
    alternate_retained_double_relation P.sourceV D.disjointAM D.disjointAC D.disjointMC
      hτ' hfull' hAS hMS hCS hA0 hA1 hM0 hM1 hC0 hC1
      (fun t ↦ (hcorners t).1) (fun t ↦ (hcorners t).2.1)
      (fun t ↦ (hcorners t).2.2.1) (fun t ↦ (hcorners t).2.2.2)
  have hmemU (x : (D.A ∪ D.C : Set V2)) : P.retainedUpperCopy x ∈ D2 := by
    rcases hrangeU.subset (mem_range_self x) with hxA | hxC
    · exact P.sourceU.cover.subset (Or.inl (Or.inl hxA))
    · exact P.sourceU.cover.subset (Or.inr hxC)
  have hmemV (x : ((D.A ∪ D.M) ∪ D.C : Set V2)) : P.retainedAlternateCopy x ∈ D2 := by
    rcases hrangeV.subset (mem_range_self x) with (hxA | hxM) | hxC
    · exact P.sourceV.cover.subset (Or.inl (Or.inl (Or.inl (Or.inl hxA))))
    · exact P.sourceV.cover.subset (Or.inl (Or.inl (Or.inr hxM)))
    · exact P.sourceV.cover.subset (Or.inr hxC)
  refine ⟨{
    old_subset := hUS
    injective := hinjU
    continuous := P.sourceU.retainedCopy_continuous D.diskA D.diskC D.disjointAC
    mapsTo := hmemU
    keep := hkeepU
    boundary := ?_
    double_relation := hrelU
    double_locus := hlocusU }, {
    old_subset := hVS
    injective := hinjV
    continuous := P.sourceV.retainedCopy_continuous D.diskA D.diskM D.diskC
      D.disjointAM D.disjointAC D.disjointMC
    mapsTo := hmemV
    keep := hkeepV
    boundary := ?_
    double_relation := hrelV
    double_locus := hlocusV }⟩
  · intro x
    have hk : P.gU (P.retainedUpperCopy x) = f x := hkeepU x
    exact (P.properU _ (hmemU x)).symm.trans
      ((Iff.of_eq (congrArg (fun y ↦ y ∈ Z) hk)).trans (hfZ x (hUS x.property)))
  · intro x
    have hk : P.gV (P.retainedAlternateCopy x) = f x := hkeepV x
    exact (P.properV _ (hmemV x)).symm.trans
      ((Iff.of_eq (congrArg (fun y ↦ y ∈ Z) hk)).trans (hfZ x (hVS x.property)))

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ResolutionSourceCopiesPL
section
set_option maxHeartbeats 1200000
/-!
# Finite PL representatives of the actual normalized source copies

Compose the recorded finite PL source homeomorphisms with the inverse of
the actual normalization. The resulting ambient representatives preserve
every source-copy value and transport finite PL component ball pairs with
their complete specified boundaries. See Dehn039, section 8, and Hudson
1969, pp. 15--19.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- Compose a finite PL source identification with an existing ambient
representative after the literal inclusion of its image carrier. -/
theorem exists_finitePL_source_copy_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {U V : Set F} (n : S ≃ₜ U) (hn : n.IsFinitePL) (hUV : U ⊆ V)
    {j : V → G} (hj : ∃ J : F → G, FinitePiecewiseAffineOn J V ∧ ∀ x : V, J x = j x) :
    ∃ J : E → G, FinitePiecewiseAffineOn J S ∧
      ∀ x : S, J x = j ⟨n x, hUV (n x).property⟩ := by
  obtain ⟨f, hf, hfn⟩ := hn
  obtain ⟨J, hJ, hJval⟩ := hj
  have hmaps : MapsTo f S V := by
    intro x hx
    rw [← hfn ⟨x, hx⟩]
    exact hUV (n ⟨x, hx⟩).property
  refine ⟨J ∘ f, hJ.comp hf hmaps, ?_⟩
  intro x
  change J (f x) = j _
  rw [← hfn x]
  exact hJval ⟨n x, hUV (n x).property⟩

/-- All three upper source copies have actual finite PL ambient representatives. -/
theorem UpperResolutionSources.exists_finitePL_source_extensions
    {EA EC X : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    {SA : Set EA} {SC : Set EC} {Sstrip : Set P2}
    {pA : I01 → EA} {pC : I01 → EC} {pminus pplus : I01 → Sstrip}
    {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
    (s : UpperResolutionSources SA SC Sstrip pA pC pminus pplus fA fS fC g) :
    ∃ (jA : EA → V2) (jS : P2 → V2) (jC : EC → V2),
      FinitePiecewiseAffineOn jA SA ∧ FinitePiecewiseAffineOn jS Sstrip ∧
      FinitePiecewiseAffineOn jC SC ∧
      (∀ x : SA, jA x = s.jA x) ∧ (∀ x : Sstrip, jS x = s.jS x) ∧
      (∀ x : SC, jC x = s.jC x) := by
  obtain ⟨H, hH, hHval⟩ := s.pl_H.symm
  have hbase : ∃ J : P2 → V2, FinitePiecewiseAffineOn J T ∧
      ∀ x : T, J x = (s.H.symm x : V2) := ⟨H, hH, fun x ↦ (hHval x).symm⟩
  have hm := exists_finitePL_source_copy_comp s.m s.pl_m subset_union_left hbase
  obtain ⟨jA, hjA, hjAval⟩ :=
    exists_finitePL_source_copy_comp s.nA s.pl_nA subset_union_left hm
  obtain ⟨jS, hjS, hjSval⟩ :=
    exists_finitePL_source_copy_comp s.nS s.pl_nS subset_union_right hm
  obtain ⟨jC, hjC, hjCval⟩ :=
    exists_finitePL_source_copy_comp s.nC s.pl_nC subset_union_right hbase
  exact ⟨jA, jS, jC, hjA, hjS, hjC, hjAval, hjSval, hjCval⟩

/-- All five alternate source copies have actual finite PL ambient representatives. -/
theorem AlternateResolutionSources.exists_finitePL_source_extensions
    {EA EM EC X : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    {SA : Set EA} {SM : Set EM} {SC : Set EC} {Sstrip : Set P2}
    {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
    {pminus pplus : I01 → Sstrip}
    {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
    {g : V2 → X}
    (s : AlternateResolutionSources SA SM SC Sstrip pA pL pR pC pminus pplus
      fA fL fM fR fC g) :
    ∃ (jA : EA → V2) (jL : P2 → V2) (jM : EM → V2) (jR : P2 → V2) (jC : EC → V2),
      FinitePiecewiseAffineOn jA SA ∧ FinitePiecewiseAffineOn jL Sstrip ∧
      FinitePiecewiseAffineOn jM SM ∧ FinitePiecewiseAffineOn jR Sstrip ∧
      FinitePiecewiseAffineOn jC SC ∧
      (∀ x : SA, jA x = s.jA x) ∧ (∀ x : Sstrip, jL x = s.jL x) ∧
      (∀ x : SM, jM x = s.jM x) ∧ (∀ x : Sstrip, jR x = s.jR x) ∧
      (∀ x : SC, jC x = s.jC x) := by
  obtain ⟨H, hH, hHval⟩ := s.pl_H.symm
  have hbase : ∃ J : P2 → V2, FinitePiecewiseAffineOn J T ∧
      ∀ x : T, J x = (s.H.symm x : V2) := ⟨H, hH, fun x ↦ (hHval x).symm⟩
  have hmR := exists_finitePL_source_copy_comp s.mR s.pl_mR subset_union_left hbase
  have hAML := exists_finitePL_source_copy_comp s.nAML s.pl_nAML subset_union_left hmR
  have hmL := exists_finitePL_source_copy_comp s.mL s.pl_mL subset_union_left hAML
  obtain ⟨jA, hjA, hjAval⟩ :=
    exists_finitePL_source_copy_comp s.nA s.pl_nA subset_union_left hmL
  obtain ⟨jL, hjL, hjLval⟩ :=
    exists_finitePL_source_copy_comp s.nL s.pl_nL subset_union_right hmL
  obtain ⟨jM, hjM, hjMval⟩ :=
    exists_finitePL_source_copy_comp s.nM s.pl_nM subset_union_right hAML
  obtain ⟨jR, hjR, hjRval⟩ :=
    exists_finitePL_source_copy_comp s.nR s.pl_nR subset_union_right hmR
  obtain ⟨jC, hjC, hjCval⟩ :=
    exists_finitePL_source_copy_comp s.nC s.pl_nC subset_union_right hbase
  exact ⟨jA, jL, jM, jR, jC, hjA, hjL, hjM, hjR, hjC,
    hjAval, hjLval, hjMval, hjRval, hjCval⟩

/-- The ambient representative transports every old component ball pair
in its retained piece, with exactly the image of its specified boundary. -/
theorem source_copy_image_ballPair
    {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S U B : Set E} {j : S → F}
    (hPL : ∃ J : E → F, FinitePiecewiseAffineOn J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (hU : IsFinitePLBallPair W U B) (hUS : U ⊆ S) :
    IsFinitePLBallPair W (j '' (Subtype.val ⁻¹' U)) (j '' (Subtype.val ⁻¹' B)) := by
  obtain ⟨J, hJ, hJval⟩ := hPL
  have hinj : InjOn J S := by
    intro x hx y hy heq
    apply congrArg Subtype.val (hj (show j ⟨x, hx⟩ = j ⟨y, hy⟩ from
      (hJval ⟨x, hx⟩).symm.trans (heq.trans (hJval ⟨y, hy⟩))))
  have himage {K : Set E} (hKS : K ⊆ S) : J '' K = j '' (Subtype.val ⁻¹' K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hKS hx⟩, hx, (hJval ⟨x, hKS hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hJval x⟩
  rw [← himage hUS, ← himage (hU.1.trans hUS)]
  exact hU.image_of_subset hJ hUS hinj

/-- Every finite PL interval component in either retained upper exterior
keeps its complete component boundary under the actual normalized copy. -/
theorem UpperResolutionSources.retained_ballPair_images
    {EA EC X : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    {SA : Set EA} {SC : Set EC} {Sstrip : Set P2}
    {pA : I01 → EA} {pC : I01 → EC} {pminus pplus : I01 → Sstrip}
    {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
    (s : UpperResolutionSources SA SC Sstrip pA pC pminus pplus fA fS fC g) :
    (∀ {U B : Set EA}, IsFinitePLBallPair ℝ U B → U ⊆ SA →
      IsFinitePLBallPair ℝ (s.jA '' (Subtype.val ⁻¹' U))
        (s.jA '' (Subtype.val ⁻¹' B))) ∧
    (∀ {U B : Set EC}, IsFinitePLBallPair ℝ U B → U ⊆ SC →
      IsFinitePLBallPair ℝ (s.jC '' (Subtype.val ⁻¹' U))
        (s.jC '' (Subtype.val ⁻¹' B))) := by
  obtain ⟨jA, _, jC, hjA, _, hjC, hAval, _, hCval⟩ := s.exists_finitePL_source_extensions
  exact ⟨fun hU hUS ↦ source_copy_image_ballPair ⟨jA, hjA, hAval⟩
    s.embeddings.1.injective hU hUS,
    fun hU hUS ↦ source_copy_image_ballPair ⟨jC, hjC, hCval⟩
      s.embeddings.2.2.injective hU hUS⟩

/-- Every finite PL interval component in any of the three retained
alternate exteriors keeps its complete boundary in the actual source copy. -/
theorem AlternateResolutionSources.retained_ballPair_images
    {EA EM EC X : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    {SA : Set EA} {SM : Set EM} {SC : Set EC} {Sstrip : Set P2}
    {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
    {pminus pplus : I01 → Sstrip}
    {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
    {g : V2 → X}
    (s : AlternateResolutionSources SA SM SC Sstrip pA pL pR pC pminus pplus
      fA fL fM fR fC g) :
    (∀ {U B : Set EA}, IsFinitePLBallPair ℝ U B → U ⊆ SA →
      IsFinitePLBallPair ℝ (s.jA '' (Subtype.val ⁻¹' U))
        (s.jA '' (Subtype.val ⁻¹' B))) ∧
    (∀ {U B : Set EM}, IsFinitePLBallPair ℝ U B → U ⊆ SM →
      IsFinitePLBallPair ℝ (s.jM '' (Subtype.val ⁻¹' U))
        (s.jM '' (Subtype.val ⁻¹' B))) ∧
    (∀ {U B : Set EC}, IsFinitePLBallPair ℝ U B → U ⊆ SC →
      IsFinitePLBallPair ℝ (s.jC '' (Subtype.val ⁻¹' U))
        (s.jC '' (Subtype.val ⁻¹' B))) := by
  obtain ⟨jA, _, jM, _, jC, hjA, _, hjM, _, hjC, hAval, _, hMval, _, hCval⟩ :=
    s.exists_finitePL_source_extensions
  exact ⟨fun hU hUS ↦ source_copy_image_ballPair ⟨jA, hjA, hAval⟩
    s.embeddings.1.injective hU hUS,
    fun hU hUS ↦ source_copy_image_ballPair ⟨jM, hjM, hMval⟩
      s.embeddings.2.2.1.injective hU hUS,
    fun hU hUS ↦ source_copy_image_ballPair ⟨jC, hjC, hCval⟩
      s.embeddings.2.2.2.2.injective hU hUS⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.OriginalStripDoubleLocus
section
set_option maxHeartbeats 1200000
/-!
# The exact old double locus in the two original strips

The old sheet formulas and the entire old tube-preimage identity force the
only distinct mate of a strip point to be the opposite center point. Thus
the old double locus meets the whole strips in exactly their two centers.
See Dehn039, section 8, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The two literal old diagonal sheet parametrizations in the tube. -/
def originalStripSheet (i : Bool) (p : P2) : C3 :=
  ((p.2, if i then -p.2 else p.2), p.1)

theorem originalStripSheet_mem_tube (i : Bool) {p : P2} (hp : p ∈ source) :
    originalStripSheet i p ∈ tube := by
  cases i
  · exact ⟨⟨hp.2, hp.2⟩, hp.1⟩
  · refine ⟨⟨hp.2, ?_⟩, hp.1⟩
    change -1 ≤ -p.2 ∧ -p.2 ≤ 1
    constructor <;> linarith [hp.2.1, hp.2.2]

/-- The old sheets have no equality except the same parameter, and the
two different sheets agree exactly at transverse coordinate zero. -/
theorem originalStripSheet_eq_iff (i j : Bool) (p q : P2) :
    originalStripSheet i p = originalStripSheet j q ↔ p = q ∧ (i = j ∨ p.2 = 0) := by
  constructor
  · intro h
    have hpq : p = q := congrArg (fun z : C3 ↦ (z.2, z.1.1)) h
    refine ⟨hpq, ?_⟩
    subst q
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hu := congrArg (fun z : C3 ↦ z.1.2) h
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · change p.2 = -p.2 at hu
        linarith
      · change -p.2 = p.2 at hu
        linarith
      · exact False.elim (hij rfl)
  · rintro ⟨rfl, hij | hp⟩
    · rw [hij]
    · cases i <;> cases j <;> simp [originalStripSheet, hp]

/-- Exact classification of every distinct equal-target mate of an old
strip point, using the original complete tube-preimage equation. -/
theorem original_strip_distinct_mate_iff
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (i : Bool) (p : source) {x : E} (hx : x ∈ S) :
    (x ≠ c i p ∧ f x = f (c i p)) ↔ p.val.2 = 0 ∧ x = c (!i) (p.val.1, 0) := by
  have hsheet (j : Bool) (q : P2) (hq : q ∈ source) :
      f (c j q) = τ (originalStripSheet j q) := by
    cases j
    · exact h0 q hq
    · exact h1 q hq
  have hcross (j : Bool) {p q : P2} (hp : p ∈ source) (hq : q ∈ source) :
      c (!j) q ≠ c j p := by
    cases j
    · intro h
      exact disjoint_left.mp hdisj ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    · intro h
      exact disjoint_left.mp hdisj ⟨q, hq, h⟩ ⟨p, hp, rfl⟩
  constructor
  · rintro ⟨hne, heq⟩
    have hxTube : x ∈ S ∩ f ⁻¹' (τ '' tube) :=
      ⟨hx, ⟨originalStripSheet i p, originalStripSheet_mem_tube i p.property,
        ((hsheet i p p.property).symm.trans heq.symm)⟩⟩
    have hxStrip : ∃ j q, q ∈ source ∧ c j q = x := by
      rcases hfull.subset hxTube with ⟨q, hq, hqx⟩ | ⟨q, hq, hqx⟩
      · exact ⟨false, q, hq, hqx⟩
      · exact ⟨true, q, hq, hqx⟩
    obtain ⟨j, q, hq, rfl⟩ := hxStrip
    have hcoord := hτ (originalStripSheet_mem_tube j hq)
      (originalStripSheet_mem_tube i p.property)
      ((hsheet j q hq).symm.trans (heq.trans (hsheet i p p.property)))
    obtain ⟨hqp, hji | hzero⟩ := (originalStripSheet_eq_iff j i q p).mp hcoord
    · exact False.elim (hne (by rw [hji, hqp]))
    · have hji : j ≠ i := by
        intro hji
        exact hne (by rw [hji, hqp])
      have hj : j = !i := by cases i <;> cases j <;> simp_all
      have hp0 : p.val.2 = 0 := (congrArg Prod.snd hqp).symm.trans hzero
      refine ⟨hp0, ?_⟩
      rw [hj, hqp]
      exact congrArg (c (!i)) (Prod.ext rfl hp0)
  · rintro ⟨hp0, rfl⟩
    have hcenter : (p.val.1, (0 : ℝ)) ∈ source := ⟨p.property.1, by norm_num⟩
    refine ⟨hcross i p.property hcenter, ?_⟩
    rw [hsheet (!i) _ hcenter, hsheet i p p.property]
    apply congrArg τ
    apply (originalStripSheet_eq_iff (!i) i (p.val.1, 0) p).mpr
    exact ⟨Prod.ext rfl hp0.symm, Or.inr rfl⟩

/-- The old strip point has a distinct target mate precisely on its center. -/
theorem original_strip_has_mate_iff
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hcS : ∀ i, MapsTo (c i) source S)
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (i : Bool) (p : source) :
    (∃ x ∈ S, x ≠ c i p ∧ f x = f (c i p)) ↔ p.val.2 = 0 := by
  constructor
  · rintro ⟨x, hx, hmate⟩
    exact ((original_strip_distinct_mate_iff c hdisj hτ hfull h0 h1 i p hx).mp hmate).1
  · intro hp0
    have hcenter : (p.val.1, (0 : ℝ)) ∈ source := ⟨p.property.1, by norm_num⟩
    refine ⟨c (!i) (p.val.1, 0), hcS (!i) hcenter, ?_⟩
    exact (original_strip_distinct_mate_iff c hdisj hτ hfull h0 h1 i p
      (hcS (!i) hcenter)).mpr ⟨hp0, rfl⟩

/-- At each old center point the opposite center point is its unique mate
in the entire original source, including both longitudinal endpoints. -/
theorem original_strip_center_unique_mate
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hcS : ∀ i, MapsTo (c i) source S)
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (i : Bool) (t : Icc (0 : ℝ) 1) :
    ∃! x : E, x ∈ S ∧ x ≠ c i (t, 0) ∧ f x = f (c i (t, 0)) := by
  let p : source := ⟨(t, 0), t.property, by norm_num⟩
  have hmate (x : E) (hx : x ∈ S) :=
    original_strip_distinct_mate_iff c hdisj hτ hfull h0 h1 i p hx
  have hcenter : c (!i) (t, 0) ∈ S := hcS (!i) p.property
  refine ⟨c (!i) (t, 0), ⟨hcenter, (hmate _ hcenter).mpr ⟨rfl, rfl⟩⟩, ?_⟩
  intro x hx
  exact ((hmate x hx.1).mp hx.2).2

/-- The old double locus meets the complete strip neighborhood in exactly
the two original center arcs, with no extra points on their outer collars. -/
theorem original_double_locus_inter_strips
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hcS : ∀ i, MapsTo (c i) source S)
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1)) :
    {x : E | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y} ∩
      ((c false '' source) ∪ (c true '' source)) =
        (c false '' arm 0) ∪ (c true '' arm 0) := by
  have hpoint (i : Bool) (p : P2) (hp : p ∈ source) :
      (c i p ∈ S ∧ ∃ y ∈ S, f (c i p) = f y ∧ c i p ≠ y) ↔ p.2 = 0 := by
    constructor
    · rintro ⟨_, y, hy, heq, hne⟩
      exact (original_strip_has_mate_iff c hcS hdisj hτ hfull h0 h1 i ⟨p, hp⟩).mp
        ⟨y, hy, Ne.symm hne, heq.symm⟩
    · intro hp0
      obtain ⟨y, hy, hne, heq⟩ :=
        (original_strip_has_mate_iff c hcS hdisj hτ hfull h0 h1 i ⟨p, hp⟩).mpr hp0
      exact ⟨hcS i hp, y, hy, heq.symm, Ne.symm hne⟩
  have hcenter : arm 0 ⊆ source :=
    (arm_zero_subset_halfSource false).trans (halfSource_subset_source false)
  ext x
  constructor
  · rintro ⟨hx, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
    · exact Or.inl ⟨p, ⟨hp.1, (hpoint false p hp).mp hx⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp.1, (hpoint true p hp).mp hx⟩, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨(hpoint false p (hcenter hp)).mpr hp.2, Or.inl ⟨p, hcenter hp, rfl⟩⟩
    · exact ⟨(hpoint true p (hcenter hp)).mpr hp.2, Or.inr ⟨p, hcenter hp, rfl⟩⟩

/-- Any part of the actual old double locus that avoids the selected
center pair avoids the complete two-strip neighborhood. -/
theorem old_double_subset_avoids_strips
    {E X : Type*} {S K : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hcS : ∀ i, MapsTo (c i) source S)
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ tube)
    (hfull : S ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hK : K ⊆ {x : E | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcenters : Disjoint K ((c false '' arm 0) ∪ (c true '' arm 0))) :
    Disjoint K ((c false '' source) ∪ (c true '' source)) := by
  apply disjoint_left.mpr
  intro x hx hxstrips
  exact disjoint_left.mp hcenters hx
    ((original_double_locus_inter_strips c hcS hdisj hτ hfull h0 h1).subset
      ⟨hK hx, hxstrips⟩)

/-- A retained piece meeting a whole strip only on its far arm is disjoint
from the actual center arc of that strip. -/
theorem strip_center_disjoint_of_far_contact
    {E : Type*} (c : P2 → E) (hci : InjOn c source) (positive : Bool)
    {A : Set E} (hcontact : A ∩ c '' source = c '' arm (farArmParameter positive)) :
    Disjoint (c '' arm 0) A := by
  have hcenter : arm 0 ⊆ source :=
    (arm_zero_subset_halfSource false).trans (halfSource_subset_source false)
  apply disjoint_left.mpr
  intro x hx hxA
  exact disjoint_left.mp (disjoint_center_far_images c hci positive) hx
    (hcontact.subset ⟨hxA, image_mono hcenter hx⟩)

/-- No contact with a whole strip also excludes its actual center arc. -/
theorem strip_center_disjoint_of_no_contact
    {E : Type*} (c : P2 → E) {A : Set E} (hcontact : A ∩ c '' source = ∅) :
    Disjoint (c '' arm 0) A := by
  have hcenter : arm 0 ⊆ source :=
    (arm_zero_subset_halfSource false).trans (halfSource_subset_source false)
  apply disjoint_left.mpr
  intro x hx hxA
  exact Set.notMem_empty x (hcontact.subset ⟨hxA, image_mono hcenter hx⟩)

/-- The six actual exterior/strip contacts remove both selected center
arcs from all three exterior disks, not merely from a candidate double locus. -/
theorem original_strip_centers_disjoint_exteriors
    {E : Type*} (c : Bool → P2 → E) (hci : ∀ i, InjOn (c i) source)
    {A M C : Set E} (s0 s1 : Bool)
    (hA0 : A ∩ c false '' source = c false '' arm (farArmParameter (!s0)))
    (hA1 : A ∩ c true '' source = ∅)
    (hM0 : M ∩ c false '' source = c false '' arm (farArmParameter s0))
    (hM1 : M ∩ c true '' source = c true '' arm (farArmParameter s1))
    (hC0 : C ∩ c false '' source = ∅)
    (hC1 : C ∩ c true '' source = c true '' arm (farArmParameter (!s1))) :
    Disjoint (c false '' arm 0) ((A ∪ M) ∪ C) ∧
      Disjoint (c true '' arm 0) ((A ∪ M) ∪ C) := by
  constructor
  · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨strip_center_disjoint_of_far_contact (c false) (hci false) (!s0) hA0,
        strip_center_disjoint_of_far_contact (c false) (hci false) s0 hM0⟩,
      strip_center_disjoint_of_no_contact (c false) hC0⟩
  · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨strip_center_disjoint_of_no_contact (c true) hA1,
        strip_center_disjoint_of_far_contact (c true) (hci true) s1 hM1⟩,
      strip_center_disjoint_of_far_contact (c true) (hci true) (!s1) hC1⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.RetainedComponentContainment
section
set_option maxHeartbeats 1200000
/-!
# Whole old components remain in one exterior disk

The three compact exterior disks form a disjoint closed cover away from
the two surgery strips. Every connected old double-locus component that
avoids those strips lies wholly in one exterior disk. Thus retaining or
discarding exterior disks cannot cut such a component into smaller pieces.
See Dehn039, section 8, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- A connected old source component disjoint from the whole strip
neighborhood lies in exactly one of the three disjoint exterior regions. -/
theorem connected_component_in_one_exterior
    {E : Type*} [TopologicalSpace E] {S A M C B0 B1 K : Set E}
    (hA : IsClosed A) (hM : IsClosed M) (hC : IsClosed C)
    (hAM : Disjoint A M) (hMC : Disjoint M C) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ (B0 ∪ B1) = S)
    (hK : IsConnected K) (hKS : K ⊆ S) (hKB : Disjoint K (B0 ∪ B1)) :
    (K ⊆ A ∧ Disjoint K M ∧ Disjoint K C) ∨
      (K ⊆ M ∧ Disjoint K A ∧ Disjoint K C) ∨
      (K ⊆ C ∧ Disjoint K A ∧ Disjoint K M) := by
  have hsub : K ⊆ (A ∪ M) ∪ C := by
    intro x hx
    rcases hcover.symm.subset (hKS hx) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hKB hx h).elim
  have hAMC : Disjoint A (M ∪ C) := disjoint_union_right.mpr ⟨hAM, hAC⟩
  have hMAC : Disjoint M (A ∪ C) := disjoint_union_right.mpr ⟨hAM.symm, hMC⟩
  have hCAM : Disjoint C (A ∪ M) := disjoint_union_right.mpr ⟨hAC.symm, hMC.symm⟩
  obtain ⟨x, hx⟩ := hK.nonempty
  rcases hsub hx with (hxA | hxM) | hxC
  · have hKA := subset_of_preconnected_closed_union hA (hM.union hC) hAMC
      hK.isPreconnected (by simpa only [union_assoc] using hsub) ⟨x, hx, hxA⟩
    exact Or.inl ⟨hKA, hAM.mono_left hKA, hAC.mono_left hKA⟩
  · have hKM := subset_of_preconnected_closed_union hM (hA.union hC) hMAC
      hK.isPreconnected (by simpa only [union_left_comm, union_assoc] using hsub) ⟨x, hx, hxM⟩
    exact Or.inr (Or.inl ⟨hKM, hAM.symm.mono_left hKM, hMC.mono_left hKM⟩)
  · have hKC := subset_of_preconnected_closed_union hC (hA.union hM) hCAM
      hK.isPreconnected (by simpa only [union_comm C] using hsub) ⟨x, hx, hxC⟩
    exact Or.inr (Or.inr ⟨hKC, hAC.symm.mono_left hKC, hMC.symm.mono_left hKC⟩)

/-- For the actual compact PL exteriors, closedness is derived. In the
upper resolution the complete old component is either retained or discarded. -/
theorem old_component_retained_or_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A M C QA QM QC B0 B1 K : Set E}
    (hA : IsFinitePLBallPair (ℝ × ℝ) A QA)
    (hM : IsFinitePLBallPair (ℝ × ℝ) M QM)
    (hC : IsFinitePLBallPair (ℝ × ℝ) C QC)
    (hAM : Disjoint A M) (hMC : Disjoint M C) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ (B0 ∪ B1) = S)
    (hK : IsConnected K) (hKS : K ⊆ S) (hKB : Disjoint K (B0 ∪ B1)) :
    (K ⊆ A ∪ C) ∨ Disjoint K (A ∪ C) := by
  rcases connected_component_in_one_exterior hA.isCompact.isClosed hM.isCompact.isClosed
    hC.isCompact.isClosed hAM hMC hAC hcover hK hKS hKB with
    ⟨hKA, _, _⟩ | ⟨_, hKA, hKC⟩ | ⟨hKC, _, _⟩
  · exact Or.inl (hKA.trans subset_union_left)
  · exact Or.inr (disjoint_union_right.mpr ⟨hKA, hKC⟩)
  · exact Or.inl (hKC.trans subset_union_right)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.WholeAfterStripRemoval
section
set_option maxHeartbeats 1200000
/-!
# Whole-component retention after strip removal

The selected two old components are removed. Every other component
avoids both strips by the exact old double-locus intersection, so it
stays wholly in one of the three exterior disks.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- The exact old strip intersection and disjoint component family imply
whole-component retention for both actual choices of exterior disks. -/
theorem whole_components_of_selected_strip_pair
    {E I : Type*} [TopologicalSpace E] {S G A M C B0 B1 : Set E}
    (U : I → Set E) (a b : I)
    (hA : IsClosed A) (hM : IsClosed M) (hC : IsClosed C)
    (hAM : Disjoint A M) (hMC : Disjoint M C) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ (B0 ∪ B1) = S)
    (hG : ⋃ i, U i = G) (hGS : G ⊆ S)
    (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (hstrip : G ∩ (B0 ∪ B1) ⊆ U a ∪ U b)
    (ha : Disjoint (U a) ((A ∪ M) ∪ C))
    (hb : Disjoint (U b) ((A ∪ M) ∪ C)) :
    (∀ i, U i ⊆ A ∪ C ∨ Disjoint (U i) (A ∪ C)) ∧
      (∀ i, U i ⊆ (A ∪ M) ∪ C ∨ Disjoint (U i) ((A ∪ M) ∪ C)) := by
  have hsub (i : I) : U i ⊆ G := by
    rw [← hG]
    exact subset_iUnion U i
  have hsmall : A ∪ C ⊆ (A ∪ M) ∪ C := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hcases (i : I) :
      (Disjoint (U i) ((A ∪ M) ∪ C)) ∨
      ((U i ⊆ A ∧ Disjoint (U i) M ∧ Disjoint (U i) C) ∨
        (U i ⊆ M ∧ Disjoint (U i) A ∧ Disjoint (U i) C) ∨
        (U i ⊆ C ∧ Disjoint (U i) A ∧ Disjoint (U i) M)) := by
    by_cases hia : i = a
    · subst i
      exact Or.inl ha
    by_cases hib : i = b
    · subst i
      exact Or.inl hb
    have hoff : Disjoint (U i) (B0 ∪ B1) := by
      apply disjoint_left.mpr
      intro x hx hxB
      rcases hstrip ⟨hsub i hx, hxB⟩ with hxa | hxb
      · exact disjoint_left.mp (hdisj hia) hx hxa
      · exact disjoint_left.mp (hdisj hib) hx hxb
    exact Or.inr (connected_component_in_one_exterior hA hM hC hAM hMC hAC
      hcover (hconn i) ((hsub i).trans hGS) hoff)
  constructor
  · intro i
    rcases hcases i with h | ⟨h, _, _⟩ | ⟨_, hA', hC'⟩ | ⟨h, _, _⟩
    · exact Or.inr (h.mono_right hsmall)
    · exact Or.inl (h.trans subset_union_left)
    · exact Or.inr (disjoint_union_right.mpr ⟨hA', hC'⟩)
    · exact Or.inl (h.trans subset_union_right)
  · intro i
    rcases hcases i with h | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inr h
    · exact Or.inl (h.trans (subset_union_left.trans subset_union_left))
    · exact Or.inl (h.trans (subset_union_right.trans subset_union_left))
    · exact Or.inl (h.trans subset_union_right)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.FiniteClosedComponentPartition
section
set_option maxHeartbeats 1200000
/-!
# Intrinsic component counts from a finite closed partition

A finite disjoint cover by nonempty connected closed pieces indexes the
actual connected components. Marked and unmarked component counts are
therefore computed from the pieces, independently of their parametrizations.
This identifies the geometric count used after double-curve surgery.
-/

set_option autoImplicit false

open Set Topology

namespace PoincareMT.M76.Dehn

/-- Every piece of a finite disjoint closed cover is also open. -/
theorem isClopen_of_finite_disjoint_closed_cover
    {X I : Type*} [TopologicalSpace X] [Finite I] (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = univ) (i : I) : IsClopen (U i) := by
  refine ⟨hclosed i, ?_⟩
  rw [← isClosed_compl_iff, compl_eq_univ_sdiff, ← hcover, iUnion_sdiff]
  apply isClosed_iUnion_of_finite
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simpa only [(hdisj hji).sdiff_eq_left] using hclosed j

/-- Construct the actual component-index equivalence, retaining the
membership characterization needed for marked component counts. -/
theorem exists_connected_components_equiv_of_finite_closed_partition
    {X I : Type*} [TopologicalSpace X] [Finite I] (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) :
    ∃ e : ConnectedComponents X ≃ I,
      ∀ (x : X) (i : I), e (ConnectedComponents.mk x) = i ↔ x ∈ U i := by
  let hc := isClopen_of_finite_disjoint_closed_cover U hclosed hdisj hcover
  let e := ConnectedComponents.equivOfIsClopenOfIsConnected hc hdisj hcover hconn
  refine ⟨e, ?_⟩
  intro x i
  constructor
  · intro h
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover x
    have hj' : e (ConnectedComponents.mk x) = j :=
      ConnectedComponents.equivOfIsClopenOfIsConnected_mk hc hdisj hcover hconn x hj
    exact (hj'.symm.trans h) ▸ hj
  · intro hx
    exact ConnectedComponents.equivOfIsClopenOfIsConnected_mk hc hdisj hcover hconn x hx

/-- Count actual connected components meeting a mark by their finite
geometric pieces. Both counts use the literal component quotient. -/
theorem connected_components_mark_counts_of_finite_closed_partition
    {X I : Type*} [TopologicalSpace X] [Finite I] (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) (Q : Set X) :
    (ConnectedComponents.mk '' Q).ncard = {i | (U i ∩ Q).Nonempty}.ncard ∧
      (ConnectedComponents.mk '' Q)ᶜ.ncard = {i | Disjoint (U i) Q}.ncard := by
  obtain ⟨e, he⟩ := exists_connected_components_equiv_of_finite_closed_partition
    U hclosed hdisj hcover hconn
  have himage : e '' (ConnectedComponents.mk '' Q) = {i | (U i ∩ Q).Nonempty} := by
    ext i
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hi⟩
      exact ⟨x, (he x i).mp hi, hx⟩
    · rintro ⟨x, hxU, hxQ⟩
      exact ⟨ConnectedComponents.mk x, ⟨x, hxQ, rfl⟩, (he x i).mpr hxU⟩
  constructor
  · rw [← himage, Set.ncard_image_of_injective _ e.injective]
  · have hcompl : e '' (ConnectedComponents.mk '' Q)ᶜ = {i | Disjoint (U i) Q} := by
      rw [e.image_compl, himage]
      ext i
      simp only [mem_compl_iff, mem_ofPred_eq, Set.not_nonempty_iff_eq_empty,
        disjoint_iff_inter_eq_empty]
    rw [← hcompl, Set.ncard_image_of_injective _ e.injective]


/-- The same intrinsic counts for a partition of a literal ambient carrier. -/
theorem connected_components_mark_counts_of_ambient_partition
    {X I : Type*} [TopologicalSpace X] [Finite I] {S : Set X} (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = S) (hconn : ∀ i, IsConnected (U i)) (Q : Set X) :
    (ConnectedComponents.mk '' ((Subtype.val : S → X) ⁻¹' Q)).ncard =
        {i | (U i ∩ Q).Nonempty}.ncard ∧
      (ConnectedComponents.mk '' ((Subtype.val : S → X) ⁻¹' Q))ᶜ.ncard =
        {i | Disjoint (U i) Q}.ncard := by
  let V (i : I) : Set S := (Subtype.val : S → X) ⁻¹' U i
  have hsub (i : I) : U i ⊆ S := by
    rw [← hcover]
    exact subset_iUnion U i
  have hvcover : ⋃ i, V i = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    change ∃ i, (x : X) ∈ U i
    exact mem_iUnion.mp (hcover.symm ▸ x.property)
  have hvconn (i : I) : IsConnected (V i) := by
    let : ConnectedSpace (U i) := isConnected_iff_connectedSpace.mp (hconn i)
    let c : U i → S := fun x ↦ ⟨x, hsub i x.property⟩
    have hc : Continuous c := continuous_subtype_val.subtype_mk _
    have hr : range c = V i := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    exact hr ▸ isConnected_range hc
  have hvdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)) :=
    fun i j hij ↦ (hdisj hij).preimage _
  have h := connected_components_mark_counts_of_finite_closed_partition V
    (fun i ↦ (hclosed i).preimage continuous_subtype_val) hvdisj hvcover hvconn
    ((Subtype.val : S → X) ⁻¹' Q)
  have hmeet (i : I) :
      (V i ∩ ((Subtype.val : S → X) ⁻¹' Q)).Nonempty ↔ (U i ∩ Q).Nonempty := by
    constructor
    · rintro ⟨x, hx, hq⟩
      exact ⟨x, hx, hq⟩
    · rintro ⟨x, hx, hq⟩
      exact ⟨⟨x, hsub i hx⟩, hx, hq⟩
  have havoid (i : I) :
      Disjoint (V i) ((Subtype.val : S → X) ⁻¹' Q) ↔ Disjoint (U i) Q := by
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty,
      ← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, hmeet]
  simpa only [hmeet, havoid] using h

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.Counts
section
set_option maxHeartbeats 1200000
/-!
# Intrinsic counts of the actual disk double components

The source double locus is defined by distinct points with equal target
values. Counts refer to its connected-component quotient and literal
boundary, independently of a graph, triangulation or surgery history.
For an ordinary finite double locus these count its proper source arcs
and its source circles. See Dehn022, sections 10--11.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- The actual distinct-point double locus on a specified source. -/
def doubleLocusOn {E X : Type*} (f : E → X) (S : Set E) : Set E :=
  {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y}

/-- Number of actual double components meeting the source boundary. -/
noncomputable def doubleBoundaryComponentCount {E X : Type*} [TopologicalSpace E]
    (f : E → X) (S Q : Set E) : ℕ :=
  (ConnectedComponents.mk '' ((Subtype.val : doubleLocusOn f S → E) ⁻¹' Q)).ncard

/-- Number of actual double components avoiding the source boundary. -/
noncomputable def doubleInteriorComponentCount {E X : Type*} [TopologicalSpace E]
    (f : E → X) (S Q : Set E) : ℕ :=
  (ConnectedComponents.mk '' ((Subtype.val : doubleLocusOn f S → E) ⁻¹' Q))ᶜ.ncard

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.OriginalResolution
section
set_option maxHeartbeats 1200000
/-!
# Whole original double components in the actual resolution exteriors

The selected source arcs are the two actual strip centers. The original
full tube-preimage equation removes both, while every other component
lies wholly in one exterior disk. This supplies the retention and strict
removal facts for the intrinsic component-count theorem.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Derive whole-component retention and deletion of an actual boundary
component from the original tube and the constructed exterior geometry. -/
theorem OriginalResolutionWordExclusionData.whole_double_components
    {X I : Type*} [TopologicalSpace X]
    {f : V2 → X} {Z : Set X} {base : Z} {H : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    (D : OriginalResolutionWordExclusionData f Z base H c τ (1 / 4))
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (U : I → Set V2) (a b : I)
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    (∀ i, U i ⊆ D.A ∪ D.C ∨ Disjoint (U i) (D.A ∪ D.C)) ∧
      (∀ i, U i ⊆ (D.A ∪ D.M) ∪ D.C ∨ Disjoint (U i) ((D.A ∪ D.M) ∪ D.C)) ∧
      (U a ∩ Q2).Nonempty ∧
      ¬ U a ⊆ D.A ∪ D.C ∧ ¬ U a ⊆ (D.A ∪ D.M) ∪ D.C := by
  have hcenters := original_strip_centers_disjoint_exteriors c hci D.s0 D.s1
    (by simpa only [inter_comm] using D.strip0A) D.oppositeA.inter_eq
    (by simpa only [inter_comm] using D.strip0M)
    (by simpa only [inter_comm] using D.strip1M) D.oppositeC.inter_eq
    (by simpa only [inter_comm] using D.strip1C)
  have hstrip : doubleLocusOn f D2 ∩
      ((c false '' source) ∪ (c true '' source)) ⊆ U a ∪ U b := by
    rw [ha, hb]
    exact (original_double_locus_inter_strips c hcS hdisj hτ hfull h0 h1).subset
  have ha' : Disjoint (U a) ((D.A ∪ D.M) ∪ D.C) := ha ▸ hcenters.1
  have hb' : Disjoint (U b) ((D.A ∪ D.M) ∪ D.C) := hb ▸ hcenters.2
  obtain ⟨hwholeU, hwholeV⟩ := whole_components_of_selected_strip_pair U a b
    D.diskA.isCompact.isClosed D.diskM.isCompact.isClosed D.diskC.isCompact.isClosed
    D.disjointAM D.disjointMC D.disjointAC D.cover hcover (fun _ h ↦ h.1)
    hconn hpairwise hstrip ha' hb'
  have hx : c false (0, 0) ∈ U a := by
    rw [ha]
    exact ⟨(0, 0), ⟨by norm_num, rfl⟩, rfl⟩
  have hxQ : c false (0, 0) ∈ Q2 :=
    (hcQ false (0, 0) (by norm_num [source])).mpr (Or.inl rfl)
  have hnotV : ¬ U a ⊆ (D.A ∪ D.M) ∪ D.C :=
    fun h ↦ disjoint_left.mp ha' hx (h hx)
  have hsmall : D.A ∪ D.C ⊆ (D.A ∪ D.M) ∪ D.C := by
    rintro x (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  exact ⟨hwholeU, hwholeV, ⟨_, hx, hxQ⟩, fun h ↦ hnotV (h.trans hsmall), hnotV⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedImages
section
set_option maxHeartbeats 1200000
/-!
# Images of retained whole double components

An injective continuous copy of the retained source carries its compact
connected pieces to a disjoint compact connected partition. Whole-rim
membership is preserved pointwise, hence so is the arc/circle distinction.
-/

set_option autoImplicit false

open Set Topology

namespace PoincareMT.M76.Dehn

/-- Taking a source subtype does not change a whole retained component. -/
theorem retained_component_preimage
    {E : Type*} [TopologicalSpace E] {K U : Set E} (hUK : U ⊆ K)
    (hc : IsCompact U) (hn : IsConnected U) :
    IsCompact ((Subtype.val : K → E) ⁻¹' U) ∧
      IsConnected ((Subtype.val : K → E) ⁻¹' U) := by
  have hr : (Subtype.val : K → E) '' ((Subtype.val : K → E) ⁻¹' U) = U :=
    image_preimage_eq_iff.mpr (by simpa using hUK)
  refine ⟨IsEmbedding.subtypeVal.isCompact_iff.mpr (hr.symm ▸ hc), ?_⟩
  refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.mp (hr.symm ▸ hn.isPreconnected)⟩
  obtain ⟨x, hx⟩ := hn.nonempty
  exact ⟨⟨x, hUK hx⟩, hx⟩

/-- The actual retained-piece images form a compact connected disjoint
family, with exactly the original boundary incidence. -/
theorem retained_component_image_properties
    {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {K Q : Set E} {Q' : Set Y} (U : I → Set E) (P : I → Prop)
    (j : K → Y) (hj : Function.Injective j) (hc : Continuous j)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (hretain : ∀ i, P i → U i ⊆ K) (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q) :
    let V (i : {i // P i}) := j '' ((Subtype.val : K → E) ⁻¹' U i.val)
    (∀ i, IsCompact (V i) ∧ IsConnected (V i)) ∧
      Pairwise (fun i l ↦ Disjoint (V i) (V l)) ∧
      (∀ i, (V i ∩ Q').Nonempty ↔ (U i.val ∩ Q).Nonempty) ∧
      (∀ i, Disjoint (V i) Q' ↔ Disjoint (U i.val) Q) := by
  dsimp only
  have hmeet (i : {i // P i}) :
      (j '' ((Subtype.val : K → E) ⁻¹' U i.val) ∩ Q').Nonempty ↔
        (U i.val ∩ Q).Nonempty := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, hx, (hmark x).mp hq⟩
    · rintro ⟨x, hx, hq⟩
      let xK : K := ⟨x, hretain i.val i.property hx⟩
      exact ⟨j xK, ⟨xK, hx, rfl⟩, (hmark xK).mpr hq⟩
  refine ⟨?_, ?_, hmeet, ?_⟩
  · intro i
    obtain ⟨hcompact', hconn'⟩ := retained_component_preimage
      (hretain i.val i.property) (hcompact i.val) (hconn i.val)
    exact ⟨hcompact'.image hc, hconn'.image _ hc.continuousOn⟩
  · intro i l hil
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy : y = x := hj heq
    subst y
    exact disjoint_left.mp (hdisj (fun h ↦ hil (Subtype.ext h))) hx hy
  · intro i
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty,
      ← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, hmeet]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedPairs
section
set_option maxHeartbeats 1200000
/-!
# Surviving paired components of the original double locus

Restricting a disk map to retained whole source components preserves a
double component exactly when its partner is retained too. The survivor
set is derived from the literal equality relation of the old map.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- The actual double locus on a retained subset is the union of those
whole old components whose partners are also retained. -/
theorem retained_double_locus_eq_paired_components
    {E X I : Type*} {S G K : Set E} {f : E → X}
    (U : I → Set E) (mate : I → I) (partner : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hpartner : ∀ x : G, f x = f (partner x))
    (hne : ∀ x : G, (x : E) ≠ partner x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (partner x : E))
    (hmate : ∀ (i : I) (x : G), (x : E) ∈ U i → (partner x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} =
      (Subtype.val : K → E) ⁻¹'
        (⋃ i : {i : I // U i ⊆ K ∧ U (mate i) ⊆ K}, U i.val) := by
  have hsub (i : I) : U i ⊆ G := by
    rw [← hcover]
    exact subset_iUnion U i
  have hretain (i : I) {x : E} (hx : x ∈ U i) (hxK : x ∈ K) : U i ⊆ K := by
    rcases hwhole i with h | h
    · exact h
    · exact False.elim (disjoint_left.mp h hx hxK)
  ext x
  constructor
  · rintro ⟨y, hxy, hne'⟩
    have hxG : (x : E) ∈ G := hG.symm ▸ ⟨hKS x.property, y, hKS y.property, hxy, hne'⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm ▸ hxG)
    have hpy : (partner ⟨x, hxG⟩ : E) = y := (hunique ⟨x, hxG⟩ y
      (hKS y.property) hxy hne').symm
    have hym : (y : E) ∈ U (mate i) := hpy ▸ hmate i ⟨x, hxG⟩ hxi
    exact mem_iUnion.mpr ⟨⟨i, hretain i hxi x.property, hretain (mate i) hym y.property⟩, hxi⟩
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    let xG : G := ⟨x, hsub i.val hxi⟩
    have hpK : (partner xG : E) ∈ K := i.property.2 (hmate i.val xG hxi)
    exact ⟨⟨partner xG, hpK⟩, hpartner xG, hne xG⟩

/-- The old full relation also recovers the whole original carrier after
forgetting a source-subtype witness. -/
theorem image_retained_double_locus_eq_paired_components
    {E X I : Type*} {S G K : Set E} {f : E → X}
    (U : I → Set E) (mate : I → I) (partner : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hpartner : ∀ x : G, f x = f (partner x))
    (hne : ∀ x : G, (x : E) ≠ partner x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (partner x : E))
    (hmate : ∀ (i : I) (x : G), (x : E) ∈ U i → (partner x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    (Subtype.val : K → E) '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} =
      ⋃ i : {i : I // U i ⊆ K ∧ U (mate i) ⊆ K}, U i.val := by
  rw [retained_double_locus_eq_paired_components U mate partner hG hcover
    hpartner hne hunique hmate hKS hwhole]
  apply image_preimage_eq_iff.mpr
  simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using
    (iUnion_subset fun i : {i : I // U i ⊆ K ∧ U (mate i) ⊆ K} ↦ i.property.1)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.RetainedModels
section
set_option maxHeartbeats 1200000
/-!
# Finite PL models of retained double components

The actual normalized copies allow finite PL representatives on their
entire retained domains. They carry interval components with their exact
rim boundary, and reconstruct simple simplicial polygons for interior
circle components. See Hudson 1969, pp. 15--19.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1

/-- Disjoint finite PL source representatives paste to a representative
of the literal joined copy map. -/
theorem joinSourceCopies_exists_finitePL_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Set E} (hAB : Disjoint A B) (jA : A → F) (jB : B → F)
    (hA : ∃ J : E → F, FinitePiecewiseAffineOn J A ∧ ∀ x : A, J x = jA x)
    (hB : ∃ J : E → F, FinitePiecewiseAffineOn J B ∧ ∀ x : B, J x = jB x) :
    ∃ J : E → F, FinitePiecewiseAffineOn J (A ∪ B) ∧
      ∀ x : (A ∪ B : Set E), J x = joinSourceCopies hAB jA jB x := by
  classical
  obtain ⟨JA, hJA, hJAval⟩ := hA
  obtain ⟨JB, hJB, hJBval⟩ := hB
  let J : E → F := fun x ↦ if x ∈ A then JA x else JB x
  have hJA' : FinitePiecewiseAffineOn J A :=
    hJA.congr (fun x hx ↦ by simp [J, hx])
  have hJB' : FinitePiecewiseAffineOn J B := hJB.congr (fun x hx ↦ by
    have hxA : x ∉ A := fun ha ↦ disjoint_left.mp hAB ha hx
    simp [J, hxA])
  refine ⟨J, finitePiecewiseAffineOn_union hJA' hJB', ?_⟩
  intro x
  rcases x.property with hx | hx
  · rw [joinSourceCopies_left hAB jA jB x hx]
    simpa [J, hx] using hJAval ⟨x, hx⟩
  · rw [joinSourceCopies_right hAB jA jB x hx]
    have hxA : (x : E) ∉ A := fun ha ↦ disjoint_left.mp hAB ha hx
    simpa [J, hxA] using hJBval ⟨x, hx⟩

/-- The component model used by a proper finite PL double-locus family. -/
def HasRetainedComponentModel (U : Set V2) : Prop :=
  IsFinitePLBallPair ℝ U (U ∩ Q2) ∨
    ∃ (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = U ∧ Disjoint U Q2

/-- An interval keeps its complete boundary as the intersection with
the full new source rim. -/
theorem retained_interval_image
    {S U : Set V2} {j : S → V2}
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (hboundary : ∀ x : S, j x ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hUS : U ⊆ S) (hU : IsFinitePLBallPair ℝ U (U ∩ Q2)) :
    IsFinitePLBallPair ℝ (j '' (Subtype.val ⁻¹' U))
      ((j '' (Subtype.val ⁻¹' U)) ∩ Q2) := by
  have hbd : j '' (Subtype.val ⁻¹' (U ∩ Q2)) =
      (j '' (Subtype.val ⁻¹' U)) ∩ Q2 := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hboundary x).mpr hq⟩
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, ⟨hx, (hboundary x).mp hq⟩, rfl⟩
  exact hbd ▸ source_copy_image_ballPair hPL hj hU hUS

/-- An interior polygon produces an actual embedded simplicial polygon
with exactly the retained image as boundary, still avoiding the rim. -/
theorem retained_polygon_image
    {S U : Set V2} {j : S → V2}
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (hboundary : ∀ x : S, j x ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hUS : U ⊆ S) {n : ℕ} (P : Polygon V2 (n + 3))
    (hPi : Function.Injective P) (hPe : P.HasSimplicialEdges)
    (hPU : P.boundary ℝ = U) (hdisj : Disjoint U Q2) :
    ∃ (m : ℕ) (R : Polygon V2 (m + 3)), Function.Injective R ∧
      R.HasSimplicialEdges ∧ R.boundary ℝ = j '' (Subtype.val ⁻¹' U) ∧
      Disjoint (j '' (Subtype.val ⁻¹' U)) Q2 := by
  obtain ⟨J, hJ, hJval⟩ := hPL
  have hJP : InjOn J (P.boundary ℝ) := by
    rw [hPU]
    intro x hx y hy heq
    exact congrArg Subtype.val (hj ((hJval ⟨x, hUS hx⟩).symm.trans
      (heq.trans (hJval ⟨y, hUS hy⟩))))
  obtain ⟨m, R, hRi, hRe, hRb⟩ := P.exists_polygon_finitePL_image hPe hPi hJ
    (hPU ▸ hUS) hJP
  have himage : J '' U = j '' (Subtype.val ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hUS hx⟩, hx, (hJval ⟨x, hUS hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hJval x⟩
  refine ⟨m, R, hRi, hRe, hRb.trans (by rw [hPU, himage]), ?_⟩
  apply disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hq
  exact disjoint_left.mp hdisj hx ((hboundary x).mp hq)

/-- A finite PL copy preserving full rim membership preserves both
component models; the circle conclusion includes an actual new polygon. -/
theorem retained_component_model_image
    {S U : Set V2} {j : S → V2}
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (hboundary : ∀ x : S, j x ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hUS : U ⊆ S) (hU : HasRetainedComponentModel U) :
    HasRetainedComponentModel (j '' (Subtype.val ⁻¹' U)) := by
  rcases hU with hinterval | ⟨n, P, hPi, hPe, hPU, hdisj⟩
  · exact Or.inl (retained_interval_image hPL hj hboundary hUS hinterval)
  · exact Or.inr (retained_polygon_image hPL hj hboundary hUS P hPi hPe hPU hdisj)

namespace PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}

/-- The complete actual retained upper and alternate maps have finite PL
ambient representatives, including all their literal source-copy values. -/
theorem OriginalNormalizedResolutionPairData.retained_finitePL_extensions
    (P : OriginalNormalizedResolutionPairData e D) :
    (∃ J : V2 → V2, FinitePiecewiseAffineOn J (D.A ∪ D.C) ∧
      ∀ x : (D.A ∪ D.C : Set V2), J x = P.retainedUpperCopy x) ∧
    (∃ J : V2 → V2, FinitePiecewiseAffineOn J ((D.A ∪ D.M) ∪ D.C) ∧
      ∀ x : ((D.A ∪ D.M) ∪ D.C : Set V2), J x = P.retainedAlternateCopy x) := by
  obtain ⟨jA, _, jC, hA, _, hC, hAval, _, hCval⟩ :=
    P.sourceU.exists_finitePL_source_extensions
  obtain ⟨kA, _, kM, _, kC, hkA, _, hkM, _, hkC, hkAval, _, hkMval, _, hkCval⟩ :=
    P.sourceV.exists_finitePL_source_extensions
  exact ⟨joinSourceCopies_exists_finitePL_extension D.disjointAC _ _
      ⟨jA, hA, hAval⟩ ⟨jC, hC, hCval⟩,
    joinSourceCopies_exists_finitePL_extension
      (disjoint_union_left.mpr ⟨D.disjointAC, D.disjointMC⟩) _ _
      (joinSourceCopies_exists_finitePL_extension D.disjointAM _ _
        ⟨kA, hkA, hkAval⟩ ⟨kM, hkM, hkMval⟩) ⟨kC, hkC, hkCval⟩⟩

/-- Every surviving original component keeps its exact interval or
polygon model in either actual normalized candidate. -/
theorem OriginalNormalizedResolutionPairData.retained_component_models
    (P : OriginalNormalizedResolutionPairData e D)
    (hτ : InjOn τ tube)
    (hfull : D2 ∩ f ⁻¹' (τ '' tube) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    (∀ U, U ⊆ D.A ∪ D.C → HasRetainedComponentModel U →
      HasRetainedComponentModel (P.retainedUpperCopy '' (Subtype.val ⁻¹' U))) ∧
    (∀ U, U ⊆ (D.A ∪ D.M) ∪ D.C → HasRetainedComponentModel U →
      HasRetainedComponentModel (P.retainedAlternateCopy '' (Subtype.val ⁻¹' U))) := by
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  obtain ⟨hPLU, hPLV⟩ := P.retained_finitePL_extensions
  exact ⟨fun _ hUS hU ↦ retained_component_model_image hPLU factsU.injective
      factsU.boundary hUS hU,
    fun _ hUS hU ↦ retained_component_model_image hPLV factsV.injective
      factsV.boundary hUS hU⟩

omit [TopologicalSpace X] in
/-- Exact modelled partition of the new double locus, indexed by the old
components for which both members of the pair are retained. -/
theorem RetainedSquareMapFacts.component_model_partition
    {I : Type*} {g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j)
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J K ∧ ∀ x : K, J x = j x)
    (U : I → Set V2) (mate : I → I)
    (partner : doubleLocusOn f D2 → doubleLocusOn f D2)
    (hcover : ⋃ i, U i = doubleLocusOn f D2)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i k ↦ Disjoint (U i) (U k)))
    (hmodel : ∀ i, HasRetainedComponentModel (U i))
    (hpartner : ∀ x : doubleLocusOn f D2, f x = f (partner x))
    (hne : ∀ x : doubleLocusOn f D2, (x : V2) ≠ partner x)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (partner x : V2) ∈ U (mate i))
    (hwhole : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    let V (i : {i // U i ⊆ K ∧ U (mate i) ⊆ K}) :=
      j '' (Subtype.val ⁻¹' U i.val)
    (⋃ i, V i) = doubleLocusOn g D2 ∧
      (∀ i, HasRetainedComponentModel (V i)) ∧
      (∀ i, IsCompact (V i) ∧ IsConnected (V i)) ∧
      Pairwise (fun i k ↦ Disjoint (V i) (V k)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show doubleLocusOn g D2 = _ from facts.double_locus,
      retained_double_locus_eq_paired_components U mate partner rfl hcover
        hpartner hne hunique hmate facts.old_subset hwhole]
    simp only [preimage_iUnion, image_iUnion]
  · intro i
    exact retained_component_model_image hPL facts.injective facts.boundary
      i.property.1 (hmodel i.val)
  · obtain ⟨hcompact', hdisj', _, _⟩ := retained_component_image_properties
      U (fun i ↦ U i ⊆ K ∧ U (mate i) ⊆ K) j facts.injective facts.continuous
      hcompact hconn hpairwise (fun _ h ↦ h.1) facts.boundary
    exact ⟨hcompact', hdisj'⟩

/-- Both actual resolutions preserve the complete original component
models on their exact surviving partitions; all retention facts are
derived from the original strips and selected center components. -/
theorem OriginalNormalizedResolutionPairData.retained_component_partitions
    {I : Type*} (P : OriginalNormalizedResolutionPairData e D)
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
    (hpairwise : Pairwise (fun i k ↦ Disjoint (U i) (U k)))
    (hmodel : ∀ i, HasRetainedComponentModel (U i))
    (hpartner : ∀ x : doubleLocusOn f D2, f x = f (partner x))
    (hne : ∀ x : doubleLocusOn f D2, (x : V2) ≠ partner x)
    (hunique : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (partner x : V2))
    (hmate : ∀ (i : I) (x : doubleLocusOn f D2),
      (x : V2) ∈ U i → (partner x : V2) ∈ U (mate i))
    (a b : I) (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    let VU (i : {i // U i ⊆ D.A ∪ D.C ∧ U (mate i) ⊆ D.A ∪ D.C}) :=
      P.retainedUpperCopy '' (Subtype.val ⁻¹' U i.val)
    let VV (i : {i // U i ⊆ (D.A ∪ D.M) ∪ D.C ∧
        U (mate i) ⊆ (D.A ∪ D.M) ∪ D.C}) :=
      P.retainedAlternateCopy '' (Subtype.val ⁻¹' U i.val)
    ((⋃ i, VU i) = doubleLocusOn P.gU D2 ∧
      (∀ i, HasRetainedComponentModel (VU i)) ∧
      (∀ i, IsCompact (VU i) ∧ IsConnected (VU i)) ∧
      Pairwise (fun i k ↦ Disjoint (VU i) (VU k))) ∧
    ((⋃ i, VV i) = doubleLocusOn P.gV D2 ∧
      (∀ i, HasRetainedComponentModel (VV i)) ∧
      (∀ i, IsCompact (VV i) ∧ IsConnected (VV i)) ∧
      Pairwise (fun i k ↦ Disjoint (VV i) (VV k))) := by
  obtain ⟨hwholeU, hwholeV, _, _, _⟩ := D.whole_double_components
    hci hcS hcQ hdisj hτ hfull h0 h1 U a b hcover hconn hpairwise ha hb
  obtain ⟨factsU, factsV⟩ := P.retained_fibers hτ hfull h0 h1 hfZ
  obtain ⟨hPLU, hPLV⟩ := P.retained_finitePL_extensions
  exact ⟨factsU.component_model_partition hPLU U mate partner hcover
      hcompact hconn hpairwise hmodel hpartner hne hunique hmate hwholeU,
    factsV.component_model_partition hPLV U mate partner hcover
      hcompact hconn hpairwise hmodel hpartner hne hunique hmate hwholeV⟩

end PolygonalCrossingResolution
end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.OrdinaryModel
section
set_option maxHeartbeats 1200000
/-!
# Finite ordinary double curves of a raw PL disk

This geometric model records the literal double locus, its finite
interval or polygon components, its finite PL partner involution and
its complete local two-plane crossing charts. It is preserved by the
constructed surgeries and has no embedded-disk conclusion as a field.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- The actual finite paired double-curve geometry used at each surgery
stage. All sets and partners belong to this same literal disk map. -/
structure OrdinaryDoubleCurveModel {X ι : Type*} [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3) (f : V2 → X) (R : Set X) where
  Index : Type
  finiteIndex : Finite Index
  pieces : Index → Set V2
  mate : Index → Index
  mate_involutive : Function.Involutive mate
  cover : ⋃ i, pieces i = doubleLocusOn f D2
  compact : ∀ i, IsCompact (pieces i)
  connected : ∀ i, IsConnected (pieces i)
  disjoint : Pairwise (fun i k ↦ Disjoint (pieces i) (pieces k))
  models : ∀ i, HasRetainedComponentModel (pieces i)
  partner : doubleLocusOn f D2 ≃ₜ doubleLocusOn f D2
  partnerPL : partner.IsFinitePL
  partner_involutive : Function.Involutive partner
  partner_value : ∀ x, f (partner x) = f x
  partner_free : ∀ x, (partner x : V2) ≠ x
  partner_rim : ∀ x, (partner x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2
  unique_partner : ∀ (x : doubleLocusOn f D2) (y : V2), y ∈ D2 →
    f x = f y → (x : V2) ≠ y → y = (partner x : V2)
  partner_component : ∀ (i : Index) (x : doubleLocusOn f D2),
    (x : V2) ∈ pieces i → (partner x : V2) ∈ pieces (mate i)
  crossings : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → f x = f y →
    Nonempty (RawCrossingChart e f R x y)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.OriginalOrdinaryDoubleComponents
section
set_option maxHeartbeats 1200000
/-!
# The ordinary graph of the recomputed double locus

Recompute the whole double relation from the actual marked upper disk.
Coordinate exchange, conjugated by its constructed first-projection
homeomorphism, gives the unique partner on the source double locus.
The full D2 chart equations then construct the whole source segment
germs, the dimension bound and degrees, with every rim point retained
as a leaf. Component classification and paired physical arcs follow in
the actual component assembly. D2 itself is not proved in this file.
See Hatcher pp. 45--46, signed-tube revision 2, A.8, and the construction
note `2026-09-24-ordinary-double-components-construction.md`.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open Filter
open scoped Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Recompute the literal source double locus and construct its unique
partner homeomorphism from the same marked disk. The exact relation,
both finite PL directions, fixed-point-free involution and whole-rim
equation are retained. This is the partner construction in signed-tube
A.8; no supplied graph or partner data occur among the inputs. -/
theorem Step.exists_original_double_partner
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (new : StageMarkedDisk t R Fmark base Jgroup) :
    ∃ (L : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
      (first : L.space ≃ₜ G.space) (partner : G.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
        step.projection (step.inclusion (new.map z.1)) =
          step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y))} ∧
      first.IsFinitePL ∧ first.symm.IsFinitePL ∧
      (∀ z : L.space, (first z : V2) = z.val.1) ∧
      partner.IsFinitePL ∧ partner.symm.IsFinitePL ∧
      (∀ x : G.space, (partner x : V2) = (first.symm x).val.2) ∧
      Function.Involutive partner ∧ (∀ x : G.space, partner x ≠ x) ∧
      (∀ x : G.space,
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map (partner x)))) ∧
      (∀ (x : G.space) (y : V2), y ∈ D → (x : V2) ≠ y →
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y)) → y = (partner x : V2)) ∧
      ∀ x : G.space, (partner x : V2) ∈ Rim ↔ (x : V2) ∈ Rim := by
  classical
  obtain ⟨K, hK, hKs⟩ := SimplicialComplex.exists_finite_coordinate_closedBall
    (0 : V2) (r := 1) zero_le_one
  have hj : PolyhedralPLInCharts t.charts new.map K.space := by
    simpa only [hKs] using new.piecewiseAffine
  have hji : IsEmbedding (fun x : K.space => new.map x) :=
    new.embedding.comp (Homeomorph.setCongr hKs).isEmbedding
  obtain ⟨L, G, first, hL, hG, hLs, hGs, hfirst, hfirstinv, hfirstval⟩ :=
    step.exists_finite_double_source_polyhedron K hK hj hji
  simp only [hKs] at hLs hGs
  have hswap (z : L.space) : z.val.swap ∈ L.space := by
    have hz := hLs.subset z.property
    exact hLs.symm.subset ⟨hz.2.1, hz.1, hz.2.2.1.symm, Ne.symm hz.2.2.2⟩
  let swap : L.space ≃ₜ L.space := {
    toFun := fun z => ⟨z.val.swap, hswap z⟩
    invFun := fun z => ⟨z.val.swap, hswap z⟩
    left_inv := fun z => Subtype.ext (Prod.swap_swap z.val)
    right_inv := fun z => Subtype.ext (Prod.swap_swap z.val)
    continuous_toFun :=
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _ }
  have hswapPL : swap.IsFinitePL := by
    let A := (ContinuousLinearEquiv.prodComm ℝ V2 V2).toContinuousLinearMap.toContinuousAffineMap
    exact ⟨Prod.swap, ⟨L, hL, rfl, L.affineOnFaces_affine A⟩, fun _ => rfl⟩
  let partner := first.symm.trans (swap.trans first)
  have hpartnerPL : partner.IsFinitePL := hfirstinv.trans (hswapPL.trans hfirst)
  have hfirstback (x : G.space) : (first.symm x).val.1 = (x : V2) := by
    rw [← hfirstval, first.apply_symm_apply]
  have hpartnerval (x : G.space) :
      (partner x : V2) = (first.symm x).val.2 := by
    exact hfirstval (swap (first.symm x))
  have hinvolution : Function.Involutive partner := by
    intro x
    apply first.symm.injective
    change first.symm (first (swap (first.symm (first (swap (first.symm x)))))) =
      first.symm x
    simp only [first.symm_apply_apply]
    exact Subtype.ext (Prod.swap_swap (first.symm x).val)
  have hnoFixed (x : G.space) : partner x ≠ x := by
    intro heq
    have hz := hLs.subset (first.symm x).property
    apply hz.2.2.2
    exact (hfirstback x).trans ((congrArg Subtype.val heq).symm.trans (hpartnerval x))
  have hvalue (x : G.space) :
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map (partner x))) := by
    have hz := (hLs.subset (first.symm x).property).2.2.1
    rwa [hfirstback, ← hpartnerval] at hz
  refine ⟨L, G, first, partner, hL, hG, hLs, hGs, hfirst, hfirstinv,
    hfirstval, hpartnerPL, hpartnerPL.symm, hpartnerval, hinvolution, hnoFixed,
    hvalue, ?_, ?_⟩
  · intro x y hy hne heq
    let z : L.space := ⟨((x : V2), y),
      hLs.symm.subset ⟨(hGs.subset x.property).1, hy, heq, hne⟩⟩
    have hz : first z = x := Subtype.ext (hfirstval z)
    have hinv : first.symm x = z := by rw [← hz, first.symm_apply_apply]
    rw [hpartnerval, hinv]
  · intro x
    have hxD := (hGs.subset x.property).1
    have hyD := (hGs.subset (partner x).property).1
    rw [← new.whole_boundary_iff ⟨partner x, hyD⟩,
      ← new.whole_boundary_iff ⟨x, hxD⟩, step.frontier_preimage R]
    change step.projection (step.inclusion (new.map (partner x))) ∈
        frontier (s.projection ⁻¹' R) ↔
      step.projection (step.inclusion (new.map x)) ∈ frontier (s.projection ⁻¹' R)
    rw [← hvalue x]

open Classical in
/-- Full D2 equations for the same actual disk construct the complete
one-segment rim germs and two-segment interior germs of its freshly
recomputed source double locus. Inverse parameters come from the actual
clipped branch images; no graph-degree or source-germ hypothesis is used.
See signed-tube A.8 and its reviewed component construction note. -/
theorem Step.exists_original_ordinary_double_graph
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (new : StageMarkedDisk t R Fmark base Jgroup)
    (hD2 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (T : OpenPartialHomeomorph s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    ∃ (G : SimplicialComplex ℝ V2) (partner : G.space ≃ₜ G.space),
      G.faces.Finite ∧
      G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y))} ∧
      partner.IsFinitePL ∧ partner.symm.IsFinitePL ∧
      Function.Involutive partner ∧ (∀ x : G.space, partner x ≠ x) ∧
      (∀ x : G.space,
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map (partner x)))) ∧
      (∀ (x : G.space) (y : V2), y ∈ D → (x : V2) ≠ y →
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y)) → y = (partner x : V2)) ∧
      (∀ x : G.space, (partner x : V2) ∈ Rim ↔ (x : V2) ∈ Rim) ∧
      (∀ x ∈ G.space, ∃ u v : V2, u ≠ x ∧ v ≠ x ∧
        (x ∈ Rim → u = v) ∧
        (x ∉ Rim → segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧
        ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard =
        if (v : V2) ∈ Rim then 1 else 2) ∧
      G.space ∩ Rim = (Subtype.val : G.vertices → V2) ''
        {v | (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1} := by
  classical
  obtain ⟨_L, G, _first, partner, _hL, hG, _hLs, hGs, _hfirst, _hfirstinv,
    _hfirstval, hpartner, hpartnerinv, _hpartnerval, hinvolution, hnoFixed,
    hvalue, hunique, hrim⟩ := step.exists_original_double_partner new
  suffices hgerms : ∀ x ∈ G.space, ∃ u v : V2, u ≠ x ∧ v ≠ x ∧
      (x ∈ Rim → u = v) ∧
      (x ∉ Rim → segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v by
    have hlocal (x : G.space) : ∃ U : Set V2, IsOpen U ∧ (x : V2) ∈ U ∧
        ∃ F : Finset (AffineSubspace ℝ V2),
          (∀ A ∈ F, Module.finrank ℝ A.direction ≤ 1) ∧
          ∀ z ∈ G.space ∩ U, ∃ A ∈ F, z ∈ A := by
      obtain ⟨u, v, _hu, _hv, _hboundary, _hinter, hnear⟩ := hgerms x x.property
      obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.mp hnear
      refine ⟨U, hU, hxU, {affineSpan ℝ ({(x : V2), u} : Set V2),
        affineSpan ℝ ({(x : V2), v} : Set V2)}, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> rw [direction_affineSpan]
        · exact (collinear_pair ℝ (x : V2) u).finrank_le_one
        · exact (collinear_pair ℝ (x : V2) v).finrank_le_one
      · intro z hz
        rcases (hUsub hz.2).mp hz.1 with hzu | hzv
        · exact ⟨_, Finset.mem_insert_self _ _,
            convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzu)⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzv)⟩
    choose U hU hxU F hFdim hFcover using hlocal
    obtain ⟨I, hI⟩ := (G.isCompact_space_of_finite hG).elim_finite_subcover U hU
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    let cover := I.biUnion F
    have hdim : ∀ A ∈ cover, Module.finrank ℝ A.direction ≤ 1 := by
      intro A hA
      obtain ⟨x, _hx, hAF⟩ := Finset.mem_biUnion.mp hA
      exact hFdim x A hAF
    have hcover : ∀ x ∈ G.space, ∃ A ∈ cover, x ∈ A := by
      intro x hx
      obtain ⟨z, hzI, hxU⟩ := mem_iUnion₂.mp (hI hx)
      obtain ⟨A, hA, hxA⟩ := hFcover z x ⟨hx, hxU⟩
      exact ⟨A, Finset.mem_biUnion.mpr ⟨z, hzI, hA⟩, hxA⟩
    have hcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
      fun _ ha => G.face_card_le_of_finite_affine_cover cover hdim hcover ha
    have hlinkspace (v : G.vertices) : (G.link (v : V2)).space =
        (G.faceLink {(v : V2)}).vertices := by
      rw [← G.faceLink_singleton_eq_link]
      apply subset_antisymm
      · intro z hz
        obtain ⟨a, ha, hza⟩ := SimplicialComplex.mem_space_iff.mp hz
        have hbound := G.card_add_card_le_of_mem_faceLink hcard {(v : V2)} ha
        have hpos := Finset.card_pos.mpr ((G.faceLink {(v : V2)}).nonempty_of_mem_faces ha)
        simp only [Finset.card_singleton] at hbound
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show a.card = 1 by omega)
        have hza' : z = a := by
          simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hza
        exact hza'.symm ▸ ha
      · exact (G.faceLink {(v : V2)}).vertices_subset_space
    have hdegree (v : G.vertices) :
        (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard =
          if (v : V2) ∈ Rim then 1 else 2 := by
      obtain ⟨u, w, hu, hw, hboundary, hinter, hnear⟩ :=
        hgerms v (G.vertices_subset_space v.property)
      let e : V2 ≃ᴬ[ℝ] V2 := ContinuousAffineEquiv.constVAdd ℝ V2 (-(v : V2))
      have he0 : e v = 0 := by change -(v : V2) + v = 0; exact neg_add_cancel _
      have hei0 : e.symm 0 = (v : V2) := e.injective (by rw [e.apply_symm_apply, he0])
      let hf := G.affineOnFaces_affine e.toContinuousAffineMap
      let J := hf.embeddedImage e.injective.injOn
      have hJ := hf.embeddedImage_finite e.injective.injOn hG
      have hJs : J.space = e '' G.space := hf.embeddedImage_space e.injective.injOn
      have hJv : (0 : V2) ∈ J.vertices := by
        rw [hf.embeddedImage_vertices e.injective.injOn]
        exact ⟨v, v.property, he0⟩
      have hJl : (J.link 0).space = e '' (G.link (v : V2)).space := by
        have h := hf.embeddedImage_link_space e.injective.injOn v.property
        change (J.link (e v)).space = e '' (G.link (v : V2)).space at h
        simpa only [he0] using h
      have hcount : (J.link 0).space.ncard =
          (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard := by
        rw [hJl, ncard_image_of_injective _ e.injective, hlinkspace,
          G.ncard_edgeGraph_neighborSet]
      have hseg (a : V2) : e '' segment ℝ (v : V2) a = segment ℝ 0 (e a) := by
        have h := image_segment ℝ e.toAffineEquiv.toAffineMap (v : V2) a
        change e '' segment ℝ (v : V2) a = segment ℝ (e v) (e a) at h
        simpa only [he0] using h
      have hpre (S : Set V2) (z : V2) : e.symm z ∈ S ↔ z ∈ e '' S := by
        constructor
        · intro hz
          exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
        · rintro ⟨a, ha, rfl⟩
          simpa only [e.symm_apply_apply] using ha
      have hnearJ : ∀ᶠ z in 𝓝 (0 : V2),
          z ∈ J.space ∩ {a | (0 : V2 →ₗ[ℝ] ℝ) a = 0} ↔
            z ∈ segment ℝ 0 (e u) ∪ segment ℝ 0 (e w) := by
        have htend : Tendsto e.symm (𝓝 (0 : V2)) (𝓝 (v : V2)) := by
          simpa only [hei0] using e.symm.continuous.tendsto 0
        have h := htend.eventually hnear
        filter_upwards [h] with z hz
        simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ]
        rw [hJs, ← hseg u, ← hseg w, ← image_union, ← hpre, ← hpre]
        exact hz
      have heu : e u ≠ 0 := fun h => hu (e.injective (h.trans he0.symm))
      have hew : e w ≠ 0 := fun h => hw (e.injective (h.trans he0.symm))
      by_cases hvR : (v : V2) ∈ Rim
      · rw [if_pos hvR, ← hcount]
        have hn := J.normalize_image_link_zero_of_local_segments hJ hJv
          (0 : V2 →ₗ[ℝ] ℝ) heu hew hnearJ
        simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ, hboundary hvR,
          Set.pair_eq_singleton] at hn
        rw [← J.injOn_normalize_link.ncard_image, hn, ncard_singleton]
      · rw [if_neg hvR, ← hcount]
        have hinterJ : segment ℝ 0 (e u) ∩ segment ℝ 0 (e w) ⊆ {0} := by
          rw [← hseg u, ← hseg w, ← image_inter e.injective]
          rintro z ⟨a, ha, rfl⟩
          exact (congrArg e (hinter hvR ha)).trans he0
        simpa only [LinearMap.zero_apply, Set.ofPred_true, inter_univ] using
          J.ncard_link_zero_of_local_segments hJ hJv (0 : V2 →ₗ[ℝ] ℝ)
            heu hew hinterJ hnearJ
    have hrimvertex : G.space ∩ Rim ⊆ G.vertices := by
      intro x hx
      by_contra hxv
      obtain ⟨a, ha, hxa⟩ := G.exists_face_intrinsicInterior_of_finite hG hx.1
      have ha2 : a.card = 2 := by
        have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces ha)
        have hbound := hcard a ha
        by_contra hn
        have hone : a.card = 1 := by omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hone
        have hxq : x = q := by
          simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
            using intrinsicInterior_subset hxa
        exact hxv (hxq.symm ▸ ha)
      have hmax : ∀ b ∈ G.faces, a ⊆ b → b = a := by
        intro b hb hab
        exact (Finset.eq_of_subset_of_card_le hab (by rw [ha2]; exact hcard b hb)).symm
      obtain ⟨U, hU, hxU, hUg⟩ := G.exists_open_maximal_face_affine_germ hG ha hmax hxa
      obtain ⟨u, v, hu, _hv, hboundary, _hinter, hnear⟩ := hgerms x hx.1
      rw [← hboundary hx.2, union_self] at hnear
      obtain ⟨q, hqa⟩ := G.nonempty_of_mem_faces ha
      have hqx : q ≠ x := fun h => hxv (h ▸ G.face_subset_vertices ha hqa)
      have hxspan : x ∈ affineSpan ℝ (a : Set V2) :=
        convexHull_subset_affineSpan _ (intrinsicInterior_subset hxa)
      have hqspan : q ∈ affineSpan ℝ (a : Set V2) := subset_affineSpan ℝ _ hqa
      let A : ℝ →ᴬ[ℝ] V2 := ContinuousAffineMap.lineMap x q
      have hA0 : A 0 = x := AffineMap.lineMap_apply_zero _ _
      have hn : {r : ℝ | A r ∈ U ∧ (A r ∈ G.space ↔ A r ∈ segment ℝ x u) ∧
          A (-r) ∈ U ∧ (A (-r) ∈ G.space ↔ A (-r) ∈ segment ℝ x u)} ∈ 𝓝 0 := by
        have hnearU : ∀ᶠ z in 𝓝 x, z ∈ U ∧
            (z ∈ G.space ↔ z ∈ segment ℝ x u) := by
          filter_upwards [hU.mem_nhds hxU, hnear] with z hzU hz
          exact ⟨hzU, hz⟩
        have hp : Tendsto A (𝓝 (0 : ℝ)) (𝓝 x) := by
          simpa only [hA0] using A.continuous.tendsto 0
        have hm : Tendsto (fun r : ℝ => A (-r)) (𝓝 0) (𝓝 x) := by
          change Tendsto (A ∘ fun r : ℝ => -r) (𝓝 0) (𝓝 x)
          exact hp.comp (by simpa only [neg_zero] using
            (continuous_neg : Continuous (fun r : ℝ => -r)).tendsto 0)
        filter_upwards [hp.eventually hnearU, hm.eventually hnearU] with r hr hr'
        exact ⟨hr.1, hr.2, hr'.1, hr'.2⟩
      obtain ⟨r, hr, hn⟩ := Set.exists_pos_smul_mem_of_mem_nhds hn (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hn
      have hpseg := hn.2.1.mp ((hUg _ hn.1).mpr (AffineMap.lineMap_mem r hxspan hqspan))
      have hmseg := hn.2.2.2.mp ((hUg _ hn.2.2.1).mpr
        (AffineMap.lineMap_mem (-r) hxspan hqspan))
      obtain ⟨α, β, _hα, hβ, hab, heq⟩ := hpseg
      obtain ⟨γ, δ, _hγ, hδ, hgd, heq'⟩ := hmseg
      have hp : β • (u - x) = r • (q - x) := by
        change α • x + β • u = AffineMap.lineMap x q r at heq
        rw [AffineMap.lineMap_apply_module'] at heq
        ext i
        have hi := congrFun heq i
        have hsum := congrArg (fun t : ℝ => t * x i) hab
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
        nlinarith
      have hm : δ • (u - x) = (-r) • (q - x) := by
        change γ • x + δ • u = AffineMap.lineMap x q (-r) at heq'
        rw [AffineMap.lineMap_apply_module'] at heq'
        ext i
        have hi := congrFun heq' i
        have hsum := congrArg (fun t : ℝ => t * x i) hgd
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
        nlinarith
      have hsum : (β + δ) • (u - x) = 0 := by rw [add_smul, hp, hm]; module
      have hcoef := (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hu)
      have hβ0 : β = 0 := by linarith
      exact (smul_ne_zero hr.1.ne' (sub_ne_zero.mpr hqx))
        (by simpa only [hβ0, zero_smul] using hp.symm)
    refine ⟨G, partner, hG, hGs, hpartner, hpartnerinv, hinvolution, hnoFixed,
      hvalue, hunique, hrim, hgerms, hcard, hdegree, ?_⟩
    ext x
    constructor
    · intro hx
      let v : G.vertices := ⟨x, hrimvertex hx⟩
      refine ⟨v, ?_, rfl⟩
      change (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1
      rw [hdegree, if_pos hx.2]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨G.vertices_subset_space v.property, ?_⟩
      by_contra hn
      change (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1 at hv
      rw [hdegree, if_neg hn] at hv
      omega
  intro x hxG
  obtain ⟨hxD, y, hyD, hxy, hxyval⟩ := hGs.subset hxG
  obtain ⟨w, T, _hlabels, hxT, hTw, hTPL, hleft, hright, hregion⟩ :=
    hD2 x hxD y hyD hxy hxyval
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ new.map
  have hinside {z : V2} (hz : z ∈ D) : lower z ∈ s.projection ⁻¹' R :=
    (step.region_preimage R).subset (new.inside hz)
  have hproper {z : V2} (hz : z ∈ D) :
      lower z ∈ frontier (s.projection ⁻¹' R) ↔ z ∈ Rim := by
    have h := new.whole_boundary_iff ⟨z, hz⟩
    rw [step.frontier_preimage R] at h
    exact h
  have hinj : InjOn new.map D := by
    intro a ha b hb hab
    have h : (⟨a, ha⟩ : D) = ⟨b, hb⟩ := new.embedding.injective hab
    exact congrArg Subtype.val h
  have hcross {a b : V2} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
      (heq : lower a = lower b) (haT : lower a ∈ T.source) :
      lower a ∈ p '' (new.map '' D ∩ w.left.source) ∧
        lower a ∈ p '' (new.map '' D ∩ w.right.source) := by
    have haW := w.whole_preimage.subset (hTw haT)
    have hbW := w.whole_preimage.subset (heq ▸ hTw haT)
    rcases haW with haL | haR <;> rcases hbW with hbL | hbR
    · exact (hne (hinj ha hb (w.left.injOn haL hbL (by
        simpa only [w.left_eq, lower, p, Function.comp_apply] using heq)))).elim
    · exact ⟨⟨new.map a, ⟨mem_image_of_mem _ ha, haL⟩, rfl⟩,
        ⟨new.map b, ⟨mem_image_of_mem _ hb, hbR⟩, heq.symm⟩⟩
    · exact ⟨⟨new.map b, ⟨mem_image_of_mem _ hb, hbL⟩, heq.symm⟩,
        ⟨new.map a, ⟨mem_image_of_mem _ ha, haR⟩, rfl⟩⟩
    · exact (hne (hinj ha hb (w.right.injOn haR hbR (by
        simpa only [w.right_eq, lower, p, Function.comp_apply] using heq)))).elim
  have hfull {z : V2} (hzD : z ∈ D) (hzT : lower z ∈ T.source) :
      z ∈ G.space ↔ T (lower z) 0 = 0 ∧ T (lower z) 1 = 0 := by
    constructor
    · intro hzG
      obtain ⟨_, v, hvD, hzv, hsame⟩ := hGs.subset hzG
      have hboth := hcross hzD hvD hzv hsame hzT
      exact ⟨((hleft _ hzT).mp hboth.1).1, ((hright _ hzT).mp hboth.2).1⟩
    · rintro ⟨hz0, hz1⟩
      obtain ⟨a, ⟨⟨u, hu, rfl⟩, huL⟩, huval⟩ :=
        (hleft _ hzT).mpr ⟨hz0, hinside hzD⟩
      obtain ⟨b, ⟨⟨v, hv, rfl⟩, hvR⟩, hvval⟩ :=
        (hright _ hzT).mpr ⟨hz1, hinside hzD⟩
      by_cases hzu : z = u
      · apply hGs.symm.subset
        refine ⟨hzD, v, hv, ?_, hvval.symm⟩
        intro hzv
        exact w.disjoint.ne_of_mem huL hvR (congrArg new.map (hzu.symm.trans hzv))
      · exact hGs.symm.subset ⟨hzD, u, hu, hzu, huval.symm⟩
  have hxaxis := (hfull hxD hxT).mp hxG
  obtain ⟨B, hBx, hBp, hBt, hBaxis⟩ :
      ∃ B : OpenPartialHomeomorph t.Carrier s.Carrier,
        new.map x ∈ B.source ∧ (B : t.Carrier → s.Carrier) = p ∧ B.target = w.target ∧
        ∀ z ∈ T.source, T z 0 = 0 → T z 1 = 0 → z ∈ s.projection ⁻¹' R →
          z ∈ p '' (new.map '' D ∩ B.source) := by
    rcases w.whole_preimage.subset (hTw hxT) with hxL | hxR
    · exact ⟨w.left, hxL, w.left_eq, w.left_target,
        fun z hz h0 _ hR => (hleft z hz).mpr ⟨h0, hR⟩⟩
    · exact ⟨w.right, hxR, w.right_eq, w.right_target,
        fun z hz _ h1 hR => (hright z hz).mpr ⟨h1, hR⟩⟩
  let Q := B.trans T
  have hQval (z : t.Carrier) : Q z = T (p z) := congrArg T (congrFun hBp z)
  have hQsource (z : t.Carrier) :
      z ∈ Q.source ↔ z ∈ B.source ∧ p z ∈ T.source := by
    change (z ∈ B.source ∧ B z ∈ T.source) ↔ _
    rw [congrFun hBp z]
  have hxQ : new.map x ∈ Q.source := (hQsource _).mpr ⟨hBx, hxT⟩
  have hQt : Q.target = T.target := by
    apply subset_antisymm inter_subset_left
    intro z hz
    exact ⟨hz, hBt.symm.subset (hTw (T.map_target hz))⟩
  have hQPL (k : t.Index) : (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3 := by
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    intro z hz
    obtain ⟨l, hl⟩ := s.cover (B ((t.charts k).symm z))
    let F := (t.charts k).symm.trans (B.trans (s.charts l))
    let H := (s.charts l).symm.trans T
    have hF : F ∈ piecewiseAffineGroupoid V3 := step.branch_chart_PL B
      (fun a _ => congrFun hBp a) k l
    have hzF : z ∈ F.source := ⟨hz.1, hz.2.1, hl⟩
    have hzH : F z ∈ H.source := by
      refine ⟨(s.charts l).map_source hl, ?_⟩
      change (s.charts l).symm ((s.charts l) (B ((t.charts k).symm z))) ∈ T.source
      rw [(s.charts l).left_inv hl]
      exact hz.2.2
    obtain ⟨U, hU, hzU, hUF, hUH⟩ := (hTPL l).1.comp hF.1 z ⟨hzF, hzH⟩
    refine ⟨U, hU, hzU, ?_, ?_⟩
    · intro a ha
      have hf := (hUF ha).1
      exact ⟨hf.1, hf.2.1,
        (congrArg (fun b => b ∈ T.source) ((s.charts l).left_inv hf.2.2)).mp (hUF ha).2.2⟩
    · apply hUH.congr
      intro a ha
      exact congrArg T ((s.charts l).left_inv (hUF ha).1.2.2)
  obtain ⟨K, hK, hKs⟩ := SimplicialComplex.exists_finite_coordinate_closedBall
    (0 : V2) (r := 1) zero_le_one
  obtain ⟨r₀, J, hr₀, hJ, hJs, hJQ, _hsmall, _hmargin⟩ :=
    SimplicialComplex.exists_nested_finite_coordinate_cubes Q.open_target (Q.map_source hxQ)
  have hxJ : Q (new.map x) ∈ interior J.space := by
    rw [hJs]
    exact ball_subset_interior_closedBall (mem_ball_self (by positivity))
  have hj : PolyhedralPLInCharts t.charts new.map K.space := by
    simpa only [hKs] using new.piecewiseAffine
  obtain ⟨N, q, _hN, hNs, hq, hqD, hqright, hqleft⟩ :=
    hj.exists_finite_clipped_chart_inverse K hK (by simpa only [hKs] using hinj)
      Q hQPL J hJ hJQ
  let axis : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun i : Fin 3 =>
    if i = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  have haxis (u : ℝ) (i : Fin 3) : axis u i = if i = 2 then u else 0 := by
    by_cases hi : i = 2 <;> simp [axis, hi]
  have haxisback {z : V3} (hz0 : z 0 = 0) (hz1 : z 1 = 0) : axis (z 2) = z := by
    ext i
    fin_cases i <;> simp [haxis, hz0, hz1]
  let t₀ := T (lower x) 2
  have hat : axis t₀ = Q (new.map x) := by rw [hQval]; exact haxisback hxaxis.1 hxaxis.2
  have hxinterior : x ∉ Rim → lower x ∈ interior (s.projection ⁻¹' R) := by
    intro hxrim
    by_contra hout
    exact hxrim ((hproper hxD).mp ⟨subset_closure (hinside hxD), hout⟩)
  have hboundary : x ∈ Rim → t₀ = 0 ∧
      ∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2 := by
    intro hxrim
    rcases hregion with hI | ⟨hR, hF⟩
    · exact False.elim (((hproper hxD).mpr hxrim).2 (hI hxT))
    · exact ⟨(hF _ hxT).mp ((hproper hxD).mpr hxrim), hR⟩
  let O : Set V3 := interior J.space ∩
    (if x ∈ Rim then univ else T.target ∩ T.symm ⁻¹' interior (s.projection ⁻¹' R))
  have hO : IsOpen O := isOpen_interior.inter (by
    split_ifs
    · exact isOpen_univ
    · exact T.isOpen_inter_preimage_symm isOpen_interior)
  have hatO : axis t₀ ∈ O := by
    refine ⟨hat.symm ▸ hxJ, ?_⟩
    by_cases hxrim : x ∈ Rim
    · simp only [hxrim, if_pos, mem_univ]
    · simp only [if_neg hxrim]
      rw [hat, hQval]
      refine ⟨T.map_source hxT, ?_⟩
      change T.symm (T (lower x)) ∈ interior (s.projection ⁻¹' R)
      have hinv : T.symm (T (lower x)) = lower x :=
        T.left_inv (show lower x ∈ T.source from hxT)
      rw [hinv]
      exact hxinterior hxrim
  obtain ⟨ε₀, hε₀, hεO⟩ := Metric.isOpen_iff.mp (hO.preimage axis.continuous) t₀ hatO
  let ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  let dir : Bool → ℝ := fun b => if b = true ∧ x ∉ Rim then -1 else 1
  have hdir (b : Bool) : |dir b| = 1 := by
    dsimp only [dir]
    split_ifs <;> norm_num
  have hdir0 : dir false = 1 := by
    simp only [dir, Bool.false_eq_true, false_and, if_false]
  let a : Bool → ℝ →ᴬ[ℝ] V3 := fun b => axis.comp
    (ContinuousAffineMap.const ℝ ℝ t₀ + (dir b * ε) • ContinuousAffineMap.id ℝ ℝ)
  have ha (b : Bool) (u : ℝ) : a b u = axis (t₀ + dir b * ε * u) := rfl
  have ha0 (b : Bool) : a b 0 = Q (new.map x) := by rw [ha]; simpa using hat
  have haO (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a b u ∈ O := by
    apply hεO
    change dist (t₀ + dir b * ε * u) t₀ < ε₀
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul, hdir,
      abs_of_pos hε, abs_of_nonneg hu.1, one_mul]
    have : ε * u ≤ ε := by nlinarith [hu.2]
    exact this.trans_lt (by dsimp only [ε]; linarith)
  have haN (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a b u ∈ N.space := by
    have hJmem := interior_subset (haO b hu).1
    have ht : a b u ∈ T.target := hQt.subset (hJQ hJmem)
    have hsource := T.map_target ht
    have hR : T.symm (a b u) ∈ s.projection ⁻¹' R := by
      by_cases hxrim : x ∈ Rim
      · apply ((hboundary hxrim).2 _ hsource).mpr
        rw [T.right_inv ht, ha, haxis]
        simp only [ite_true, dir, hxrim, not_true_eq_false, and_false, if_false,
          (hboundary hxrim).1, zero_add, one_mul]
        exact mul_nonneg hε.le hu.1
      · have hz := (haO b hu).2
        simp only [if_neg hxrim] at hz
        exact interior_subset hz.2
    have hz0 : T (T.symm (a b u)) 0 = 0 := by
      rw [T.right_inv ht, ha, haxis, if_neg (by decide : (0 : Fin 3) ≠ 2)]
    have hz1 : T (T.symm (a b u)) 1 = 0 := by
      rw [T.right_inv ht, ha, haxis, if_neg (by decide : (1 : Fin 3) ≠ 2)]
    obtain ⟨v, ⟨⟨z, hzD, rfl⟩, hzB⟩, hval⟩ := hBaxis _ hsource hz0 hz1 hR
    have hzQ : new.map z ∈ Q.source := (hQsource _).mpr
      ⟨hzB, (congrArg (fun v => v ∈ T.source) hval).mpr hsource⟩
    rw [hNs]
    refine ⟨⟨new.map z, ⟨mem_image_of_mem _ (hKs.symm.subset hzD), hzQ⟩, ?_⟩, hJmem⟩
    rw [hQval, hval, T.right_inv ht]
  have hqcoord (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      Q (new.map (q (a b u))) = a b u := (hqright _ (haN b hu)).2
  have hqG (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : q (a b u) ∈ G.space := by
    have hzQ := (hqright _ (haN b hu)).1
    apply (hfull (hKs.subset (hqD (haN b hu))) ?_).mpr
    · change T (p (new.map (q (a b u)))) 0 = 0 ∧
        T (p (new.map (q (a b u)))) 1 = 0
      rw [← hQval, hqcoord b hu, ha]
      constructor
      · rw [haxis, if_neg (by decide : (0 : Fin 3) ≠ 2)]
      · rw [haxis, if_neg (by decide : (1 : Fin 3) ≠ 2)]
    · exact ((hQsource _).mp hzQ).2
  have hq0 (b : Bool) : q (a b 0) = x := by
    rw [ha0]
    exact hqleft x (hKs.symm.subset hxD) hxQ (interior_subset hxJ)
  choose ρ hρ A hA₀ using fun b : Bool =>
    hq.exists_initial_affine_segment (a b) (fun _ hu => haN b hu)
  let δ : Bool → ℝ := fun _ => min (ρ false) (ρ true)
  have hδρ (b : Bool) : δ b ≤ ρ b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hδ (b : Bool) : δ b ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (hρ false).1 (hρ true).1, (hδρ b).trans (hρ b).2⟩
  have hA (b : Bool) : EqOn (q ∘ a b) (A b) (Icc 0 (δ b)) := by
    intro u hu
    exact hA₀ b (show u ∈ Icc 0 (ρ b) from ⟨hu.1, hu.2.trans (hδρ b)⟩)
  let endpoint (b : Bool) := q (a b (δ b))
  have hseg (b : Bool) : (q ∘ a b) '' Icc 0 (δ b) = segment ℝ x (endpoint b) := by
    calc
      (q ∘ a b) '' Icc 0 (δ b) = A b '' Icc 0 (δ b) := image_congr (hA b)
      _ = segment ℝ (A b 0) (A b (δ b)) := by
        rw [← segment_eq_Icc (hδ b).1.le]
        exact image_segment ℝ (A b).toAffineMap 0 (δ b)
      _ = segment ℝ x (endpoint b) := by
        rw [← hA b ⟨le_rfl, (hδ b).1.le⟩, ← hA b ⟨(hδ b).1.le, le_rfl⟩]
        change segment ℝ (q (a b 0)) (endpoint b) = segment ℝ x (endpoint b)
        rw [hq0]
  have hnonzero (b : Bool) : endpoint b ≠ x := by
    intro heq
    have hcoord := hqcoord b ⟨(hδ b).1.le, (hδ b).2⟩
    change Q (new.map (endpoint b)) = a b (δ b) at hcoord
    rw [heq, ← ha0 b] at hcoord
    have hscalar := congrArg (fun z : V3 => z 2) hcoord
    simp only [ha, haxis, ite_true, mul_zero, add_zero] at hscalar
    have hd : dir b ≠ 0 := by
      intro hd
      have hzeroone : (0 : ℝ) = 1 := by simpa only [hd, abs_zero] using hdir b
      exact zero_ne_one hzeroone
    exact (mul_ne_zero (mul_ne_zero hd hε.ne') (hδ b).1.ne') (by linarith)
  have hsegments (b : Bool) : segment ℝ x (endpoint b) ⊆ G.space := by
    rw [← hseg]
    rintro z ⟨u, hu, rfl⟩
    exact hqG b ⟨hu.1, hu.2.trans (hδ b).2⟩
  refine ⟨endpoint false, endpoint true, hnonzero false, hnonzero true, ?_, ?_, ?_⟩
  · intro hxrim
    have haeq : a true = a false := by
      ext u i
      simp only [ha, dir, hxrim, not_true_eq_false, and_false, if_false]
    change q (a false (δ false)) = q (a true (δ true))
    rw [haeq]
  · intro hxrim z hz
    obtain ⟨u, hu, hzu⟩ := (hseg false).symm.subset hz.1
    obtain ⟨v, hv, hzv⟩ := (hseg true).symm.subset hz.2
    dsimp only [Function.comp_apply] at hzu hzv
    have hcoords := congrArg (fun z => Q (new.map z)) (hzu.trans hzv.symm)
    rw [hqcoord false ⟨hu.1, hu.2.trans (hδ false).2⟩,
      hqcoord true ⟨hv.1, hv.2.trans (hδ true).2⟩] at hcoords
    have hscalar := congrArg (fun z : V3 => z 2) hcoords
    have hdir1 : dir true = -1 := if_pos ⟨rfl, hxrim⟩
    simp only [ha, haxis, ite_true, hdir0, hdir1, one_mul, neg_one_mul] at hscalar
    have hu0 : u = 0 := by nlinarith [hε, hu.1, hv.1]
    exact (hzu.symm.trans (hu0 ▸ hq0 false) : z = x)
  · let η := ε * min (δ false) (δ true)
    have hη : 0 < η := mul_pos hε (lt_min (hδ false).1 (hδ true).1)
    let V := Q.source ∩ Q ⁻¹' (interior J.space ∩
      {z : V3 | |z 2 - t₀| < η})
    have hV : IsOpen V := Q.isOpen_inter_preimage (isOpen_interior.inter
      (isOpen_lt (by fun_prop) continuous_const))
    have hxV : new.map x ∈ V := by
      refine ⟨hxQ, hxJ, ?_⟩
      change |Q (new.map x) 2 - t₀| < η
      rw [hQval]
      change |t₀ - t₀| < η
      simpa only [sub_self, abs_zero] using hη
    have hDV : IsOpen ((fun z : D => new.map z) ⁻¹' V) := hV.preimage new.embedding.continuous
    obtain ⟨U, hU, hUD⟩ := isOpen_induced_iff.mp hDV
    have hxU : x ∈ U := by
      have : (⟨x, hxD⟩ : D) ∈ (Subtype.val : D → V2) ⁻¹' U := hUD.symm.subset hxV
      exact this
    filter_upwards [hU.mem_nhds hxU] with z hzU
    constructor
    · intro hzG
      have hzD := (hGs.subset hzG).1
      have hzV : new.map z ∈ V := hUD.subset (show (⟨z, hzD⟩ : D) ∈
        (Subtype.val : D → V2) ⁻¹' U from hzU)
      have hzT : lower z ∈ T.source := ((hQsource _).mp hzV.1).2
      have hzaxis := (hfull hzD hzT).mp hzG
      let u := (Q (new.map z) 2 - t₀) / ε
      have habs : |Q (new.map z) 2 - t₀| < ε * min (δ false) (δ true) := hzV.2.2
      have hinverse : q (Q (new.map z)) = z :=
        hqleft z (hKs.symm.subset hzD) hzV.1 (interior_subset hzV.2.1)
      have haxisz : axis (Q (new.map z) 2) = Q (new.map z) := by
        rw [hQval]
        exact haxisback hzaxis.1 hzaxis.2
      by_cases hu : 0 ≤ u
      · apply Or.inl
        rw [← hseg false]
        have huδ : u ≤ δ false := by
          dsimp only [u]
          apply (div_le_iff₀ hε).mpr
          have := (le_abs_self (Q (new.map z) 2 - t₀)).trans habs.le
          nlinarith [min_le_left (δ false) (δ true)]
        refine ⟨u, ⟨hu, huδ⟩, ?_⟩
        change q (a false u) = z
        rw [ha]
        have heq : t₀ + dir false * ε * u = Q (new.map z) 2 := by
          rw [hdir0, one_mul]
          dsimp only [u]
          field_simp [hε.ne']
          ring
        rw [heq, haxisz, hinverse]
      · have hxrim : x ∉ Rim := by
          intro hxrim
          have hn := ((hboundary hxrim).2 _ hzT).mp (hinside hzD)
          apply hu
          dsimp only [u]
          rw [hQval, (hboundary hxrim).1, sub_zero]
          exact div_nonneg hn hε.le
        apply Or.inr
        rw [← hseg true]
        have huδ : -u ≤ δ true := by
          dsimp only [u]
          rw [← neg_div]
          apply (div_le_iff₀ hε).mpr
          have := (neg_le_abs (Q (new.map z) 2 - t₀)).trans habs.le
          nlinarith [min_le_right (δ false) (δ true)]
        refine ⟨-u, ⟨neg_nonneg.mpr (le_of_not_ge hu), huδ⟩, ?_⟩
        change q (a true (-u)) = z
        rw [ha]
        have heq : t₀ + dir true * ε * (-u) = Q (new.map z) 2 := by
          rw [show dir true = -1 from if_pos ⟨rfl, hxrim⟩]
          dsimp only [u]
          field_simp [hε.ne']
          ring
        rw [heq, haxisz, hinverse]
    · intro hz
      exact hz.elim (fun h => hsegments false h) (fun h => hsegments true h)

end Geometry.OriginalPLTower
end
