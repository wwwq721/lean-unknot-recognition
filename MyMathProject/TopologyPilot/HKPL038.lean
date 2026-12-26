-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL033
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL037

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalFaceDiskState
section
set_option maxHeartbeats 1200000
/-!
# The actual proper disk retained at every finite face stage

The state records only the current original-atlas disk and its full
embedding, region, rim, mark and retained-neighborhood properties.
Applying an actually constructed face motion proves each property
for its literal endpoint composite. See Dehn032 finite-assembly
supplement, section4.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- An actual current disk on the fixed full source complex.
Initial data construct the first state; the actual face motion below
constructs every successor. No position assertion is a state field.
See Dehn032 finite-assembly supplement, section4. -/
abbrev FaceDiskState (t : Stage e S f r C) (K : SimplicialComplex ℝ V2)
    (U : K.faces → Set t.Carrier) (R Fmark : Set M) :=
  MarkedSurfaceState t K U R Fmark (Metric.sphere (0 : V2) 1)

/-- The next state is the literal composite with the actual ambient
endpoint. Each whole-source and whole-rim property follows from that
same motion, including original PL regularity and every retained
neighborhood. See Dehn032 finite-assembly supplement, section4. -/
noncomputable def FaceDiskState.move {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    {U : K.faces → Set t.Carrier} {R Fmark : Set M}
    (state : FaceDiskState t K U R Fmark)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ state.map Q B J U R Fmark boundary) :
    FaceDiskState t K U R Fmark :=
  MarkedSurfaceState.move hK state motion

/-- The complete source map, including values outside the source
carrier, is the actual endpoint composite. See Dehn032 finite-assembly
supplement, section4. -/
theorem FaceDiskState.move_map {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    {U : K.faces → Set t.Carrier} {R Fmark : Set M}
    (state : FaceDiskState t K U R Fmark)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ state.map Q B J U R Fmark boundary) :
    (state.move hK motion).map = motion.ambient 1 ∘ state.map := rfl

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FaceOrderIntersections
section
set_option maxHeartbeats 1200000
/-!
# Original ordered faces at a double pair

The literal proper-face-first order puts each active intrinsic interior
outside the entire old prefix. An actual double pair for a map injective
on every original closed face therefore selects two different original
faces, with the later one active. No new triangulation is chosen.
See Hudson1969, Lemma4.6, and Dehn032, sections4--7.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic interior of an original active face misses its whole
literal earlier prefix. This uses the actual proper-face-first order,
including all lower-dimensional faces. See Dehn032, sections4--6. -/
theorem disjoint_intrinsicInterior_face_prefix
    {K : SimplicialComplex ℝ E} {n : ℕ} (order : Fin n → K.faces)
    (hinj : Function.Injective order)
    (hbefore : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ E)
    (hP : ∀ k, (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (i : Fin n) :
    Disjoint (P i.val).space
      (intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set E))) := by
  classical
  apply disjoint_left.mpr
  intro x hx hxint
  obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
  obtain ⟨k, hk, hka⟩ := (hP i.val).subset ha
  have hxk : x ∈ convexHull ℝ ((order k).val : Set E) := by
    rw [hka]
    exact hxa
  have hsub := K.subset_of_mem_intrinsicInterior_face
    (order i).property (order k).property hxint hxk
  have hne : (order i).val ≠ (order k).val := by
    intro heq
    have hik : i = k := hinj (Subtype.ext heq)
    exact (Nat.lt_irrefl i.val) (hik.symm ▸ hk)
  have hik := hbefore k i (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact (not_lt_of_ge hik.le) hk

/-- Orient an actual double pair by its two original minimal faces.
The later point is outside the entire old prefix, while the earlier
face belongs to that prefix. Facewise injectivity proves that the
two selected indices differ. See Dehn032, sections6--7. -/
theorem exists_ordered_faces_of_double_pair
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (hbefore : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ E)
    (hP : ∀ k, (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    {Y : Type*} {p : E → Y}
    (hcell : ∀ a : K.faces, InjOn p (convexHull ℝ (a.val : Set E)))
    {x y : E} (hx : x ∈ K.space) (hy : y ∈ K.space)
    (hne : x ≠ y) (hxy : p x = p y) :
    ∃ (i k : Fin n) (x' y' : E), k < i ∧
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set E)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set E)) ∧
      x' ∉ (P i.val).space ∧ (order k).val ∈ (P i.val).faces ∧ p x' = p y' := by
  obtain ⟨a, ha, hxa⟩ := K.exists_face_intrinsicInterior_of_finite hK hx
  obtain ⟨b, hb, hyb⟩ := K.exists_face_intrinsicInterior_of_finite hK hy
  obtain ⟨i, hi⟩ := horder.surjective ⟨a, ha⟩
  obtain ⟨k, hk⟩ := horder.surjective ⟨b, hb⟩
  have hxi : x ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set E)) := by
    simpa only [hi] using hxa
  have hyk : y ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set E)) := by
    simpa only [hk] using hyb
  have hik : i ≠ k := by
    intro heq
    have hyi : y ∈ convexHull ℝ ((order i).val : Set E) := by
      rw [heq]
      exact intrinsicInterior_subset hyk
    exact hne (hcell (order i) (intrinsicInterior_subset hxi) hyi hxy)
  have hfree (q : Fin n) {z : E}
      (hz : z ∈ intrinsicInterior ℝ (convexHull ℝ ((order q).val : Set E))) :
      z ∉ (P q.val).space := fun hzP =>
    disjoint_left.mp
      (disjoint_intrinsicInterior_face_prefix order horder.injective hbefore P hP q) hzP hz
  rcases lt_or_gt_of_ne hik with hik | hki
  · exact ⟨k, i, y, x, hik, Or.inr ⟨rfl, rfl⟩, hyk, hxi, hfree k hyk,
      (hP k.val).symm.subset ⟨i, hik, rfl⟩, hxy.symm⟩
  · exact ⟨i, k, x, y, hki, Or.inl ⟨rfl, rfl⟩, hxi, hyk, hfree i hxi,
      (hP i.val).symm.subset ⟨k, hki, rfl⟩, hxy⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalHistoryIntersections
section
set_option maxHeartbeats 1200000
/-!
# Actual final double pairs use the constructed face history

Choose the later of the two original minimal source faces. Its actual
recorded motion supplies the endpoint image and comparison complex.
The motion family is chosen once over the original finite order.
Whole-prefix stabilization gives both required map identities, while
retained source charts and the produced support field give all domains.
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

/-- Every actual final double pair in the constructed history selects
one of its fixed finite motion family and two unchanged comparison faces. Their
intrinsic interiors contain the literal projected point; their ranks
and cardinality bounds refer to the original two source faces. All
support, chart and prefix obligations follow from the retained history.
See Dehn032, sections4--7 and finite-assembly supplement, section5. -/
theorem Step.exists_history_intersection_faces
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (hbefore : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
    (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R Fmark : Set M} (states : ℕ → FaceDiskState t K U R Fmark)
    (motions : ∀ i : Fin n,
      FaceMotionData step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R Fmark (boundary i))
    (htransitions : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (hstable : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2)))
    {x y : V2} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((states n).map x)) =
      step.projection (step.inclusion ((states n).map y))) :
    ∃ (i k : Fin n) (x' y' : V2) (old : (P i.val).faces) (a b : Finset V3),
      k < i ∧ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V2)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set V2)) ∧
      old.val = (order k).val ∧
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map ∧
      a ∈ (motions i).freeComplex.faces ∧ a ∉ (motions i).fixedComplex.faces ∧
      b ∈ ((motions i).targets old).faces ∧
      Q i ((states n).map x') ∈ intrinsicInterior ℝ
        (convexHull ℝ ((motions i).coordinates.map 1 '' (a : Set V3))) ∧
      B i (step.projection (step.inclusion ((states n).map y'))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      a.card ≤ (order i).val.card ∧ b.card ≤ (order k).val.card ∧
      affineSpan ℝ ((motions i).coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) =
        (motions i).plane ∧
      Module.finrank ℝ ((affineSpan ℝ ((motions i).coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ (motions i).plane.direction =
        (a.card - 1) + (b.card - 1) := by
  obtain ⟨i, k, x', y', hki, hswap, hxface, hyface, hxold, hkold, hpair⟩ :=
    SimplicialComplex.exists_ordered_faces_of_double_pair hK order horder hbefore P
      (fun k => (hP k).2) hcell hx hy hne hxy
  let motion := motions i
  have htransition := htransitions i
  let old : (P i.val).faces := ⟨(order k).val, hkold⟩
  have hinj : InjOn (states i.val).map K.space := by
    intro z hz w hw hzw
    have heq : (⟨z, hz⟩ : K.space) = ⟨w, hw⟩ :=
      (states i.val).embedding.injective hzw
    exact congrArg Subtype.val heq
  have hold := hstable i.val n i.isLt.le le_rfl
  have hnext : EqOn (states n).map (motion.ambient 1 ∘ (states i.val).map)
      (P (i.val + 1)).space := by
    intro z hz
    exact (hstable (i.val + 1) n (by omega) le_rfl hz).trans (congrFun htransition z)
  have hxQ : (states i.val).map x' ∈ (Q i).source :=
    hUQ i ((states i.val).retained (order i) (intrinsicInterior_subset hxface))
  obtain ⟨a, b, ha, ha0, hb, hxa, hyb, hacard, hbcard, hspan, hrank⟩ :=
    motion.exists_final_intersection_faces hK (hP i.val).1 (order i).property (hsucc i)
      (states i.val).original_PL hinj (hQ i) (hval i) (hmaps i) hold hnext
      (intrinsicInterior_subset hxface) hxold hxQ old (intrinsicInterior_subset hyface) hpair
  exact ⟨i, k, x', y', old, a, b, hki, hswap, hxface, hyface, rfl,
    htransition, ha, ha0, hb, hxa, hyb, hacard, hbcard, hspan, hrank⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.OriginalSourcePairCoordinates
section
set_option maxHeartbeats 1200000
/-!
# The common coordinate of an actual ordered source pair

Use the whole successor and prefix agreements of the retained
motion. Its proved active support and actual coordinate inverse
put both final points in the original paired chart domains and
their common value in the full free comparison intersection.
See Dehn032, sections6--8, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Every actual ordered source pair has one common coordinate
inside the actual support, both original chart domains and the
entire free comparison intersection. All support and domain facts
are derived from the same produced motion. See Dehn032, section7. -/
theorem FaceMotionData.original_pair_chart_coordinates
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK₀ : K₀ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j jfinal : V2 → t.Carrier} (hji : InjOn j K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : OpenPartialHomeomorph s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (hold : EqOn jfinal j K₀.space)
    (hnext : EqOn jfinal (motion.ambient 1 ∘ j) K₁.space)
    (old : K₀.faces) {x y : V2}
    (hx : x ∈ convexHull ℝ (face : Set V2)) (hxold : x ∉ K₀.space)
    (hy : y ∈ convexHull ℝ (old.val : Set V2))
    (hpair : step.projection (step.inclusion (jfinal x)) =
      step.projection (step.inclusion (jfinal y))) :
    jfinal x ∈ Q.source ∧ step.projection (step.inclusion (jfinal y)) ∈ B.source ∧
      Q (jfinal x) = B (step.projection (step.inclusion (jfinal y))) ∧
      Q (jfinal x) ∈ motion.support.space ∧
      Q (jfinal x) ∈ motion.coordinates.map 1 '' motion.source.space ∧
      Q (jfinal x) ∉ motion.fixedSource.space ∧
      Q (jfinal x) ∈ (motion.targets old).space := by
  have hxnext : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxQ := hjQ hx
  have hxC : Q (j x) ∈ motion.support.space :=
    interior_subset (motion.active_supported x hxnext hxold)
  have hvalue : Q (jfinal x) = motion.coordinates.map 1 (Q (j x)) :=
    motion.coordinate_of_successor_agreement hnext hxnext hxQ hxC
  have hwC : Q (jfinal x) ∈ motion.support.space := by
    rw [hvalue]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have hfinalpoint : jfinal x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext hxnext).trans (motion.chart_formula 1 hxQ)
  have hfinalQ : jfinal x ∈ Q.source := by
    rw [hfinalpoint]
    apply Q.map_target
    apply motion.support_upper
    rwa [← hvalue]
  have hyB : step.projection (step.inclusion (jfinal y)) ∈ B.source := by
    rw [← hpair]
    exact hmaps hfinalQ
  have hcommon : Q (jfinal x) = B (step.projection (step.inclusion (jfinal y))) := by
    rw [hval, hpair]
  refine ⟨hfinalQ, hyB, hcommon, hwC, ?_, ?_, ?_⟩
  · refine ⟨Q (j x), ?_, hvalue.symm⟩
    rw [motion.source_space]
    exact ⟨⟨j x, ⟨mem_image_of_mem j hxnext, hxQ⟩, rfl⟩, hxC⟩
  · intro hwfixed
    have hfix : motion.coordinates.map 1 (Q (jfinal x)) = Q (jfinal x) :=
      motion.coordinates.fixed_protected 1 (Q (jfinal x)) hwfixed
    have hsame : Q (j x) = Q (jfinal x) := (motion.coordinates.map 1).injective
      (hvalue.symm.trans hfix.symm)
    rw [motion.protected_space] at hwfixed
    obtain ⟨⟨v, ⟨⟨xold, hxold', rfl⟩, hjoldQ⟩, hcoord⟩, _⟩ := hwfixed
    have hjx : j x = j xold := Q.injOn hxQ hjoldQ (hsame.trans hcoord.symm)
    have hxx : x = xold := hji (K.convexHull_subset_space hface hx)
      (SimplicialComplex.space_subset_of_le hK₀ hxold') hjx
    exact hxold (hxx.symm ▸ hxold')
  · rw [motion.targets_space_of_prefix_agreement hold old]
    exact ⟨⟨step.projection (step.inclusion (jfinal y)),
      ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ jfinal) hy, hyB⟩,
      hcommon.symm⟩, hwC⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryAssembly
section
set_option maxHeartbeats 1200000
/-!
# Incidence retained inside the original surgery assembly

An affine parameter is chosen on one marked refinement. Two refined
cofaces cannot lie in one original triangle: their common planar image
would put a boundary point in that triangle's interior. This is the
original-edge incidence construction in Dehn039 sections1--4. The
whole selected-arc surgery is not asserted by these internal steps.
-/

set_option autoImplicit false

open Set Geometry Filter
open scoped Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

private theorem triangle_plane_projection
    (K : SimplicialComplex ℝ V3) {t : Finset V3}
    (ht : t ∈ K.faces) (ht3 : t.card = 3) :
    ∃ f : V3 →ᴬ[ℝ] V2, InjOn f (affineSpan ℝ (t : Set V3)) := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have hcoord : ∃ i : Fin 3, u i ≠ v i := by
    by_contra h
    apply huv
    funext i
    exact not_not.mp (fun hi => h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hcoord
  let A : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj i).toContinuousAffineMap
  have hA : ∃ x ∈ affineSpan ℝ (t : Set V3),
      ∃ y ∈ affineSpan ℝ (t : Set V3), A x ≠ A y :=
    ⟨u, subset_affineSpan ℝ _ hu, v, subset_affineSpan ℝ _ hv, hi⟩
  obtain ⟨F, _, _, hplane⟩ :=
    (affineSpan ℝ (t : Set V3)).exists_centered_height_plane_coordinates (by simp)
      (K.finrank_faceDirection_of_card ht ht3) A.toAffineMap hA
      (subset_affineSpan ℝ _ hu)
  let f : V3 →ᴬ[ℝ] V2 :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.comp F.symm.toContinuousAffineMap
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  apply F.symm.injective
  apply Prod.ext
  · exact hxy
  · have hx0 : (F.symm x).2 = 0 := (hplane _).mp (by simpa using hx)
    have hy0 : (F.symm y).2 = 0 := (hplane _).mp (by simpa using hy)
    exact hx0.trans hy0.symm

private theorem affine_image_intrinsic_interior
    (f : V3 →ᴬ[ℝ] V2) {S : Set V3}
    (hf : InjOn f (affineSpan ℝ S)) {x : V3}
    (hx : x ∈ intrinsicInterior ℝ S) :
    f x ∈ intrinsicInterior ℝ (f '' S) := by
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  refine ⟨subset_intrinsicClosure (mem_image_of_mem f (intrinsicInterior_subset hx)), ?_⟩
  intro hfront
  have himage : intrinsicFrontier ℝ (f '' S) = f '' intrinsicFrontier ℝ S :=
    f.toAffineMap.intrinsicFrontier_image_of_injOn S hf
  obtain ⟨y, hy, he⟩ := himage.subset hfront
  have hyS : y ∈ affineSpan ℝ S := intrinsicClosure_subset_affineSpan
    (by rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy; exact hy.1)
  have hyx : y = x := hf hyS
    (subset_affineSpan ℝ _ (intrinsicInterior_subset hx)) he
  rw [hyx, ← intrinsicClosure_sdiff_intrinsicInterior] at hy
  exact hy.2 hx

private theorem fine_pair_not_in_one_triangle
    (K L : SimplicialComplex ℝ V3)
    {s a b r t : Finset V3} (hs : s ∈ L.faces)
    (ha : a ∈ L.faces) (hb : b ∈ L.faces)
    (hs2 : s.card = 2) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hsa : s ⊆ a) (hsb : s ⊆ b) (hab : a ≠ b)
    (ht : t ∈ K.faces) (ht3 : t.card = 3) (hrt : r ⊂ t)
    (hat : convexHull ℝ (a : Set V3) ⊆ convexHull ℝ (t : Set V3))
    (hbt : convexHull ℝ (b : Set V3) ⊆ convexHull ℝ (t : Set V3))
    {x : V3} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hxr : x ∈ convexHull ℝ (r : Set V3)) : False := by
  classical
  obtain ⟨f, hfi⟩ := triangle_plane_projection K ht ht3
  let N : SimplicialComplex ℝ V3 :=
    { faces := {u | u ∈ L.faces ∧
        convexHull ℝ (u : Set V3) ⊆ convexHull ℝ (t : Set V3)}
      indep := fun hu => L.indep hu.1
      isRelLowerSet_faces := by
        intro u hu
        exact ⟨L.nonempty_of_mem_faces hu.1, fun v hv hne =>
          ⟨L.down_closed hu.1 hv hne, (convexHull_mono hv).trans hu.2⟩⟩
      inter_subset_convexHull := fun hu hv => L.inter_subset_convexHull hu.1 hv.1 }
  have hNs : N.space ⊆ convexHull ℝ (t : Set V3) := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := SimplicialComplex.mem_space_iff.mp hy
    exact hu.2 hyu
  have hNa : a ∈ N.faces := ⟨ha, hat⟩
  have hNb : b ∈ N.faces := ⟨hb, hbt⟩
  have hNsface : s ∈ N.faces := ⟨hs, (convexHull_mono hsa).trans hat⟩
  have hNplane : N.space ⊆ affineSpan ℝ (t : Set V3) :=
    hNs.trans (convexHull_subset_affineSpan (s := (t : Set V3)))
  have hNi : InjOn f N.space := hfi.mono hNplane
  have hfN : N.AffineOnFaces f := N.affineOnFaces_affine f
  let M := hfN.embeddedImage hNi
  have hmem (u : Finset V3) (hu : u ∈ N.faces) : u.image f ∈ M.faces :=
    (hfN.image_mem_embeddedImage_iff hNi (N.subset_space hu)).mpr hu
  have hcard (u : Finset V3) (hu : u ∈ N.faces) : (u.image f).card = u.card :=
    Finset.card_image_iff.mpr (hNi.mono (N.subset_space hu))
  have habf : a.image f ≠ b.image f := by
    intro he
    apply hab
    apply Finset.coe_injective
    apply (hNi.image_eq_image_iff (N.subset_space hNa) (N.subset_space hNb)).mp
    exact (Finset.coe_image.symm.trans (congrArg (fun z : Finset V2 => (z : Set V2)) he)).trans
      Finset.coe_image
  have hfs : InjOn f (affineSpan ℝ (convexHull ℝ (s : Set V3))) := by
    rw [affineSpan_convexHull]
    exact hfi.mono (affineSpan_le.mpr
      ((subset_convexHull ℝ (s : Set V3)).trans
        (((convexHull_mono hsa).trans hat).trans
          (convexHull_subset_affineSpan (s := (t : Set V3))))))
  have hximage : f x ∈ intrinsicInterior ℝ (convexHull ℝ (s.image f : Set V2)) := by
    rw [Finset.coe_image, ← hfN.image_convexHull hNsface]
    exact affine_image_intrinsic_interior f hfs hxs
  have hxint := M.mem_interior_union_of_paired_facet
    (by rw [hcard s hNsface, hs2]; simp [Module.finrank_prod])
    (hmem a hNa) (hmem b hNb)
    (by rw [hcard a hNa, ha3]; simp [Module.finrank_prod])
    (by rw [hcard b hNb, hb3]; simp [Module.finrank_prod])
    (Finset.image_subset_image hsa) (Finset.image_subset_image hsb) habf hximage
  have himages (u : Finset V3) (hu : u ∈ N.faces)
      (hut : convexHull ℝ (u : Set V3) ⊆ convexHull ℝ (t : Set V3)) :
      convexHull ℝ (u.image f : Set V2) ⊆ f '' convexHull ℝ (t : Set V3) := by
    rw [Finset.coe_image, ← hfN.image_convexHull hu]
    exact image_mono hut
  have hxintT : f x ∈ interior (f '' convexHull ℝ (t : Set V3)) :=
    interior_mono (union_subset (himages a hNa hat) (himages b hNb hbt)) hxint
  have hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) :=
    (K.indep ht).convexHull_subset_intrinsicFrontier hrt hxr
  have hfT : InjOn f (affineSpan ℝ (convexHull ℝ (t : Set V3))) := by
    rwa [affineSpan_convexHull]
  have hxfront : f x ∈ frontier (f '' convexHull ℝ (t : Set V3)) := by
    apply intrinsicFrontier_subset_frontier (𝕜 := ℝ)
    have he : intrinsicFrontier ℝ (f '' convexHull ℝ (t : Set V3)) =
        f '' intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) :=
      f.toAffineMap.intrinsicFrontier_image_of_injOn _ hfT
    exact he.symm.subset (mem_image_of_mem f hxf)
  exact hxfront.2 hxintT

private theorem original_cofaces_from_marked_refinement
    (K R : SimplicialComplex ℝ V3) (hR : R.faces.Finite)
    (hRK : R.IsSubdivision K) (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {q : V3 → V2} (hq : R.AffineOnFaces q) (hi : InjOn q R.space)
    {s r : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (hr : r ∈ R.faces) (hr2 : r.card = 2)
    {x : V3} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hxr : x ∈ intrinsicInterior ℝ (convexHull ℝ (r : Set V3)))
    (hint : q x ∈ interior (q '' R.space)) :
    ∃ A B : Finset V3, A ∈ K.faces ∧ B ∈ K.faces ∧
      A.card = 3 ∧ B.card = 3 ∧ s ⊆ A ∧ s ⊆ B ∧ A ≠ B ∧
      ∀ t ∈ K.faces, s ⊆ t → t ⊆ A ∨ t ⊆ B := by
  classical
  let N := hq.embeddedImage hi
  have hN : N.faces.Finite := hq.embeddedImage_finite hi hR
  have hrN : r.image q ∈ N.faces :=
    (hq.image_mem_embeddedImage_iff hi (R.subset_space hr)).mpr hr
  have hcard : (r.image q).card = Module.finrank ℝ V2 := by
    rw [Finset.card_image_iff.mpr (hi.mono (R.subset_space hr)), hr2]
    simp [Module.finrank_prod]
  have hqx : q x ∈ convexHull ℝ (r.image q : Set V2) := by
    rw [Finset.coe_image, ← hq.image_convexHull hr]
    exact mem_image_of_mem q (intrinsicInterior_subset hxr)
  have hqxint : q x ∈ interior N.space := by
    rw [hq.embeddedImage_space hi]
    exact hint
  have hcount := N.faceLink_ncard_eq_two_of_hull_meets_interior
    hN hrN hcard ⟨q x, hqx, hqxint⟩
  rw [hq.ncard_embeddedImage_faceLink hi hr,
    R.ncard_faceLink_vertices_eq_cofaces, hr2] at hcount
  obtain ⟨a, b, hab, hset⟩ := ncard_eq_two.mp hcount
  have ha : a ∈ R.faces ∧ a.card = 3 ∧ r ⊆ a := by
    change a ∈ {u | u ∈ R.faces ∧ u.card = 3 ∧ r ⊆ u}
    rw [hset]
    exact Or.inl rfl
  have hb : b ∈ R.faces ∧ b.card = 3 ∧ r ⊆ b := by
    change b ∈ {u | u ∈ R.faces ∧ u.card = 3 ∧ r ⊆ u}
    rw [hset]
    exact Or.inr rfl
  have hcofaces : ∀ u ∈ R.faces, r ⊆ u → u ⊆ a ∨ u ⊆ b := by
    intro u hu hru
    have hu3 : u.card ≤ 3 := by
      simpa [Module.finrank_prod] using hq.face_card_le_of_injOn hi hu
    have hu2 := Finset.card_le_card hru
    by_cases he : u.card = 2
    · have hru' : r = u := Finset.eq_of_subset_of_card_le hru (by omega)
      exact Or.inl (hru' ▸ ha.2.2)
    · have humem : u ∈ {v | v ∈ R.faces ∧ v.card = 3 ∧ r ⊆ v} :=
        ⟨hu, by omega, hru⟩
      rw [hset] at humem
      exact humem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
        (fun h => Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨A, hA, haA⟩ := hRK.face_subset a ha.1
  obtain ⟨B, hB, hbB⟩ := hRK.face_subset b hb.1
  have hsA : s ⊆ A := K.subset_of_mem_intrinsicInterior_face hs hA hxs
    (haA (convexHull_mono ha.2.2 (intrinsicInterior_subset hxr)))
  have hsB : s ⊆ B := K.subset_of_mem_intrinsicInterior_face hs hB hxs
    (hbB (convexHull_mono hb.2.2 (intrinsicInterior_subset hxr)))
  have hA3 : A.card = 3 := by
    have hle := (R.indep ha.1).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (a : Set V3)).trans
        (haA.trans (convexHull_subset_affineSpan (s := (A : Set V3)))))
    have hupper := hbound A hA
    omega
  have hB3 : B.card = 3 := by
    have hle := (R.indep hb.1).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (b : Set V3)).trans
        (hbB.trans (convexHull_subset_affineSpan (s := (B : Set V3)))))
    have hupper := hbound B hB
    omega
  have hAB : A ≠ B := by
    intro he
    have hsA' : s ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsA, by
      intro h
      have hc := congrArg Finset.card h
      omega⟩
    exact fine_pair_not_in_one_triangle K R hr ha.1 hb.1 hr2 ha.2.1 hb.2.1
      ha.2.2 hb.2.2 hab hA hA3 hsA' haA (he.symm ▸ hbB) hxr
      (intrinsicInterior_subset hxs)
  obtain ⟨U, hU, hxU, hRU⟩ :=
    R.exists_open_two_coface_carrier_germ hR hr ha.1 hb.1 hcofaces hxr
  refine ⟨A, B, hA, hB, hA3, hB3, hsA, hsB, hAB, ?_⟩
  intro t ht hst
  obtain ⟨y, hyt, hyU⟩ :=
    (convex_convexHull ℝ (t : Set V3)).intrinsicInterior_inter_open_nonempty hU
      ⟨x, convexHull_mono hst (intrinsicInterior_subset hxs), hxU⟩
  have hyR : y ∈ R.space := hRK.space_eq.symm.subset
    (K.convexHull_subset_space ht (intrinsicInterior_subset hyt))
  rcases (hRU y hyU).mp hyR with hya | hyb
  · exact Or.inl (K.subset_of_mem_intrinsicInterior_face ht hA hyt (haA hya))
  · exact Or.inr (K.subset_of_mem_intrinsicInterior_face ht hB hyt (hbB hyb))

private theorem original_edge_point_avoiding_vertices
    (K R : SimplicialComplex ℝ V3) (hR : R.faces.Finite)
    {q : V3 → V2} (hq : ContinuousOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : V3} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hint : q p ∈ interior (q '' K.space)) :
    ∃ x : V3, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)) ∧
      x ∉ R.vertices ∧ q x ∈ interior (q '' K.space) := by
  classical
  have hpK := K.convexHull_subset_space hs (intrinsicInterior_subset hp)
  let U : Set K.space := (fun x : K.space => q x) ⁻¹' interior (q '' K.space)
  have hU : IsOpen U := isOpen_interior.preimage hq.domRestrict
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have hpU : (⟨p, hpK⟩ : K.space) ∈ U := hint
  have hpW : p ∈ W := hWU.symm.subset hpU
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  have hex : ∃ w ∈ s, w ≠ p := by
    by_cases hup : u = p
    · refine ⟨v, hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      intro hvp
      exact huv (hup.trans hvp.symm)
    · exact ⟨u, hsuv.symm ▸ Finset.mem_insert_self _ _, hup⟩
  obtain ⟨w, hw, hwp⟩ := hex
  let S := convexHull ℝ (s : Set V3)
  let P := affineSpan ℝ S
  let pP : P := ⟨p, subset_affineSpan ℝ S (intrinsicInterior_subset hp)⟩
  have hpP : pP ∈ interior (Subtype.val ⁻¹' S : Set P) := by
    obtain ⟨y, hy, he⟩ := mem_intrinsicInterior.mp hp
    have hyP : y = pP := Subtype.ext he
    exact hyP ▸ hy
  have hdir : w - p ∈ P.direction := P.vsub_mem_direction
    (subset_affineSpan ℝ S (subset_convexHull ℝ (s : Set V3) hw)) pP.property
  let line : ℝ → P := fun r =>
    ⟨r • (w - p) + p, P.vadd_mem_of_mem_direction (P.direction.smul_mem r hdir) pP.property⟩
  let raw : ℝ → V3 := fun r => r • (w - p) + p
  have hline : Continuous line :=
    ((continuous_id.smul continuous_const).add continuous_const).subtype_mk _
  have hraw : Continuous raw := by fun_prop
  have hzero : line 0 = pP := by apply Subtype.ext; simp [line, pP]
  let V := line ⁻¹' interior (Subtype.val ⁻¹' S : Set P) ∩ raw ⁻¹' W
  have hV : IsOpen V := (isOpen_interior.preimage hline).inter (hW.preimage hraw)
  have hzeroV : (0 : ℝ) ∈ V := by
    refine ⟨?_, ?_⟩
    · change line 0 ∈ interior (Subtype.val ⁻¹' S : Set P)
      rwa [hzero]
    · change raw 0 ∈ W
      simpa only [raw, zero_smul, zero_add] using hpW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzeroV)
  have hrawi : Function.Injective raw := by
    intro a b hab
    change a • (w - p) + p = b • (w - p) + p at hab
    exact smul_left_injective ℝ (sub_ne_zero.mpr hwp) (add_right_cancel hab)
  have hbad : (raw ⁻¹' R.vertices).Finite :=
    (R.finite_vertices_of_finite_faces hR).preimage hrawi.injOn
  obtain ⟨r, hr, hrbad⟩ := (Ioo_infinite hε).exists_notMem_finite hbad
  have hrV : r ∈ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
      using hr.2)
  have hxS : raw r ∈ intrinsicInterior ℝ S := ⟨line r, hrV.1, rfl⟩
  refine ⟨raw r, hxS, hrbad, ?_⟩
  have hxK : raw r ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hxS)
  exact hWU.subset (show (⟨raw r, hxK⟩ : K.space) ∈ Subtype.val ⁻¹' W from hrV.2)

private theorem original_edge_cofaces_of_finite_parameter
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : FinitePiecewiseAffineOn q K.space) (hi : InjOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : V3} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hint : q p ∈ interior (q '' K.space)) :
    ∃ A B : Finset V3, A ∈ K.faces ∧ B ∈ K.faces ∧
      A.card = 3 ∧ B.card = 3 ∧ s ⊆ A ∧ s ⊆ B ∧ A ≠ B ∧
      ∀ t ∈ K.faces, s ⊆ t → t ⊆ A ∨ t ⊆ B := by
  classical
  have hqcont := hq.continuousOn
  obtain ⟨T, hT, hTK, hqT⟩ := hq
  obtain ⟨N, hN, hNK, hNT⟩ := K.exists_common_finite_subdivision T hK hT hTK.symm
  let J : SimplicialComplex ℝ V3 :=
    { faces := {u | u ∈ K.faces ∧ u ⊆ s}
      indep := fun hu => K.indep hu.1
      isRelLowerSet_faces := by
        intro u hu
        exact ⟨K.nonempty_of_mem_faces hu.1, fun v hv hne =>
          ⟨K.down_closed hu.1 hv hne, hv.trans hu.2⟩⟩
      inter_subset_convexHull := fun hu hv => K.inter_subset_convexHull hu.1 hv.1 }
  have hJ : J.faces.Finite := hK.subset (fun _ hu => hu.1)
  have hJs : J.space = convexHull ℝ (s : Set V3) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono hu.2 hxu
    · intro hx
      exact SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, Finset.Subset.rfl⟩, hx⟩
  have hJN : J.space ⊆ N.space := fun x hx =>
    hNK.space_eq.symm.subset (K.convexHull_subset_space hs (hJs.subset hx))
  obtain ⟨R, L, hR, hRN, hLR, hLs⟩ :=
    N.exists_subdivision_with_polyhedron_subcomplex J hN hJ hJN
  have hRK : R.IsSubdivision K := hRN.trans hNK
  have hqR : R.AffineOnFaces q := hRN.affineOnFaces (hNT.affineOnFaces hqT)
  have hiR : InjOn q R.space := hi.mono hRK.space_eq.subset
  have hRbound (u : Finset V3) (hu : u ∈ R.faces) : u.card ≤ 3 := by
    simpa [Module.finrank_prod] using hqR.face_card_le_of_injOn hiR hu
  have hbound (u : Finset V3) (hu : u ∈ K.faces) : u.card ≤ 3 :=
    K.face_card_le_of_hull_subset_finite_carrier R hR hu
      ((K.convexHull_subset_space hu).trans hRK.space_eq.symm.subset) hRbound
  obtain ⟨x, hxs, hxnot, hxq⟩ :=
    original_edge_point_avoiding_vertices K R hR hqcont hs hs2 hp hint
  have hxL : x ∈ L.space := (hLs.trans hJs).symm.subset (intrinsicInterior_subset hxs)
  obtain ⟨r, hr, hxr⟩ := L.exists_face_intrinsicInterior_of_finite (hR.subset hLR) hxL
  have hrR : r ∈ R.faces := hLR hr
  have hrsub : convexHull ℝ (r : Set V3) ⊆ convexHull ℝ (s : Set V3) :=
    (L.convexHull_subset_space hr).trans (hLs.trans hJs).subset
  have hrle : r.card ≤ 2 := by
    have h := (R.indep hrR).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (r : Set V3)).trans
        (hrsub.trans (convexHull_subset_affineSpan (s := (s : Set V3)))))
    omega
  have hrpos : 0 < r.card := Finset.card_pos.mpr (L.nonempty_of_mem_faces hr)
  have hrone : r.card ≠ 1 := by
    intro hc
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    have hxv : x = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hxr
    have hvR : v ∈ R.vertices := hrR
    exact hxnot (hxv.symm ▸ hvR)
  exact original_cofaces_from_marked_refinement K R hR hRK hbound hqR hiR hs hs2
    hrR (by omega) hxs hxr (by rwa [hRK.space_eq])

private theorem actual_clipped_parameter
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3}
    (K : SimplicialComplex ℝ (Fin 2 → ℝ)) (hK : K.faces.Finite)
    {j : (Fin 2 → ℝ) → X} (hj : PolyhedralPLInCharts e j K.space)
    (hi : InjOn j K.space) (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ k, (e k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (J L : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hL : L.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hLs : L.space = Q '' (j '' K.space ∩ Q.source) ∩ J.space) :
    ∃ q : V3 → V2, FinitePiecewiseAffineOn q L.space ∧ InjOn q L.space ∧
      ∀ x ∈ interior K.space, j x ∈ Q.source → Q (j x) ∈ interior J.space →
        q (Q (j x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) x ∧
          q (Q (j x)) ∈ interior (q '' L.space) := by
  obtain ⟨P, q₀, _hP, hPs, hq₀, _hq₀K, hright, hleft⟩ :=
    hj.exists_finite_clipped_chart_inverse K hK hi Q hQ J hJ hJQ
  have hLP : L.space = P.space := hLs.trans hPs.symm
  let e₂ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let q : V3 → V2 := e₂ ∘ q₀
  have hq : FinitePiecewiseAffineOn q L.space :=
    (locallyPiecewiseAffineOn_affine
      e₂.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp_finitePiecewiseAffineOn
        (hq₀.restrict L hL hLP.subset) (mapsTo_univ _ _)
  have hqi : InjOn q L.space := by
    intro z hz w hw heq
    have he : q₀ z = q₀ w := e₂.injective heq
    exact (hright z (hLP.subset hz)).2.symm.trans
      ((congrArg (Q ∘ j) he).trans (hright w (hLP.subset hw)).2)
  refine ⟨q, hq, hqi, ?_⟩
  intro x hx hxQ hxJ
  have hleftx : q₀ (Q (j x)) = x :=
    hleft x (interior_subset hx) hxQ (interior_subset hxJ)
  have hvalue : q (Q (j x)) = e₂ x := congrArg e₂ hleftx
  refine ⟨hvalue, ?_⟩
  let O := interior K.space ∩ j ⁻¹' Q.source
  have hO : IsOpen O :=
    (hj.continuousOn.mono interior_subset).isOpen_inter_preimage
      isOpen_interior Q.open_source
  have hcomp : ContinuousOn (Q ∘ j) O := Q.continuousOn.comp
    (hj.continuousOn.mono (fun _ hy => interior_subset hy.1)) (fun _ hy => hy.2)
  have hN : IsOpen (O ∩ (Q ∘ j) ⁻¹' interior J.space) :=
    hcomp.isOpen_inter_preimage hO isOpen_interior
  have hsub : O ∩ (Q ∘ j) ⁻¹' interior J.space ⊆ q₀ '' L.space := by
    intro y hy
    refine ⟨Q (j y), ?_, hleft y (interior_subset hy.1.1) hy.1.2
      (interior_subset hy.2)⟩
    rw [hLs]
    exact ⟨⟨j y, ⟨mem_image_of_mem j (interior_subset hy.1.1), hy.1.2⟩, rfl⟩,
      interior_subset hy.2⟩
  have hxint : x ∈ interior (q₀ '' L.space) :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hN.mem_nhds ⟨⟨hx, hxQ⟩, hxJ⟩) hsub)
  rw [hvalue]
  have himage : e₂.toHomeomorph '' (q₀ '' L.space) = q '' L.space :=
    image_image e₂ q₀ L.space
  exact interior_mono himage.subset ((e₂.toHomeomorph.image_interior _).subset
    (mem_image_of_mem e₂ hxint))

end PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

open PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

open Classical in
/-- At an actual pair in two original triangle interiors, retain
the same face motion and construct the inverse parameters of its
literal endpoint and comparison complexes. Each selected edge has
two exhaustive original cofaces and its whole carrier germ. The
cardinality alternatives are exactly (3,3), (2,3), and (3,2).
No original-face affinity of either inverse is assumed. This is the
incidence assembly in Dehn039 section1 and signed tube Step A.2;
protected exceptions and the whole surgery are not asserted. -/
theorem FaceMotionData.exists_original_pair_incidence
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K) (hK₁ : K₁ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces) (hface3 : face.card = 3)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j jfinal : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hji : InjOn j K.space) (hjfinal : PolyhedralPLInCharts t.charts jfinal K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : OpenPartialHomeomorph s.Carrier V3}
    (hB : ∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid V3)
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier} {R Fmark : Set M}
    {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (hboundary : boundary = false)
    (hold : EqOn jfinal j K₀.space)
    (hnext : EqOn jfinal (motion.ambient 1 ∘ j) K₁.space)
    (old : K₀.faces) (hold3 : old.val.card = 3)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ jfinal)
      (convexHull ℝ (old.val : Set V2)))
    {x y : V2} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (face : Set V2)))
    (hxold : x ∉ K₀.space)
    (hy : y ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V2)))
    (hxy : step.projection (step.inclusion (jfinal x)) =
      step.projection (step.inclusion (jfinal y))) :
    ∃ (A : SimplicialComplex ℝ V3) (qA qB : V3 → ℝ × ℝ) (a b : Finset V3),
      A.faces.Finite ∧
      A.faces = (fun v => v.image (motion.coordinates.map 1)) '' motion.freeComplex.faces ∧
      A.space = motion.coordinates.map 1 '' motion.source.space ∧
      FinitePiecewiseAffineOn qA A.space ∧ InjOn qA A.space ∧
      FinitePiecewiseAffineOn qB (motion.targets old).space ∧
      InjOn qB (motion.targets old).space ∧
      a ∈ A.faces ∧ b ∈ (motion.targets old).faces ∧
      Q (jfinal x) = B (step.projection (step.inclusion (jfinal y))) ∧
      Q (jfinal x) ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)) ∧
      Q (jfinal x) ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      qA (Q (jfinal x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) x ∧
      qB (Q (jfinal x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) y ∧
      qA (Q (jfinal x)) ∈ interior (qA '' A.space) ∧
      qB (Q (jfinal x)) ∈ interior (qB '' (motion.targets old).space) ∧
      affineSpan ℝ ((a : Set V3) ∪ (b : Set V3)) = ⊤ ∧
      ((a.card = 3 ∧ b.card = 3) ∨ (a.card = 2 ∧ b.card = 3) ∨
        (a.card = 3 ∧ b.card = 2)) ∧
      (a.card = 2 → ∃ u v : Finset V3,
        u ∈ A.faces ∧ v ∈ A.faces ∧ u.card = 3 ∧ v.card = 3 ∧
        a ⊆ u ∧ a ⊆ v ∧ u ≠ v ∧
        (∀ z ∈ A.faces, a ⊆ z → z ⊆ u ∨ z ⊆ v) ∧
        ∃ W : Set V3, IsOpen W ∧ Q (jfinal x) ∈ W ∧
          ∀ p ∈ W, p ∈ A.space ↔
            p ∈ convexHull ℝ (u : Set V3) ∪ convexHull ℝ (v : Set V3)) ∧
      (b.card = 2 → ∃ u v : Finset V3,
        u ∈ (motion.targets old).faces ∧ v ∈ (motion.targets old).faces ∧
        u.card = 3 ∧ v.card = 3 ∧ b ⊆ u ∧ b ⊆ v ∧ u ≠ v ∧
        (∀ z ∈ (motion.targets old).faces, b ⊆ z → z ⊆ u ∨ z ⊆ v) ∧
        ∃ W : Set V3, IsOpen W ∧ Q (jfinal x) ∈ W ∧
          ∀ p ∈ W, p ∈ (motion.targets old).space ↔
            p ∈ convexHull ℝ (u : Set V3) ∪ convexHull ℝ (v : Set V3)) := by
  classical
  have hfree : motion.freeComplex.faces.Finite :=
    motion.subdivision_finite.subset motion.free_le
  have hHaff : motion.freeComplex.AffineOnFaces (motion.coordinates.map 1) :=
    fun u hu => motion.endpoint_affine u (motion.free_le hu)
  have hHi : InjOn (motion.coordinates.map 1) motion.freeComplex.space :=
    (motion.coordinates.map 1).injective.injOn
  let A := hHaff.embeddedImage hHi
  have hA : A.faces.Finite := hHaff.embeddedImage_finite hHi hfree
  have hAs : A.space = motion.coordinates.map 1 '' motion.freeComplex.space :=
    hHaff.embeddedImage_space hHi
  have hK₁finite : K₁.faces.Finite := hK.subset hK₁
  have hK₁K := SimplicialComplex.space_subset_of_le hK₁
  have hsource : motion.freeComplex.space =
      Q '' (j '' K₁.space ∩ Q.source) ∩ motion.support.space :=
    motion.free_space.trans motion.source_space
  obtain ⟨q₀, hq₀, hq₀i, hq₀interior⟩ := actual_clipped_parameter K₁ hK₁finite
    (hj.restrict_finite K₁ hK₁finite hK₁K) (hji.mono hK₁K) Q hQ
    motion.support motion.freeComplex motion.support_finite hfree
    motion.support_upper hsource
  have hback : MapsTo (motion.coordinates.map 1).symm A.space
      motion.freeComplex.space := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hAs.subset hz
    simpa only [(motion.coordinates.map 1).symm_apply_apply] using hw
  let qA : V3 → ℝ × ℝ := q₀ ∘ (motion.coordinates.map 1).symm
  have hqA : FinitePiecewiseAffineOn qA A.space := hq₀.comp
    (motion.coordinates.finitePiecewiseAffineOn_finite_polyhedron 1 A hA).2 hback
  have hqAi : InjOn qA A.space := by
    intro z hz w hw heq
    exact (motion.coordinates.map 1).symm.injective (hq₀i (hback hz) (hback hw) heq)
  have hqimage : qA '' A.space = q₀ '' motion.freeComplex.space := by
    rw [hAs, image_image]
    congr 1
    funext z
    exact congrArg q₀ ((motion.coordinates.map 1).symm_apply_apply z)
  let Kold := K.vertexSubcomplex (old.val : Set V2)
  have holdK : old.val ∈ K.faces := hK₀ old.property
  have hKold : Kold.faces.Finite := K.vertexSubcomplex_finite _ hK
  have hKoldK : Kold.space ⊆ K.space :=
    SimplicialComplex.space_subset_of_le (K.vertexSubcomplex_le _)
  have hKolds : Kold.space = convexHull ℝ (old.val : Set V2) :=
    K.vertexSubcomplex_face_space holdK
  let lower := (step.projection ∘ step.inclusion) ∘ jfinal
  have hlower : PolyhedralPLInCharts s.charts lower K.space :=
    hjfinal.project step.chartIndex (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k z _ => congrFun (step.chart_forward k) z)
  obtain ⟨qB, hqB, hqBi, hqBinterior⟩ := actual_clipped_parameter Kold hKold
    (hlower.restrict_finite Kold hKold hKoldK) (hcell.mono hKolds.subset) B hB
    motion.support (motion.targets old) motion.support_finite (motion.targets_finite old)
    motion.support_lower (by
      rw [hKolds]
      exact motion.targets_space_of_prefix_agreement hold old)
  have hxnext : x ∈ K₁.space := hsucc.symm.subset (Or.inr (intrinsicInterior_subset hx))
  have hxQ := hjQ (intrinsicInterior_subset hx)
  have hxC := motion.active_supported x hxnext hxold
  have hcoord := motion.coordinate_of_successor_agreement hnext hxnext hxQ (interior_subset hxC)
  have hwholeint : motion.coordinates.map 1 '' interior motion.support.space =
      interior motion.support.space :=
    ((motion.coordinates.map 1).image_interior _).trans
      (congrArg interior (motion.coordinates.carrier 1))
  have hwint : Q (jfinal x) ∈ interior motion.support.space := by
    rw [hcoord]
    exact hwholeint.subset (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have hxint : x ∈ interior K₁.space := by
    let Kface := K.vertexSubcomplex (face : Set V2)
    have hKfaces : Kface.space = convexHull ℝ (face : Set V2) :=
      K.vertexSubcomplex_face_space hface
    have hxface : x ∈ interior Kface.space := Kface.mem_interior_space_of_full_face
      (show face ∈ Kface.faces from ⟨hface, fun _ hv => hv⟩)
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hface3) hx
    exact interior_mono (hKfaces.subset.trans (fun _ hz => hsucc.symm.subset (Or.inr hz)))
      hxface
  have hyint : y ∈ interior Kold.space := Kold.mem_interior_space_of_full_face
    (show old.val ∈ Kold.faces from ⟨holdK, fun _ hv => hv⟩)
    (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hold3) hy
  obtain ⟨_hxQfinal, hyB, hcommon, _hwC, _hwsource, _hwfree, _hwtarget⟩ :=
    motion.original_pair_chart_coordinates hK₀ hface hsucc hji hjQ hval hmaps hold hnext
      old (intrinsicInterior_subset hx) hxold (intrinsicInterior_subset hy) hxy
  obtain ⟨hq₀value, hq₀int⟩ := hq₀interior x hxint hxQ hxC
  have hqAvalue : qA (Q (jfinal x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) x := by
    change q₀ ((motion.coordinates.map 1).symm (Q (jfinal x))) = _
    rw [hcoord, (motion.coordinates.map 1).symm_apply_apply]
    exact hq₀value
  have hqAint : qA (Q (jfinal x)) ∈ interior (qA '' A.space) := by
    rw [hqimage]
    change q₀ ((motion.coordinates.map 1).symm (Q (jfinal x))) ∈ _
    rwa [hcoord, (motion.coordinates.map 1).symm_apply_apply]
  obtain ⟨hqBvalue, hqBint⟩ := hqBinterior y hyint hyB (hcommon ▸ hwint)
  have hqBvalue' : qB (Q (jfinal x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) y := by
    rw [hcommon]
    exact hqBvalue
  have hqBint' : qB (Q (jfinal x)) ∈ interior (qB '' (motion.targets old).space) := by
    rw [hcommon]
    exact hqBint
  obtain ⟨a, b, ha, _ha0, hb, hxa, hyb, hacard, hbcard, hspan, hrank⟩ :=
    motion.exists_final_intersection_faces hK hK₀ hface hsucc hj hji hQ hval hmaps hold hnext
      (intrinsicInterior_subset hx) hxold hxQ old (intrinsicInterior_subset hy) hxy
  have haA : a.image (motion.coordinates.map 1) ∈ A.faces :=
    (hHaff.image_mem_embeddedImage_iff hHi (motion.freeComplex.subset_space ha)).mpr ha
  have hac : (a.image (motion.coordinates.map 1)).card = a.card :=
    Finset.card_image_iff.mpr (motion.coordinates.map 1).injective.injOn
  have hxa' : Q (jfinal x) ∈ intrinsicInterior ℝ
      (convexHull ℝ (a.image (motion.coordinates.map 1) : Set V3)) := by
    simpa only [Finset.coe_image] using hxa
  have hxb : Q (jfinal x) ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) := by
    rw [hcommon]
    exact hyb
  have hplane3 : Module.finrank ℝ motion.plane.direction = 3 := by
    rw [motion.interior_plane hboundary, AffineSubspace.direction_top, finrank_top]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hplane3] at hrank
  have hcases : (a.card = 3 ∧ b.card = 3) ∨ (a.card = 2 ∧ b.card = 3) ∨
      (a.card = 3 ∧ b.card = 2) := by omega
  refine ⟨A, qA, qB, a.image (motion.coordinates.map 1), b, hA,
    hHaff.embeddedImage_faces hHi, hAs.trans (congrArg _ motion.free_space),
    hqA, hqAi, hqB, hqBi, haA, hb, hcommon, hxa', hxb, hqAvalue, hqBvalue',
    hqAint, hqBint', ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_image, motion.interior_plane hboundary] using hspan
  · rwa [hac]
  · intro ha2
    obtain ⟨u, v, hu, hv, hu3, hv3, hau, hav, huv, hexhaust⟩ :=
      original_edge_cofaces_of_finite_parameter A hA hqA hqAi haA ha2 hxa' hqAint
    obtain ⟨W, hW, hxW, hwhole⟩ :=
      A.exists_open_two_coface_carrier_germ hA haA hu hv hexhaust hxa'
    exact ⟨u, v, hu, hv, hu3, hv3, hau, hav, huv, hexhaust, W, hW, hxW, hwhole⟩
  · intro hb2
    obtain ⟨u, v, hu, hv, hu3, hv3, hbu, hbv, huv, hexhaust⟩ :=
      original_edge_cofaces_of_finite_parameter (motion.targets old)
        (motion.targets_finite old) hqB hqBi hb hb2 hxb hqBint'
    obtain ⟨W, hW, hxW, hwhole⟩ := (motion.targets old).exists_open_two_coface_carrier_germ
      (motion.targets_finite old) hb hu hv hexhaust hxb
    exact ⟨u, v, hu, hv, hu3, hv3, hbu, hbv, huv, hexhaust, W, hW, hxW, hwhole⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.EmptyInteriorFaceDimension
section
set_option maxHeartbeats 1200000
/-!
# Face bounds from an empty carrier interior

A full-dimensional simplex has nonempty interior. This bounds every
face of an actual carrier with empty interior, and an injective
face-affine image transfers that bound to its original vertices.
See Hudson1969, pp.8--9 and rigidity019, section1.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A geometric carrier with empty ambient interior contains no
full-dimensional face. Finiteness of the complex is unnecessary.
See rigidity019, section1. -/
theorem face_card_le_of_interior_space_eq_empty
    (K : SimplicialComplex ℝ E) (hint : interior K.space = ∅)
    {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ Module.finrank ℝ E := by
  have hle : s.card ≤ Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_coe] using
      (K.indep hs).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  by_contra hnot
  have hcard : s.card = Module.finrank ℝ E + 1 := by omega
  let b := (K.indep hs).affineBasisOfCard hcard
  have hnonempty : (interior (convexHull ℝ (s : Set E))).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    simpa [b] using b.tot
  obtain ⟨x, hx⟩ := hnonempty
  exact Set.notMem_empty x (hint ▸ interior_mono (K.convexHull_subset_space hs) hx)

/-- An actual injective face-affine image with empty interior bounds
each original face by the target dimension. See rigidity019, section1. -/
theorem AffineOnFaces.face_card_le_of_injOn_of_empty_interior
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.AffineOnFaces f) (hi : InjOn f K.space)
    (hint : interior (f '' K.space) = ∅)
    {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ Module.finrank ℝ F := by
  classical
  let L := hf.embeddedImage hi
  have hsL : s.image f ∈ L.faces :=
    (hf.image_mem_embeddedImage_iff hi (K.subset_space hs)).mpr hs
  have hLint : interior L.space = ∅ := by
    rw [hf.embeddedImage_space]
    exact hint
  have hcard := L.face_card_le_of_interior_space_eq_empty hLint hsL
  have himage : (s.image f).card = s.card :=
    Finset.card_image_iff.mpr (hi.mono (K.subset_space hs))
  simpa only [himage] using hcard

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.Intersections.Ranks
section
set_option maxHeartbeats 1200000
/-!
# Surface and rim bounds for the actual intersections

The actual source faces have dimension at most two and its rim faces
have dimension at most one. The produced comparison plane has dimension
three in the interior phase and two in the boundary phase.
See Hudson1969, Lemma4.6, and Dehn032, sections6--8.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The actual produced affine comparison space has the original
ambient dimension, or the nonconstant boundary level's dimension.
No dimension hypothesis is supplied. See Dehn032, sections5--6. -/
theorem MarkedSurfaceMotionData.finrank_plane
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : MarkedSurfaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary) :
    Module.finrank ℝ motion.plane.direction = if boundary = true then 2 else 3 := by
  cases boundary with
  | false =>
    change Module.finrank ℝ motion.plane.direction = 3
    rw [motion.interior_plane rfl]
    rw [AffineSubspace.direction_top, finrank_top]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  | true =>
    obtain ⟨ell, hell, _, hdir, _⟩ := motion.boundary_plane rfl
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    change Module.finrank ℝ motion.plane.direction = 2
    rw [hdir]
    omega

/-- The retained exact rank equation and original source faces imply
rank at most one. Any original edge comparison has rank zero, every
boundary comparison has rank zero, and neither selected affine face
is a vertex. The interior phase cannot select two edges.
The complete rim supplies its own dimension bound.
See Dehn032, sections6--8. -/
theorem MarkedSurfaceMotionData.surface_intersection_rank_bounds
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : MarkedSurfaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (hKdim : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (hAdim : ∀ c ∈ A.faces, c.card ≤ 2)
    {face old : Finset V} (hface : face ∈ K.faces) (hold : old ∈ K.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old ∈ A.faces)
    {a b : Finset V3} (ha : a.card ≤ face.card) (hb : b.card ≤ old.card)
    (hrank : Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
          (a.card - 1) + (b.card - 1)) :
    let d := Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction)
    2 ≤ a.card ∧ 2 ≤ b.card ∧ d ≤ 1 ∧
      (boundary = true → d = 0) ∧
      ((face.card ≤ 2 ∨ old.card ≤ 2) → d = 0) ∧
      (boundary = false → 3 ≤ a.card ∨ 3 ≤ b.card) := by
  have hf3 := hKdim _ hface
  have ho3 := hKdim _ hold
  dsimp only
  cases boundary with
  | false =>
    have hplane : Module.finrank ℝ motion.plane.direction = 3 := motion.finrank_plane
    rw [hplane] at hrank
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro h
      cases h
    · intro h
      rcases h with h | h <;> omega
    · intro _
      omega
  | true =>
    have hplane : Module.finrank ℝ motion.plane.direction = 2 := motion.finrank_plane
    rw [hplane] at hrank
    have hf2 := hAdim _ (hmarked rfl).1
    have ho2 := hAdim _ (hmarked rfl).2
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro _
      omega
    · intro _
      omega
    · intro h
      cases h

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalIntersectionRankBounds
section
set_option maxHeartbeats 1200000
/-!
# Original square and whole-rim bounds for the actual intersections

The original source lies in dimension two, and its complete rim has
empty ambient interior. The actual motion plane has dimension three
in the interior phase and two in the boundary phase. Substitution in
the nonempty-intersection rank equation gives the required bounds.
See Hudson1969, Lemma4.6, and Dehn032, sections6--8.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual produced affine comparison space has the original
ambient dimension, or the nonconstant boundary level's dimension.
No dimension hypothesis is supplied. See Dehn032, sections5--6. -/
theorem FaceMotionData.finrank_plane
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary) :
    Module.finrank ℝ motion.plane.direction = if boundary = true then 2 else 3 := by
  exact MarkedSurfaceMotionData.finrank_plane motion

/-- The retained exact rank equation and original source faces imply
rank at most one. Any original edge comparison has rank zero, every
boundary comparison has rank zero, and neither selected affine face
is a vertex. The interior phase cannot select two edges.
The complete rim supplies its own dimension bound.
See Dehn032, sections6--8. -/
theorem FaceMotionData.original_intersection_rank_bounds
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    {face old : Finset V2} (hface : face ∈ K.faces) (hold : old ∈ K.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old ∈ A.faces)
    {a b : Finset V3} (ha : a.card ≤ face.card) (hb : b.card ≤ old.card)
    (hrank : Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
          (a.card - 1) + (b.card - 1)) :
    let d := Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction)
    2 ≤ a.card ∧ 2 ≤ b.card ∧ d ≤ 1 ∧
      (boundary = true → d = 0) ∧
      ((face.card ≤ 2 ∨ old.card ≤ 2) → d = 0) ∧
      (boundary = false → 3 ≤ a.card ∨ 3 ≤ b.card) := by
  have hKdim (c : Finset V2) (hc : c ∈ K.faces) : c.card ≤ 3 := by
    have hbound := (K.indep hc).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hbound
  have hAdim (c : Finset V2) (hc : c ∈ A.faces) : c.card ≤ 2 := by
    have hint : interior A.space = ∅ := by rw [hA, interior_sphere']
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      A.face_card_le_of_interior_space_eq_empty hint hc
  exact MarkedSurfaceMotionData.surface_intersection_rank_bounds motion hKdim A hAdim
    hface hold hmarked ha hb hrank

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coverings.OriginalFiniteIntersectionCover
section
set_option maxHeartbeats 1200000
/-!
# A finite affine cover of the actual free comparison intersection

The fixed motion supplies finitely many unchanged endpoint faces and
target faces. Select their actual affine intersections satisfying the
proved original source bounds. Every free common point belongs to one
of these intersections, in the same valid original chart coordinates.
See Hudson1969, Lemma4.6, and Dehn032, sections6--8.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual free endpoint intersection with one original earlier
face has a finite cover by affine intersections of dimension at most
one. The whole rim and every original edge comparison give dimension
zero. Both finite complexes and all direction bounds are constructed
from the same retained motion and original source faces.
See Dehn032, sections6--8. -/
theorem FaceMotionData.exists_finite_intersection_cover
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces) :
    ∃ T : Finset (AffineSubspace ℝ V3),
      (∀ L ∈ T,
        (∃ a b : Finset V3, a ∈ motion.freeComplex.faces ∧
          b ∈ (motion.targets old).faces ∧
          L = affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
            affineSpan ℝ (b : Set V3)) ∧
        Module.finrank ℝ L.direction ≤ 1 ∧
        (boundary = true → Module.finrank ℝ L.direction = 0) ∧
        ((face.card ≤ 2 ∨ old.val.card ≤ 2) → Module.finrank ℝ L.direction = 0)) ∧
      ∀ w ∈ motion.coordinates.map 1 '' motion.source.space,
        w ∉ motion.fixedSource.space → w ∈ (motion.targets old).space →
        ∃ L ∈ T, w ∈ L := by
  classical
  let candidates : Set (Finset V3 × Finset V3) :=
    motion.freeComplex.faces ×ˢ (motion.targets old).faces
  let overlap (p : Finset V3 × Finset V3) : AffineSubspace ℝ V3 :=
    affineSpan ℝ (motion.coordinates.map 1 '' (p.1 : Set V3)) ⊓
      affineSpan ℝ (p.2 : Set V3)
  let good : Set (Finset V3 × Finset V3) := candidates ∩
    {p | Module.finrank ℝ (overlap p).direction ≤ 1 ∧
      (boundary = true → Module.finrank ℝ (overlap p).direction = 0) ∧
      ((face.card ≤ 2 ∨ old.val.card ≤ 2) →
        Module.finrank ℝ (overlap p).direction = 0)}
  have hfinite : candidates.Finite :=
    (motion.subdivision_finite.subset motion.free_le).prod (motion.targets_finite old)
  have hgood : good.Finite := hfinite.subset inter_subset_left
  let T := (hgood.image overlap).toFinset
  refine ⟨T, ?_, ?_⟩
  · intro L hL
    obtain ⟨p, hp, rfl⟩ := (hgood.image overlap).mem_toFinset.mp hL
    exact ⟨⟨p.1, p.2, hp.1.1, hp.1.2, rfl⟩, hp.2⟩
  · intro w hsource hfree htarget
    obtain ⟨a, b, ha, ha0, hb, hwa, hwb, _, hbcard, hrank⟩ :=
      motion.exists_position_faces_at_intersection old hsource hfree htarget
    obtain ⟨_, _, _, _, hbound⟩ :=
      motion.exists_active_face_bound hK hface hsucc hj hQ
    have hranks := motion.original_intersection_rank_bounds A hA hface
      (hK₀ old.property) hmarked (hbound a ha ha0).2 hbcard hrank
    have hgoodab : (a, b) ∈ good :=
      ⟨⟨ha, hb⟩, hranks.2.2.1, hranks.2.2.2.1, hranks.2.2.2.2.1⟩
    refine ⟨overlap (a, b), (hgood.image overlap).mem_toFinset.mpr
      (mem_image_of_mem overlap hgoodab), ?_⟩
    exact ⟨convexHull_subset_affineSpan
      (s := motion.coordinates.map 1 '' (a : Set V3)) (intrinsicInterior_subset hwa),
      convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hwb)⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalFiniteEdgeIntersections
section
set_option maxHeartbeats 1200000
/-!
# Finite actual boundary and original-edge comparison intersections

The fixed finite comparison cover has zero-dimensional affine pieces
in these cases. Every such piece contains at most one point, so the
whole free coordinate intersection is finite. No regular crossing
model is inferred at these finitely many points.
See Hudson1969, Lemma4.6, and Dehn032, sections7--8.
-/

set_option autoImplicit false

open Set Geometry

namespace AffineSubspace

/-- An affine subspace whose direction has dimension zero has at
most one point, including the empty affine subspace.
See Dehn032, sections7--8. -/
theorem finite_of_finrank_direction_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AffineSubspace ℝ E)
    (hL : Module.finrank ℝ L.direction = 0) : (L : Set E).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  have hxy := vsub_mem_direction hx hy
  rw [Submodule.finrank_eq_zero.mp hL, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hxy
  exact hxy

end AffineSubspace

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The complete free coordinate intersection with an original
earlier face is finite in the boundary phase, or whenever either
original source face is an edge or vertex. Its finite affine cover
and zero-dimensional direction proofs are actual produced data.
See Dehn032, sections7--8. -/
theorem FaceMotionData.finite_edge_comparison_intersection
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (hsmall : boundary = true ∨ face.card ≤ 2 ∨ old.val.card ≤ 2) :
    {w : V3 | w ∈ motion.coordinates.map 1 '' motion.source.space ∧
      w ∉ motion.fixedSource.space ∧ w ∈ (motion.targets old).space}.Finite := by
  obtain ⟨T, hT, hcover⟩ :=
    motion.exists_finite_intersection_cover hK hK₀ hface hsucc hj hQ A hA old hmarked
  have hzero (L : AffineSubspace ℝ V3) (hL : L ∈ T) :
      Module.finrank ℝ L.direction = 0 :=
    hsmall.elim (hT L hL).2.2.1 (hT L hL).2.2.2
  have hfinite : (⋃ L ∈ (T : Set (AffineSubspace ℝ V3)), (L : Set V3)).Finite :=
    T.finite_toSet.biUnion fun L hL => L.finite_of_finrank_direction_eq_zero (hzero L hL)
  apply hfinite.subset
  intro w hw
  obtain ⟨L, hL, hwL⟩ := hcover w hw.1 hw.2.1 hw.2.2
  exact mem_iUnion₂.mpr ⟨L, hL, hwL⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalFiniteSourceEdgePairs
section
set_option maxHeartbeats 1200000
/-!
# Finite actual source pairs at boundary and original-edge comparisons

Map the actual ordered source pairs to their common original chart
coordinate. The full support and prefix identities place this value
in the finite comparison intersection. The original upper embedding
and earlier-face lower injectivity recover both source coordinates.
See Hudson1969, Lemma4.6, and Dehn032, sections7--8.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The whole set of actual final source pairs for one original
boundary or edge comparison is finite. Valid chart sources and the
coordinate intersection membership are proved from the same retained
motion; the source-pair finiteness uses the actual embedding and
earlier-face projection injectivity. See Dehn032, sections7--8. -/
theorem FaceMotionData.finite_original_edge_pairs
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j jfinal : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hji : InjOn j K.space) (hfinal : InjOn jfinal K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : OpenPartialHomeomorph s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (hold : EqOn jfinal j K₀.space)
    (hnext : EqOn jfinal (motion.ambient 1 ∘ j) K₁.space)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (hsmall : boundary = true ∨ face.card ≤ 2 ∨ old.val.card ≤ 2)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ jfinal)
      (convexHull ℝ (old.val : Set V2))) :
    {z : V2 × V2 | z.1 ∈ convexHull ℝ (face : Set V2) ∧ z.1 ∉ K₀.space ∧
      z.2 ∈ convexHull ℝ (old.val : Set V2) ∧
      step.projection (step.inclusion (jfinal z.1)) =
        step.projection (step.inclusion (jfinal z.2))}.Finite := by
  let pairs : Set (V2 × V2) :=
    {z | z.1 ∈ convexHull ℝ (face : Set V2) ∧ z.1 ∉ K₀.space ∧
      z.2 ∈ convexHull ℝ (old.val : Set V2) ∧
      step.projection (step.inclusion (jfinal z.1)) =
        step.projection (step.inclusion (jfinal z.2))}
  let value (z : V2 × V2) : V3 := Q (jfinal z.1)
  have hcoords (z : V2 × V2) (hz : z ∈ pairs) : jfinal z.1 ∈ Q.source ∧
      value z ∈ motion.coordinates.map 1 '' motion.source.space ∧
      value z ∉ motion.fixedSource.space ∧ value z ∈ (motion.targets old).space := by
    have hxnext : z.1 ∈ K₁.space := hsucc.symm.subset (Or.inr hz.1)
    have hxQ := hjQ hz.1
    have hxC : Q (j z.1) ∈ motion.support.space :=
      interior_subset (motion.active_supported z.1 hxnext hz.2.1)
    have hvalue : value z = motion.coordinates.map 1 (Q (j z.1)) :=
      motion.coordinate_of_successor_agreement hnext hxnext hxQ hxC
    have hwC : value z ∈ motion.support.space := by
      rw [hvalue]
      exact (motion.coordinates.carrier 1).subset
        (mem_image_of_mem (motion.coordinates.map 1) hxC)
    have hfinalpoint : jfinal z.1 = Q.symm (motion.coordinates.map 1 (Q (j z.1))) :=
      (hnext hxnext).trans (motion.chart_formula 1 hxQ)
    have hfinalQ : jfinal z.1 ∈ Q.source := by
      rw [hfinalpoint]
      apply Q.map_target
      apply motion.support_upper
      rwa [← hvalue]
    refine ⟨hfinalQ, ?_, ?_, ?_⟩
    · refine ⟨Q (j z.1), ?_, hvalue.symm⟩
      rw [motion.source_space]
      exact ⟨⟨j z.1, ⟨mem_image_of_mem j hxnext, hxQ⟩, rfl⟩, hxC⟩
    · intro hwfixed
      have hfix : motion.coordinates.map 1 (value z) = value z :=
        motion.coordinates.fixed_protected 1 (value z) hwfixed
      have hsame : Q (j z.1) = value z := (motion.coordinates.map 1).injective
        (hvalue.symm.trans hfix.symm)
      rw [motion.protected_space] at hwfixed
      obtain ⟨⟨v, ⟨⟨xold, hxold, rfl⟩, hjoldQ⟩, hcoord⟩, _⟩ := hwfixed
      have hjx : j z.1 = j xold := Q.injOn hxQ hjoldQ (hsame.trans hcoord.symm)
      have hxx : z.1 = xold := hji (K.convexHull_subset_space hface hz.1)
        (SimplicialComplex.space_subset_of_le hK₀ hxold) hjx
      exact hz.2.1 (hxx.symm ▸ hxold)
    · have hcommon : value z = B (step.projection (step.inclusion (jfinal z.2))) := by
        change Q (jfinal z.1) = B (step.projection (step.inclusion (jfinal z.2)))
        rw [hval, hz.2.2.2]
      rw [motion.targets_space_of_prefix_agreement hold old]
      refine ⟨⟨step.projection (step.inclusion (jfinal z.2)), ?_, hcommon.symm⟩, hwC⟩
      refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ jfinal) hz.2.2.1, ?_⟩
      have hyB := hmaps hfinalQ
      change step.projection (step.inclusion (jfinal z.1)) ∈ B.source at hyB
      rwa [hz.2.2.2] at hyB
  have hinj : InjOn value pairs := by
    intro z hz w hw hzw
    have hx : z.1 = w.1 := hfinal (K.convexHull_subset_space hface hz.1)
      (K.convexHull_subset_space hface hw.1)
      (Q.injOn (hcoords z hz).1 (hcoords w hw).1 hzw)
    have hy : z.2 = w.2 := hcell hz.2.2.1 hw.2.2.1
      (hz.2.2.2.symm.trans ((congrArg
        (fun x => step.projection (step.inclusion (jfinal x))) hx).trans hw.2.2.2))
    exact Prod.ext hx hy
  have hfinite := motion.finite_edge_comparison_intersection
    hK hK₀ hface hsucc hj hQ A hA old hmarked hsmall
  exact hfinite.of_injOn (fun z hz => (hcoords z hz).2) hinj

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalFiniteExceptionalPairs
section
set_option maxHeartbeats 1200000
/-!
# The actual finite set of original-skeleton double pairs

The fixed finite history supplies every comparison used here. At each
actual double pair select the two original minimal faces and orient
them by the original order. A coordinate on the original one-skeleton
forces one selected face to have at most two vertices. The corresponding
actual source-pair set is finite, and only finitely many ordered original
face pairs occur. See Dehn032, sections7--8.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Double pairs with at least one coordinate on the original
one-skeleton form a finite set in the actual source product. Every
motion belongs to the same fixed family constructed by the history.
The boundary phase uses the complete original rim. No regular-crossing
or surgery data are assumed or concluded. See Dehn032, sections7--8. -/
theorem Step.finite_history_original_edge_pairs
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (hbefore : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (hphase : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (hboundary : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
    (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R Fmark : Set M} (states : ℕ → FaceDiskState t K U R Fmark)
    (motions : ∀ i : Fin n,
      FaceMotionData step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R Fmark (boundary i))
    (htransitions : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (hstable : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2))) :
    {z : V2 × V2 | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧
      step.projection (step.inclusion ((states n).map z.1)) =
        step.projection (step.inclusion ((states n).map z.2)) ∧
      ∃ a ∈ K.faces, a.card ≤ 2 ∧
        (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))}.Finite := by
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ (states n).map
  let ordered (i k : Fin n) : Set (V2 × V2) :=
    {z | k < i ∧ ((order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2) ∧
      z.1 ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V2)) ∧
      z.1 ∉ (P i.val).space ∧
      z.2 ∈ convexHull ℝ ((order k).val : Set V2) ∧ p z.1 = p z.2}
  have hinj (l : ℕ) : InjOn (states l).map K.space := by
    intro x hx y hy hxy
    have heq : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states l).embedding.injective hxy
    exact congrArg Subtype.val heq
  have hfinite (i k : Fin n) : (ordered i k).Finite := by
    by_cases hki : k < i
    · by_cases hsmall : (order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2
      · have hkold : (order k).val ∈ (P i.val).faces :=
          (hP i.val).2.symm.subset ⟨k, hki, rfl⟩
        let old : (P i.val).faces := ⟨(order k).val, hkold⟩
        have hmarked : boundary i = true →
            (order i).val ∈ A.faces ∧ old.val ∈ A.faces := by
          intro hb
          have hiA := (hboundary i).mp hb
          exact ⟨hiA, hphase i k hki hiA⟩
        have hnext : EqOn (states n).map ((motions i).ambient 1 ∘ (states i.val).map)
            (P (i.val + 1)).space := by
          intro x hx
          exact (hstable (i.val + 1) n (by omega) le_rfl hx).trans
            (congrFun (htransitions i) x)
        have hpairfinite := (motions i).finite_original_edge_pairs hK (hP i.val).1
          (order i).property (hsucc i) (states i.val).original_PL (hinj i.val) (hinj n)
          (hQ i) (fun x hx => hUQ i ((states i.val).retained (order i) hx))
          (hval i) (hmaps i) (hstable i.val n i.isLt.le le_rfl) hnext
          A hA old hmarked (Or.inr hsmall) (hcell (order k))
        apply hpairfinite.subset
        intro z hz
        exact ⟨intrinsicInterior_subset hz.2.2.1,
          hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
      · exact finite_empty.subset (fun _ hz => False.elim (hsmall hz.2.1))
    · exact finite_empty.subset (fun _ hz => False.elim (hki hz.1))
  have hunion : (⋃ i, ⋃ k, ordered i k ∪ Prod.swap '' ordered i k).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
      (hfinite i k).union ((hfinite i k).image Prod.swap)
  apply hunion.subset
  intro z hz
  obtain ⟨i, k, x, y, hki, hswap, hx, hy, hxold, _, hpair⟩ :=
    SimplicialComplex.exists_ordered_faces_of_double_pair hK order horder hbefore P
      (fun l => (hP l).2) hcell hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1
  have hsmall : (order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2 := by
    obtain ⟨a, ha, hacard, hza⟩ := hz.2.2.2.2
    have hbound {l : Fin n} {w : V2}
        (hw : w ∈ intrinsicInterior ℝ (convexHull ℝ ((order l).val : Set V2)))
        (hwa : w ∈ convexHull ℝ (a : Set V2)) : (order l).val.card ≤ 2 :=
      (Finset.card_le_card
        (K.subset_of_mem_intrinsicInterior_face (order l).property ha hw hwa)).trans hacard
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hza.elim (fun h => Or.inl (hbound hx h)) (fun h => Or.inr (hbound hy h))
    · exact hza.elim (fun h => Or.inr (hbound hy h)) (fun h => Or.inl (hbound hx h))
  have hordered : (x, y) ∈ ordered i k :=
    ⟨hki, hsmall, hx, hxold, intrinsicInterior_subset hy, hpair⟩
  refine mem_iUnion₂.mpr ⟨i, k, ?_⟩
  rcases hswap with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
  · exact Or.inl ((show (x, y) = z from Prod.ext hxz hyz) ▸ hordered)
  · exact Or.inr ⟨(x, y), hordered, Prod.ext hyz hxz⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.TriangleInteriorCrossingChart
section
set_option maxHeartbeats 1200000
/-!
# Actual crossing charts at two triangle interiors

The original maximal simplices give complete local affine
carrier equations. One affine coordinate change normalizes
their transverse planes, and its actual open restriction stays
inside the requested neighborhood. See Dehn032, section8,
and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

/-- Two actual maximal triangle interiors with full affine join
have a complete local PL crossing chart inside any prescribed open
neighborhood. The equations describe the entire two carriers in
that chart, and both map directions are locally PL.
See Dehn032, section8. -/
theorem exists_triangle_interior_crossing_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    {a b : Finset E} (ha : a ∈ K.faces) (hb : b ∈ L.faces)
    (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hamax : ∀ c ∈ K.faces, a ⊆ c → c = a)
    (hbmax : ∀ c ∈ L.faces, b ⊆ c → c = b)
    (hjoin : affineSpan ℝ ((a : Set E) ∪ (b : Set E)) = ⊤)
    {p : E} (hpa : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
    (hpb : p ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set E)))
    {O : Set E} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).2 = 0) ∧
      ∀ x ∈ H.source, x ∈ L.space ↔ (H x).1.1 = 0 := by
  obtain ⟨V, hV, hpV, hKV⟩ := K.exists_open_maximal_face_affine_germ hK ha hamax hpa
  obtain ⟨W, hW, hpW, hLW⟩ := L.exists_open_maximal_face_affine_germ hL hb hbmax hpb
  have hjoin' : affineSpan ℝ (a : Set E) ⊔ affineSpan ℝ (b : Set E) = ⊤ := by
    rw [← AffineSubspace.span_union]
    exact hjoin
  obtain ⟨F, hFzero, hFa, hFb⟩ :=
    (affineSpan ℝ (a : Set E)).exists_centered_crossing_coordinates
      (affineSpan ℝ (b : Set E)) hdim (K.finrank_faceDirection_of_card ha ha3)
      (L.finrank_faceDirection_of_card hb hb3) hjoin'
      (convexHull_subset_affineSpan (s := (a : Set E)) (intrinsicInterior_subset hpa))
      (convexHull_subset_affineSpan (s := (b : Set E)) (intrinsicInterior_subset hpb))
  let U := O ∩ (V ∩ W)
  have hU : IsOpen U := hO.inter (hV.inter hW)
  let H := F.symm.toHomeomorph.toOpenPartialHomeomorphOfImageEq U hU (F.symm '' U) rfl
  have hsource : H.source = U := rfl
  have hforward (x : E) : H x = F.symm x := rfl
  refine ⟨H, ⟨hpO, hpV, hpW⟩, fun _ hx => hx.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hforward, ← hFzero, F.symm_apply_apply]
  · exact locallyPiecewiseAffineOn_affine F.symm.toContinuousAffineMap H.open_source
  · exact locallyPiecewiseAffineOn_affine F.toContinuousAffineMap H.open_target
  · intro x hx
    have hplane : x ∈ affineSpan ℝ (a : Set E) ↔ (F.symm x).2 = 0 := by
      simpa only [F.apply_symm_apply] using hFa (F.symm x)
    exact (hKV x ((hsource.subset hx).2.1)).trans hplane
  · intro x hx
    have hplane : x ∈ affineSpan ℝ (b : Set E) ↔ (F.symm x).1.1 = 0 := by
      simpa only [F.apply_symm_apply] using hFb (F.symm x)
    exact (hLW x ((hsource.subset hx).2.2)).trans hplane

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryHistory
section
set_option maxHeartbeats 1200000
/-!
# Crossed pairs from the actual retained surgery history

The later original source face selects its own recorded motion. Its
literal endpoint and comparison complexes construct the two whole
branch germs. The edge case uses the actual exhaustive cofaces and
the proved vertical-triangle construction inside this history consumer.
This is Dehn039 and signed-tube Step A.2, away from the finite original
source skeleton. Protected repair, boundary repair and tube assembly
remain separate constructions.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 800000 in
-- The three inline face cases elaborate through the same large dependent motion context.
/-- The same actual finite history gives a whole crossed-pair chart at
every double pair off the original source one-skeleton. Both complete
projected original faces, the actual lower chart, its full target domain
and the selected source points remain literal. No ordinary-chart or
coface supplier is assumed. See Dehn039 and signed-tube Step A.2. -/
theorem Step.exists_history_original_crossed_pair
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (Rim : SimplicialComplex ℝ V2) (hRim : Rim.space = Metric.sphere (0 : V2) 1)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (hbefore : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (hboundary : ∀ i, boundary i = true ↔ (order i).val ∈ Rim.faces)
    (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
    (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ piecewiseAffineGroupoid V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R Fmark : Set M} (states : ℕ → FaceDiskState t K U R Fmark)
    (motions : ∀ i : Fin n,
      FaceMotionData step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R Fmark (boundary i))
    (htransitions : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (hstable : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2)))
    {x y : V2} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((states n).map x)) =
      step.projection (step.inclusion ((states n).map y)))
    (hoff : ∀ a ∈ K.faces, a.card ≤ 2 →
      x ∉ convexHull ℝ (a : Set V2) ∧ y ∉ convexHull ℝ (a : Set V2)) :
    ∃ (i k : Fin n) (x' y' : V2) (H : OpenPartialHomeomorph V3 C3),
      k < i ∧ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V2)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set V2)) ∧
      (order i).val.card = 3 ∧ (order k).val.card = 3 ∧ boundary i = false ∧
      (states n).map x' ∈ (Q i).source ∧
      step.projection (step.inclusion ((states n).map y')) ∈ (B i).source ∧
      Q i ((states n).map x') = B i (step.projection (step.inclusion ((states n).map y'))) ∧
      Q i ((states n).map x') ∈ H.source ∧ H.source ⊆ (B i).target ∧
      H (Q i ((states n).map x')) = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ z ∈ H.source,
        z ∈ B i '' (((step.projection ∘ step.inclusion) ∘ (states n).map) ''
          convexHull ℝ ((order i).val : Set V2) ∩ (B i).source) ↔ (H z).2 = 0) ∧
      ∀ z ∈ H.source,
        z ∈ B i '' (((step.projection ∘ step.inclusion) ∘ (states n).map) ''
          convexHull ℝ ((order k).val : Set V2) ∩ (B i).source) ↔ (H z).1.1 = 0 := by
  classical
  obtain ⟨i, k, x', y', hki, hswap, hxface, hyface, hxold, hkold, hpair⟩ :=
    SimplicialComplex.exists_ordered_faces_of_double_pair hK order horder hbefore P
      (fun l => (hP l).2) hcell hx hy hne hxy
  have hcard (a : Finset V2) (ha : a ∈ K.faces) : a.card ≤ 3 := by
    have h := (K.indep ha).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using h
  have hlarge {z : V2} (hz : z = x ∨ z = y) {a : Finset V2}
      (ha : a ∈ K.faces) (hza : z ∈ convexHull ℝ (a : Set V2)) : a.card = 3 := by
    have hu := hcard a ha
    have hn : ¬ a.card ≤ 2 := by
      intro hsmall
      rcases hz with rfl | rfl
      · exact (hoff a ha hsmall).1 hza
      · exact (hoff a ha hsmall).2 hza
    omega
  have hi3 := hlarge (hswap.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    (order i).property (intrinsicInterior_subset hxface)
  have hk3 := hlarge (hswap.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
    (order k).property (intrinsicInterior_subset hyface)
  have hfalse : boundary i = false := by
    cases hbi : boundary i with
    | false => rfl
    | true =>
      have hint : interior Rim.space = ∅ := by rw [hRim, interior_sphere']
      have hbound := Rim.face_card_le_of_interior_space_eq_empty hint ((hboundary i).mp hbi)
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbound
      omega
  let motion := motions i
  let old : (P i.val).faces := ⟨(order k).val, hkold⟩
  let jf := (states n).map
  let jp := (states i.val).map
  let lower : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ jf
  let p := Q i (jf x')
  have hinj : InjOn jp K.space := by
    intro z hz w hw he
    have hzw : (⟨z, hz⟩ : K.space) = ⟨w, hw⟩ :=
      (states i.val).embedding.injective he
    exact congrArg Subtype.val hzw
  have hold := hstable i.val n i.isLt.le le_rfl
  have hnext : EqOn jf (motion.ambient 1 ∘ jp) (P (i.val + 1)).space := by
    intro z hz
    exact (hstable (i.val + 1) n (by omega) le_rfl hz).trans
      (congrFun (htransitions i) z)
  have hjQ : MapsTo jp (convexHull ℝ ((order i).val : Set V2)) (Q i).source :=
    fun z hz => hUQ i ((states i.val).retained (order i) hz)
  obtain ⟨A, qA, qB, a, b, hA, _hAfaces, hAs, hqA, hqAi, hqB, hqBi,
    ha, hb, hcommon, hpa, hpb, _hqAx, _hqBy, _hqAint, _hqBint, hjoin,
    hcases, hacofaces, hbcofaces⟩ :=
    motion.exists_original_pair_incidence hK (hP i.val).1 (hP (i.val + 1)).1
      (order i).property hi3 (hsucc i) (states i.val).original_PL hinj
      (states n).original_PL (hQ i) hjQ (hB i) (hval i) (hmaps i) hfalse
      hold hnext old hk3 (hcell (order k)) hxface hxold hyface hpair
  obtain ⟨hxQ, hyB, _hcommon, _hpC, _hpA, hpnot, _hpL⟩ :=
    motion.original_pair_chart_coordinates (hP i.val).1 (order i).property (hsucc i)
      hinj hjQ (hval i) (hmaps i) hold hnext old (intrinsicInterior_subset hxface)
      hxold (intrinsicInterior_subset hyface) hpair
  have hpint : p ∈ interior motion.support.space := by
    have hxnext : x' ∈ (P (i.val + 1)).space :=
      (hsucc i).symm.subset (Or.inr (intrinsicInterior_subset hxface))
    have hc := motion.active_supported x' hxnext hxold
    have he := motion.coordinate_of_successor_agreement hnext hxnext
      (hjQ (intrinsicInterior_subset hxface)) (interior_subset hc)
    have himage := ((motion.coordinates.map 1).image_interior motion.support.space).trans
      (congrArg interior (motion.coordinates.carrier 1))
    change Q i (jf x') ∈ interior motion.support.space
    rw [he]
    exact himage.subset (mem_image_of_mem (motion.coordinates.map 1) hc)
  let O := interior motion.support.space ∩ motion.fixedSource.spaceᶜ
  have hO : IsOpen O := isOpen_interior.inter
    (motion.fixedSource.isCompact_space_of_finite motion.protected_finite).isClosed.isOpen_compl
  have hpO : p ∈ O := ⟨hpint, hpnot⟩
  have hAbound (u : Finset V3) (hu : u ∈ A.faces) : u.card ≤ 3 := by
    obtain ⟨T, hT, hTs, hTa⟩ := hqA
    have hTi : InjOn qA T.space := hqAi.mono hTs.subset
    exact A.face_card_le_of_hull_subset_finite_carrier T hT hu
      ((A.convexHull_subset_space hu).trans hTs.symm.subset) (fun c hc => by
        simpa [Module.finrank_prod] using hTa.face_card_le_of_injOn hTi hc)
  have hBbound (u : Finset V3) (hu : u ∈ (motion.targets old).faces) : u.card ≤ 3 :=
    (motion.targets_card old u hu).trans_eq hk3
  have hmax {L : SimplicialComplex ℝ V3} {a : Finset V3}
      (hbound : ∀ c ∈ L.faces, c.card ≤ 3) (ha3 : a.card = 3) :
      ∀ c ∈ L.faces, a ⊆ c → c = a := by
    intro c hc hac
    exact (Finset.eq_of_subset_of_card_le hac (by have h := hbound c hc; omega)).symm
  -- This local branch of the actual history proof uses the exhaustive
  -- cofaces just constructed; no inverse affinity on these faces is used.
  have hedge (L N : SimplicialComplex ℝ V3) (hN : N.faces.Finite)
      {a b : Finset V3} (ha : a ∈ L.faces) (hb : b ∈ N.faces)
      (ha2 : a.card = 2) (hb3 : b.card = 3)
      (hbmax : ∀ c ∈ N.faces, b ⊆ c → c = b)
      (hpa : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
      (hpb : p ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)))
      (hjoin : affineSpan ℝ ((a : Set V3) ∪ (b : Set V3)) = ⊤)
      (hcofaces : ∃ u v : Finset V3, u ∈ L.faces ∧ v ∈ L.faces ∧
        u.card = 3 ∧ v.card = 3 ∧ a ⊆ u ∧ a ⊆ v ∧ u ≠ v ∧
        (∀ z ∈ L.faces, a ⊆ z → z ⊆ u ∨ z ⊆ v) ∧
        ∃ W : Set V3, IsOpen W ∧ p ∈ W ∧
          ∀ x ∈ W, x ∈ L.space ↔
            x ∈ convexHull ℝ (u : Set V3) ∪ convexHull ℝ (v : Set V3)) :
      ∃ H : OpenPartialHomeomorph V3 C3,
        p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
        LocallyPiecewiseAffineOn H H.source ∧
        LocallyPiecewiseAffineOn H.symm H.target ∧
        (∀ z ∈ H.source, z ∈ L.space ↔ (H z).1.1 = 0) ∧
        ∀ z ∈ H.source, z ∈ N.space ↔ (H z).2 = 0 := by
    obtain ⟨c, d, hc, hd, hc3, hd3, hac, had, hcd, _hexhaust, W, hW, hpW, hLW⟩ := hcofaces
    obtain ⟨V, hV, hpV, hNV⟩ := N.exists_open_maximal_face_affine_germ hN hb hbmax hpb
    obtain ⟨ell, hell, hplane⟩ :=
      (affineSpan ℝ (b : Set V3)).exists_direction_height_of_codim_one
        (by rw [N.finrank_faceDirection_of_card hb hb3]; simp)
        (convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hpb))
    let height : V3 → ℝ := fun z => ell (z - p)
    have hnonconstant : ∃ z ∈ a, height z ≠ 0 := by
      by_contra hn
      have hzero : ∀ z ∈ a, height z = 0 := by
        intro z hz
        exact not_not.mp (fun he => hn ⟨z, hz, he⟩)
      have hle : affineSpan ℝ ((a : Set V3) ∪ (b : Set V3)) ≤
          affineSpan ℝ (b : Set V3) := affineSpan_le.mpr (union_subset
        (fun z hz => (hplane z).mpr (hzero z hz)) (subset_affineSpan ℝ _))
      rw [hjoin] at hle
      have htop : affineSpan ℝ (b : Set V3) = ⊤ := top_le_iff.mp hle
      have hrank := N.finrank_faceDirection_of_card hb hb3
      rw [htop, AffineSubspace.direction_top, finrank_top] at hrank
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
      omega
    have hsigned : ∃ u v : V3, u ≠ v ∧ a = {u, v} ∧
        height u < 0 ∧ 0 < height v ∧ p ∈ segment ℝ u v := by
      obtain ⟨u, v, huv, hauv⟩ := Finset.card_eq_two.mp ha2
      obtain ⟨w, hw, hsum, hvalue⟩ :=
        (L.indep ha).exists_positive_weights_of_mem_intrinsicInterior hpa
      have hwu := hw u (hauv.symm ▸ Finset.mem_insert_self _ _)
      have hwv := hw v (hauv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hsum' : w u + w v = 1 := by simpa only [hauv, Finset.sum_pair huv] using hsum
      have hraw : w u * ell u + w v * ell v = ell p := by
        simpa only [hauv, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul] using
          congrArg ell hvalue
      have hbalance : w u * height u + w v * height v = 0 := by
        dsimp only [height]
        simp only [map_sub]
        calc
          w u * (ell u - ell p) + w v * (ell v - ell p) =
              (w u * ell u + w v * ell v) - (w u + w v) * ell p := by ring
          _ = 0 := by rw [hraw, hsum', one_mul, sub_self]
      have hn : height u ≠ 0 ∨ height v ≠ 0 := by
        obtain ⟨z, hz, hzero⟩ := hnonconstant
        simp only [hauv, Finset.mem_insert, Finset.mem_singleton] at hz
        exact hz.elim (fun he => Or.inl (he ▸ hzero)) (fun he => Or.inr (he ▸ hzero))
      have hpseg : p ∈ segment ℝ u v := by
        simpa only [hauv, Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hpa
      by_cases hu : height u < 0
      · have hv : 0 < height v := by
          by_contra h
          have h0 := mul_nonpos_of_nonneg_of_nonpos hwv.le (le_of_not_gt h)
          have h1 := mul_neg_of_pos_of_neg hwu hu
          linarith
        exact ⟨u, v, huv, hauv, hu, hv, hpseg⟩
      · have hv : height v < 0 := by
          by_contra h
          have hu0 : 0 ≤ height u := le_of_not_gt hu
          have hv0 : 0 ≤ height v := le_of_not_gt h
          rcases hn with hn | hn
          · have h1 := mul_pos hwu (lt_of_le_of_ne hu0 (Ne.symm hn))
            have h0 := mul_nonneg hwv.le hv0
            linarith
          · have h1 := mul_pos hwv (lt_of_le_of_ne hv0 (Ne.symm hn))
            have h0 := mul_nonneg hwu.le hu0
            linarith
        have hu' : 0 < height u := by
          by_contra h
          have h0 := mul_nonpos_of_nonneg_of_nonpos hwu.le (le_of_not_gt h)
          have h1 := mul_neg_of_pos_of_neg hwv hv
          linarith
        exact ⟨v, u, huv.symm, hauv.trans (Finset.pair_comm _ _), hv, hu',
          (segment_symm ℝ u v) ▸ hpseg⟩
    obtain ⟨u, v, _huv, hauv, hu, hv, hpseg⟩ := hsigned
    have hgap : height v - height u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
    have hellgap : ell v - ell u = height v - height u := by
      dsimp only [height]
      simp only [map_sub]
      ring
    let axis : V3 := (height v - height u)⁻¹ • (v - u)
    have haxisheight : ell axis = 1 := by
      rw [show axis = (height v - height u)⁻¹ • (v - u) from rfl]
      rw [map_smul, map_sub, hellgap]
      exact inv_mul_cancel₀ hgap
    have hker : Module.finrank ℝ ell.ker = 2 := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      omega
    let coords : C2 ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
      simp [Module.finrank_prod, hker])
    let linear : C3 →ₗ[ℝ] V3 :=
      (ell.ker.subtype.comp coords.toLinearMap).comp (LinearMap.fst ℝ C2 ℝ) +
        (LinearMap.snd ℝ C2 ℝ).smulRight axis
    have hlinear (z : C3) : linear z = (coords z.1 : V3) + z.2 • axis := rfl
    have hheight (z : C3) : ell (linear z) = z.2 := by
      have he0 : ell (coords z.1 : V3) = 0 := (coords z.1).property
      rw [hlinear, map_add, map_smul, he0, haxisheight]
      simp
    have hli : Function.Injective linear := by
      intro z w he
      have hlast : z.2 = w.2 := (hheight z).symm.trans ((congrArg ell he).trans (hheight w))
      have hfirst : (coords z.1 : V3) = coords w.1 := by
        have hsum : (coords z.1 : V3) + w.2 • axis = (coords w.1 : V3) + w.2 • axis := by
          simpa only [hlinear, hlast] using he
        exact add_right_cancel hsum
      exact Prod.ext (coords.injective (Subtype.ext hfirst)) hlast
    have hls : Function.Surjective linear := by
      intro z
      let w : ell.ker := ⟨z - ell z • axis, by
        change ell (z - ell z • axis) = 0
        rw [map_sub, map_smul, haxisheight]
        simp⟩
      refine ⟨(coords.symm w, ell z), ?_⟩
      rw [hlinear, coords.apply_symm_apply]
      change z - ell z • axis + ell z • axis = z
      abel
    let equiv := (LinearEquiv.ofBijective linear ⟨hli, hls⟩).toContinuousLinearEquiv
    let F := equiv.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ V3 p)
    have hF (z : C3) : F z = linear z + p := add_comm _ _
    have hFzero : F 0 = p := by rw [hF, map_zero, zero_add]
    have hFheight (z : C3) : height (F z) = z.2 := by
      change ell (F z - p) = z.2
      rw [hF, add_sub_cancel_right, hheight]
    obtain ⟨t₀, _ht₀, ht₀p⟩ := (segment_eq_image_lineMap ℝ u v).subset hpseg
    have hpvalue : u + t₀ • (v - u) = p := by
      rw [AffineMap.lineMap_apply_module] at ht₀p
      calc
        u + t₀ • (v - u) = (1 - t₀) • u + t₀ • v := by module
        _ = p := ht₀p
    have htvalue : t₀ * (height v - height u) = -height u := by
      have h := congrArg ell hpvalue
      rw [map_add, map_smul, map_sub, hellgap] at h
      change ell u + t₀ * (height v - height u) = ell p at h
      have huheight : height u = ell u - ell p := map_sub ell u p
      linarith
    have htdiv : t₀ = -height u * (height v - height u)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (eq_div_iff hgap).mpr htvalue
    have hFaxis (z : ℝ) : F ((0, 0), z) = z • axis + p := by
      rw [hF, hlinear]
      change (coords (0 : C2) : V3) + z • axis + p = z • axis + p
      rw [map_zero]
      change (0 : V3) + z • axis + p = z • axis + p
      rw [zero_add]
    have hFu0 : F ((0, 0), height u) = u := by
      rw [hFaxis, ← hpvalue, htdiv]
      dsimp only [axis]
      module
    have hFv0 : F ((0, 0), height v) = v := by
      calc
        F ((0, 0), height v) = F ((0, 0), height u) + (height v - height u) • axis := by
          rw [hFaxis, hFaxis]
          module
        _ = u + (v - u) := by
          rw [hFu0]
          dsimp only [axis]
          rw [smul_smul, mul_inv_cancel₀ hgap, one_smul]
        _ = v := by abel
    have hFu : F.symm u = ((0, 0), height u) :=
      (congrArg F.symm hFu0).symm.trans (F.symm_apply_apply _)
    have hFv : F.symm v = ((0, 0), height v) :=
      (congrArg F.symm hFv0).symm.trans (F.symm_apply_apply _)
    obtain ⟨w, hwa, hwc⟩ := Finset.exists_eq_insert_iff.mpr ⟨hac, by omega⟩
    obtain ⟨z, hza, hzd⟩ := Finset.exists_eq_insert_iff.mpr ⟨had, by omega⟩
    have haxis (t₀ : ℝ) : F ((0, 0), t₀) ∈ affineSpan ℝ (a : Set V3) := by
      rw [hauv, Finset.coe_pair]
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨(t₀ - height u) / (height v - height u), ?_⟩
      apply F.symm.injective
      have hline : F.symm (AffineMap.lineMap u v ((t₀ - height u) / (height v - height u))) =
          AffineMap.lineMap (F.symm u) (F.symm v) ((t₀ - height u) / (height v - height u)) :=
        F.symm.toAffineEquiv.apply_lineMap _ _ _
      rw [hline, hFu, hFv, F.symm_apply_apply]
      ext <;> simp only [AffineMap.lineMap_apply_module, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero]
      field_simp [hgap]
      ring
    have hnonzero {c : Finset V3} (hc : c ∈ L.faces) {w : V3}
        (hwa : w ∉ a) (hwc : insert w a = c) : (F.symm w).1 ≠ 0 := by
      intro hw
      have hwspan : w ∈ affineSpan ℝ (a : Set V3) := by
        have he : F ((0, 0), (F.symm w).2) = w := by
          change F ((0 : C2), (F.symm w).2) = w
          rw [← hw]
          exact F.apply_symm_apply w
        exact he ▸ haxis (F.symm w).2
      have hwc' : w ∈ c := hwc ▸ Finset.mem_insert_self w a
      have hac' : a ⊆ c := hwc ▸ Finset.subset_insert w a
      have himage : Subtype.val '' {v : c | (v : V3) ∈ a} = (a : Set V3) := by
        ext v
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact hq
        · intro hv
          exact ⟨⟨v, hac' hv⟩, hv, rfl⟩
      exact hwa ((L.indep hc).mem_affineSpan_iff ⟨w, hwc'⟩
        {v : c | (v : V3) ∈ a} |>.mp (himage.symm ▸ hwspan))
    have hw := hnonzero hc hwa hwc
    have hz := hnonzero hd hza hzd
    have hFhull (S : Set V3) : F.symm '' convexHull ℝ S =
        convexHull ℝ (F.symm '' S) := F.symm.toAffineEquiv.toAffineMap.image_convexHull S
    have hcoord (w : V3) : F.symm '' convexHull ℝ (↑(insert w a) : Set V3) =
        convexHull ℝ ({((0, 0), height u), ((0, 0), height v), F.symm w} : Set C3) := by
      rw [hFhull]
      simp only [Finset.coe_insert, hauv, Finset.coe_singleton, image_insert_eq,
        image_singleton, hFu, hFv]
      rw [insert_comm (F.symm w) ((0, 0), height u),
        pair_comm (F.symm w) ((0, 0), height v)]
    have hcda : c ∩ d = a := by
      have hle : (c ∩ d).card ≤ 2 := by
        by_contra hn
        have he : c ∩ d = c :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hcd' : c ⊆ d := he ▸ Finset.inter_subset_right
        exact hcd (Finset.eq_of_subset_of_card_le hcd' (by omega))
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hac had) (by omega)).symm
    have haxisHull : F.symm '' convexHull ℝ (a : Set V3) ⊆ {q : C3 | q.1 = 0} := by
      rw [hFhull]
      simp only [hauv, Finset.coe_pair, image_insert_eq, image_singleton, hFu, hFv]
      apply convexHull_min
      · rintro q (rfl | rfl) <;> rfl
      · exact (convex_singleton (0 : C2)).linear_preimage (LinearMap.fst ℝ C2 ℝ)
    have hback {c : Finset V3} {q : C3}
        (hq : q ∈ F.symm '' convexHull ℝ (c : Set V3)) :
        F q ∈ convexHull ℝ (c : Set V3) := by
      obtain ⟨v, hv, rfl⟩ := hq
      simpa only [F.apply_symm_apply] using hv
    have hinter (q : C3)
        (hqc : q ∈ convexHull ℝ ({(0, height u), (0, height v), F.symm w} : Set C3))
        (hqd : q ∈ convexHull ℝ ({(0, height u), (0, height v), F.symm z} : Set C3)) :
        q.1 = 0 := by
      have hcq : F q ∈ convexHull ℝ (c : Set V3) := hwc ▸ hback ((hcoord w).symm.subset hqc)
      have hdq : F q ∈ convexHull ℝ (d : Set V3) := hzd ▸ hback ((hcoord z).symm.subset hqd)
      have haq : F q ∈ convexHull ℝ (a : Set V3) := by
        rw [← hcda, Finset.coe_inter, ← L.convexHull_inter_convexHull hc hd]
        exact ⟨hcq, hdq⟩
      exact haxisHull ⟨F q, haq, F.symm_apply_apply q⟩
    let V₀ := O ∩ (W ∩ V)
    have hV₀ : IsOpen V₀ := hO.inter (hW.inter hV)
    obtain ⟨T, hTzero, hTO, hT0, hTPL, hTlast, hTwhole⟩ :=
      exists_vertical_triangle_pair_crossing_chart hw hz hu hv
        (F.symm w).2 (F.symm z).2 hinter (F.symm.toHomeomorph.isOpenMap _ hV₀)
        ⟨p, ⟨hpO, hpW, hpV⟩, by
          change F.symm p = 0
          rw [← hFzero, F.symm_apply_apply]⟩
    let H := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans T
    have hsource (q : V3) : q ∈ H.source ↔ F.symm q ∈ T.source := by
      change q ∈ univ ∩ F.symm ⁻¹' T.source ↔ _
      exact and_iff_right (mem_univ q)
    have hlocal {q : V3} (hq : q ∈ H.source) : q ∈ V₀ := by
      obtain ⟨v, hv, he⟩ := hTO ((hsource q).mp hq)
      exact F.symm.injective he ▸ hv
    refine ⟨H, (hsource p).mpr (by rw [← hFzero, F.symm_apply_apply]; exact hTzero),
      fun _ hq => (hlocal hq).1, ?_, ?_, ?_, ?_, ?_⟩
    · change T (F.symm p) = 0
      rw [← hFzero, F.symm_apply_apply, hT0]
    · exact hTPL.1.comp
        (locallyPiecewiseAffineOn_affine F.symm.toContinuousAffineMap isOpen_univ)
    · exact ((locallyPiecewiseAffineOn_affine F.toContinuousAffineMap isOpen_univ).comp
        hTPL.2).mono H.open_target (fun _ hq => ⟨hq.1, mem_univ _⟩)
    · intro q hq
      change q ∈ L.space ↔ (T (F.symm q)).1.1 = 0
      rw [hLW q (hlocal hq).2.1, ← hTwhole _ ((hsource q).mp hq)]
      have hmem (c : Finset V3) : F.symm q ∈ F.symm '' convexHull ℝ (c : Set V3) ↔
          q ∈ convexHull ℝ (c : Set V3) := F.symm.injective.mem_set_image
      change q ∈ convexHull ℝ (c : Set V3) ∪ convexHull ℝ (d : Set V3) ↔
        F.symm q ∈ convexHull ℝ ({((0, 0), height u), ((0, 0), height v), F.symm w} : Set C3) ∪
          convexHull ℝ ({((0, 0), height u), ((0, 0), height v), F.symm z} : Set C3)
      rw [← hcoord w, ← hcoord z, hwc, hzd]
      exact (or_congr (hmem c) (hmem d)).symm
    · intro q hq
      change q ∈ N.space ↔ (T (F.symm q)).2 = 0
      rw [hTlast _ ((hsource q).mp hq)]
      have hlevel : height q = (F.symm q).2 := by
        simpa only [F.apply_symm_apply] using hFheight (F.symm q)
      exact (hNV q (hlocal hq).2.2).trans ((hplane q).trans (by rw [← hlevel]))
  have hchart : ∃ H : OpenPartialHomeomorph V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧ LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ A.space ↔ (H z).2 = 0) ∧
      ∀ z ∈ H.source, z ∈ (motion.targets old).space ↔ (H z).1.1 = 0 := by
    rcases hcases with ⟨ha3, hb3⟩ | ⟨ha2, hb3⟩ | ⟨ha3, hb2⟩
    · exact SimplicialComplex.exists_triangle_interior_crossing_chart (by simp)
        A (motion.targets old) hA (motion.targets_finite old) ha hb ha3 hb3
        (hmax hAbound ha3) (hmax hBbound hb3) hjoin hpa hpb hO hpO
    · obtain ⟨H, hpH, hHO, hH0, hHPL, hHiPL, hHA, hHB⟩ :=
        hedge A (motion.targets old) (motion.targets_finite old) ha hb ha2 hb3
          (hmax hBbound hb3) hpa hpb hjoin (hacofaces ha2)
      let perm : C3 ≃ₗ[ℝ] C3 :=
        { toFun := fun z => ((z.2, z.1.2), z.1.1)
          invFun := fun z => ((z.2, z.1.2), z.1.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let E := perm.toContinuousLinearEquiv.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
      let H' := H.trans E.toHomeomorph.toOpenPartialHomeomorph
      have hsrc : H'.source = H.source := by
        change H.source ∩ H ⁻¹' univ = H.source
        simp only [preimage_univ, inter_univ]
      refine ⟨H', hsrc.symm.subset hpH, hsrc.subset.trans hHO, ?_, ?_, ?_, ?_, ?_⟩
      · change E (H p) = 0
        rw [hH0]
        rfl
      · exact ((locallyPiecewiseAffineOn_affine E.toContinuousAffineMap isOpen_univ).comp
          hHPL).mono H'.open_source (fun _ hz => ⟨hsrc.subset hz, mem_univ _⟩)
      · exact hHiPL.comp
          (locallyPiecewiseAffineOn_affine E.symm.toContinuousAffineMap isOpen_univ)
      · intro z hz
        exact hHA z (hsrc.subset hz)
      · intro z hz
        exact hHB z (hsrc.subset hz)
    · obtain ⟨H, hpH, hHO, hH0, hHPL, hHiPL, hHB, hHA⟩ :=
        hedge (motion.targets old) A hA hb ha hb2 ha3 (hmax hAbound ha3) hpb hpa
          (by simpa only [union_comm] using hjoin) (hbcofaces hb2)
      exact ⟨H, hpH, hHO, hH0, hHPL, hHiPL, hHA, hHB⟩
  obtain ⟨H, hpH, hHO, hH0, hHPL, hHiPL, hHA, hHB⟩ := hchart
  -- These equations recover whole original face images on the same
  -- support, instead of inferring branch equality from face ranks.
  have hactive (z : V3) (hz : z ∈ O) : z ∈ A.space ↔
      z ∈ B i '' (lower '' convexHull ℝ ((order i).val : Set V2) ∩ (B i).source) := by
    constructor
    · intro hzA
      obtain ⟨w, hw, hwz⟩ := hAs.subset hzA
      rw [motion.source_space] at hw
      obtain ⟨⟨v, ⟨⟨q, hqnext, rfl⟩, hqQ⟩, hqw⟩, hwC⟩ := hw
      have hqnot : q ∉ (P i.val).space := by
        intro hqold
        have hwfixed : w ∈ motion.fixedSource.space := by
          rw [motion.protected_space]
          exact ⟨⟨jp q, ⟨mem_image_of_mem jp hqold, hqQ⟩, hqw⟩, hwC⟩
        exact hz.2 ((motion.coordinates.fixed_protected 1 w hwfixed).symm.trans hwz ▸ hwfixed)
      have hqface : q ∈ convexHull ℝ ((order i).val : Set V2) :=
        ((hsucc i).subset hqnext).resolve_left hqnot
      have hqcoord : Q i (jf q) = z := by
        have hc := motion.coordinate_of_successor_agreement hnext hqnext hqQ
          (hqw.symm ▸ hwC)
        exact hc.trans ((congrArg (motion.coordinates.map 1) hqw).trans hwz)
      have hqfinalQ : jf q ∈ (Q i).source := by
        rw [hnext hqnext]
        exact hUQ i (motion.retained 1 (order i) hqface)
      refine ⟨lower q, ⟨mem_image_of_mem lower hqface, (hmaps i) hqfinalQ⟩, ?_⟩
      exact (hval i (jf q)).symm.trans hqcoord
    · rintro ⟨v, ⟨⟨q, hqface, rfl⟩, _hqB⟩, hqz⟩
      have hqnext : q ∈ (P (i.val + 1)).space := (hsucc i).symm.subset (Or.inr hqface)
      have hqQ := hjQ hqface
      have hmapQ : motion.coordinates.map 1 (Q i (jp q)) ∈ (Q i).target :=
        (motion.coordinates.mem_superset_iff motion.support_upper 1 _).mpr
          ((Q i).map_source hqQ)
      have hqcoord : motion.coordinates.map 1 (Q i (jp q)) = z := by
        calc
          motion.coordinates.map 1 (Q i (jp q)) =
              Q i ((Q i).symm (motion.coordinates.map 1 (Q i (jp q)))) :=
            ((Q i).right_inv hmapQ).symm
          _ = Q i (motion.ambient 1 (jp q)) :=
            congrArg (Q i) (motion.chart_formula 1 hqQ).symm
          _ = Q i (jf q) := congrArg (Q i) (hnext hqnext).symm
          _ = B i (lower q) := hval i (jf q)
          _ = z := hqz
      have hqc : Q i (jp q) ∈ motion.support.space :=
        (motion.coordinates.mem_superset_iff (Subset.rfl) 1 _).mp
          (hqcoord.symm ▸ interior_subset hz.1)
      apply hAs.symm.subset
      refine ⟨Q i (jp q), ?_, hqcoord⟩
      rw [motion.source_space]
      exact ⟨⟨jp q, ⟨mem_image_of_mem jp hqnext, hqQ⟩, rfl⟩, hqc⟩
  have hpassive (z : V3) (hz : z ∈ O) : z ∈ (motion.targets old).space ↔
      z ∈ B i '' (lower '' convexHull ℝ ((order k).val : Set V2) ∩ (B i).source) := by
    rw [motion.targets_space_of_prefix_agreement hold old]
    exact and_iff_left (interior_subset hz.1)
  refine ⟨i, k, x', y', H, hki, hswap, hxface, hyface, hi3, hk3, hfalse,
    hxQ, hyB, hcommon, hpH, fun z hz => motion.support_lower
      (interior_subset (hHO hz).1), hH0, hHPL, hHiPL, ?_, ?_⟩
  · intro z hz
    exact (hactive z (hHO hz)).symm.trans (hHA z hz)
  · intro z hz
    exact (hpassive z (hHO hz)).symm.trans (hHB z hz)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.ProperFaceHalfCarrier
section
set_option maxHeartbeats 1200000
/-!
# Properness puts every free interior-phase point inside the half-carrier

The retained whole active face lies inside the full support box.
Its points on the zero plane are exactly original rim points, all
already in the fixed prefix. Every remaining point has strictly
positive affine height and lies inside the actual closed half-box.
See Hudson1969, Lemma4.6, and Dehn032, section6.
-/

set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

/-- The original whole-boundary properness equation and complete
rim inclusion discharge the free-face interior condition for the
actual half-carrier. No pointwise interior supplier is assumed for
the half-carrier itself. See Dehn032, section6. -/
theorem free_source_inside_half_carrier
    {U X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : OpenPartialHomeomorph X E) (ell : E →ᴬ[ℝ] ℝ)
    {D A P S : Set U} {R : Set X} {J C : Set E} {f : U → X}
    (hC : C = J ∩ {z | 0 ≤ ell z})
    (hSD : S ⊆ D) (hAP : A ⊆ P) (hfR : MapsTo f D R)
    (hproper : ∀ x ∈ D, f x ∈ frontier R ↔ x ∈ A)
    (hfQ : MapsTo f S Q.source)
    (hhalf : ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y))
    (hfront : ∀ y ∈ Q.source, y ∈ frontier R ↔ ell (Q y) = 0)
    (hfull : ∀ x ∈ S, Q (f x) ∈ interior J) :
    ∀ x ∈ S, x ∉ P → Q (f x) ∈ interior C := by
  intro x hx hxP
  have hnonneg : 0 ≤ ell (Q (f x)) := (hhalf _ (hfQ hx)).mp (hfR (hSD hx))
  have hne : ell (Q (f x)) ≠ 0 := by
    intro hz
    exact hxP (hAP ((hproper x (hSD hx)).mp ((hfront _ (hfQ hx)).mpr hz)))
  have hpos : 0 < ell (Q (f x)) := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hstrict : {z | 0 < ell z} ⊆ {z | 0 ≤ ell z} :=
    fun z hz => (show 0 < ell z from hz).le
  have hheight : Q (f x) ∈ interior {z | 0 ≤ ell z} :=
    interior_maximal hstrict (isOpen_lt continuous_const ell.continuous) hpos
  rw [hC, interior_inter]
  exact ⟨hfull x hx, hheight⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.InteriorCarrier
section
set_option maxHeartbeats 1200000
/-!
# The actual interior-face support in the original tower step

Pull the paired lower chart's complete region and boundary equations
through the unchanged Step. In a boundary chart, construct the finite
closed half-box and use whole original properness to place every free
active point in its interior. See Hudson1969, Lemma4.6, and Dehn032,
section6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Construct the actual finite convex interior-phase support from
the full box and the original paired chart. Every free active point
lies in its interior, and the whole upper region model is retained.
The designated whole boundary lies in the fixed prefix.
See Dehn032, section6. -/
theorem Step.exists_interior_surface_face_carrier
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ : SimplicialComplex ℝ V) {σ : Finset V} (hσ : σ ∈ K.faces)
    {boundary : Set V} (hrim : boundary ⊆ K₀.space)
    {R : Set M} {j : V → t.Carrier}
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (hproper : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary)
    (Q : OpenPartialHomeomorph t.Carrier E)
    (B : OpenPartialHomeomorph s.Carrier E)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hface : ∀ x ∈ convexHull ℝ (σ : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (hmodel : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) :
    ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧ Convex ℝ L.space ∧ L.space ⊆ J.space ∧
      (∀ x ∈ convexHull ℝ (σ : Set V),
        x ∉ K₀.space → Q (j x) ∈ interior L.space) ∧
      ((L.space = J.space ∧ Q.source ⊆ interior (t.projection ⁻¹' R)) ∨
        ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
          L.space = J.space ∩ {z | 0 ≤ ell z} ∧
          (∀ y ∈ Q.source, y ∈ t.projection ⁻¹' R ↔ 0 ≤ ell (Q y)) ∧
          ∀ y ∈ Q.source,
            y ∈ frontier (t.projection ⁻¹' R) ↔ ell (Q y) = 0) := by
  rcases hmodel with hinside | ⟨ell, hell, hhalf, hfront⟩
  · refine ⟨J, hJ, hcv, Subset.rfl, fun x hx _ => (hface x hx).2,
      Or.inl ⟨rfl, ?_⟩⟩
    intro y hy
    have hp : y ∈ interior
        ((step.projection ∘ step.inclusion) ⁻¹' (s.projection ⁻¹' R)) :=
      preimage_interior_subset_interior_preimage
        (step.projection.continuous.comp step.inclusion.continuous) (hinside (hmaps hy))
    rw [← step.region_preimage R] at hp
    exact hp
  · obtain ⟨L, _, hL, _, hLs, _⟩ :=
      J.exists_finite_nonnegative_zero_pair hJ ell.toAffineMap
    have hupper : ∀ y ∈ Q.source,
        y ∈ t.projection ⁻¹' R ↔ 0 ≤ ell (Q y) := by
      intro y hy
      rw [step.region_preimage R]
      change step.projection (step.inclusion y) ∈ s.projection ⁻¹' R ↔ _
      rw [hval y]
      exact hhalf _ (hmaps hy)
    have hupperfront : ∀ y ∈ Q.source,
        y ∈ frontier (t.projection ⁻¹' R) ↔ ell (Q y) = 0 := by
      intro y hy
      rw [step.frontier_preimage R]
      change step.projection (step.inclusion y) ∈ frontier (s.projection ⁻¹' R) ↔ _
      rw [hval y]
      exact hfront _ (hmaps hy)
    have hLcv : Convex ℝ L.space := by
      rw [hLs]
      exact hcv.inter ((convex_Ici (0 : ℝ)).affine_preimage ell.toAffineMap)
    refine ⟨L, hL, hLcv, hLs.subset.trans inter_subset_left, ?_,
      Or.inr ⟨ell, hell, hLs, hupper, hupperfront⟩⟩
    exact Q.free_source_inside_half_carrier ell hLs (K.convexHull_subset_space hσ)
      hrim hjR hproper (fun x hx => (hface x hx).1) hupper hupperfront
      (fun x hx => (hface x hx).2)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.FiniteChartPrefixCarriers
section
set_option maxHeartbeats 1200000
/-!
# The actual protected coordinate carriers for one source-face step

Construct both clipped images from the original finite prefix and
its actual successor. Every free active point is inside the support,
so the entire support-frontier contact lies in the fixed prefix.
The chart extension fixes that whole original prefix, including its
part outside the support. See Hudson1969, Lemma4.6, and Dehn032,
sections4--6.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- The original finite prefix and successor give actual finite
coordinate carriers with exact full image equations. The protected
frontier condition follows pointwise from the active free source.
See Dehn032, sections4--6. -/
theorem PolyhedralPLInCharts.exists_prefix_face_chart_carriers
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X F}
    (K K₀ : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    {S : Set E} (hsource : K.space = K₀.space ∪ S)
    (Q : OpenPartialHomeomorph X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hfree : ∀ x ∈ S, x ∉ K₀.space → Q (f x) ∈ interior J.space) :
    ∃ P P₀ : SimplicialComplex ℝ F,
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (f '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space := by
  have hK₀K : K₀.space ⊆ K.space := SimplicialComplex.space_subset_of_le hK₀
  have hK₀fin : K₀.faces.Finite := hK.subset hK₀
  have hf₀ := hf.restrict_finite K₀ hK₀fin hK₀K
  obtain ⟨P, hP, hPs⟩ := hf.exists_finite_chart_image_intersection K hK Q hQ J hJ hJQ
  obtain ⟨P₀, hP₀, hP₀s⟩ :=
    hf₀.exists_finite_chart_image_intersection K₀ hK₀fin Q hQ J hJ hJQ
  refine ⟨P, P₀, hP, hP₀, hPs, hP₀s, ?_, hPs.subset.trans inter_subset_right, ?_⟩
  · rw [hP₀s, hPs]
    exact inter_subset_inter_left _ (image_mono (inter_subset_inter_left _
      (image_mono hK₀K)))
  · intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hzJ⟩ := hPs.subset hz.1
    have hx₀ : x ∈ K₀.space := by
      by_contra hn
      have hxS : x ∈ S := (hsource.subset hx).resolve_left hn
      exact hz.2.2 (hfree x hxS hn)
    exact hP₀s.symm.subset ⟨⟨f x, ⟨mem_image_of_mem f hx₀, hfx⟩, rfl⟩, hzJ⟩

end Geometry

namespace OpenPartialHomeomorph

/-- Fixed clipped coordinates and exterior identity fix every
point of the actual original prefix, including its whole portion
outside the support chart. See Dehn032, sections4--6. -/
theorem eqOn_of_fixed_clipped_carrier
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (Q : OpenPartialHomeomorph E X) {C P : Set E} {T : Set X} {g : X → X}
    (hCQ : C ⊆ Q.source)
    (hP : P = Q.symm '' (T ∩ Q.target) ∩ C)
    (hfixed : EqOn g id (Q '' P)) (hout : EqOn g id (Q '' C)ᶜ) :
    EqOn g id T := by
  intro x hx
  by_cases hxC : x ∈ Q '' C
  · obtain ⟨z, hz, rfl⟩ := hxC
    have hzP : z ∈ P := hP.symm.subset
      ⟨⟨Q z, ⟨hx, Q.map_source (hCQ hz)⟩, Q.left_inv (hCQ hz)⟩, hz⟩
    exact hfixed (mem_image_of_mem Q hzP)
  · exact hout hxC

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polyhedra.Mathlib.ProtectedFinitePolyhedronPosition
section
set_option maxHeartbeats 1200000
/-!
# Actual small protected motion of finite polyhedra

The common refinement is constructed from the original finite
carriers. Its free vertices are moved by the proved finite
selection theorem, and the original carrier and protection are
then restored literally in the motion record. The target complexes
stay the original comparison complexes throughout.
See Hudson1969, Lemma4.5, and Dehn029, section5.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

/-- From original finite polyhedra in a finite convex carrier,
construct an actual small ambient motion fixing the protected
polyhedron and the entire exterior of the carrier interior.
One actual source refinement gives the full face alternative
against every original target face. The entire source image is
an actual finite complex. See Dehn029, section5. -/
theorem exists_protected_finite_polyhedron_position
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (hP₀P : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (hfront : P.space ∩ frontier J.space ⊆ P₀.space)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R K K₀ : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      ∃ H : PLCarrierMotion J.space P₀.space ε,
        R.AffineOnFaces (H.map 1) ∧
        (∃ A : SimplicialComplex ℝ E,
          A.faces.Finite ∧ A.space = H.map 1 '' P.space) ∧
        ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
          affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
              (convexHull ℝ (t : Set E)) := by
  obtain ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀, hK₀s,
    hfull, hQ, hQs, hfree⟩ :=
    J.exists_protected_carrier_refinement P P₀ hJ hP hP₀ hcv hP₀P hPJ hfront
  have hRs : R.space = J.space := hRJ.space_eq
  have hRcv : Convex ℝ R.space := hRs.symm ▸ hcv
  have hRQfront : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have hK₀Q : K₀.space ⊆ Q.space := by
    rw [hK₀s, hQs]
    exact subset_union_left
  obtain ⟨H, hHaff, hHfixed, hHfaces⟩ :=
    exists_protected_finite_complex_position R Q K K₀ hR hRcv hQ hRQfront hK
      hfull hK₀Q hfree L hL hε
  let F : PLCarrierMotion J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      fixed_protected := fun t x hx => hHfixed t x (hK₀s.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      finitePL := by
        rw [← hRs]
        exact H.finitePL
      small := H.small }
  refine ⟨R, K, K₀, hR, hRJ, hK, hKs, hK₀, hK₀s, hfull,
    F, hHaff, ?_, hHfaces⟩
  have hKaff : K.AffineOnFaces (H.map 1) := fun s hs => hHaff s (hK hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  refine ⟨hKaff.embeddedImage hinj, hKaff.embeddedImage_finite hinj (hR.subset hK), ?_⟩
  rw [hKaff.embeddedImage_space hinj, hKs]

end Geometry.SimplicialComplex
end
