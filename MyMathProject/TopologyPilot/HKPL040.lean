-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL034
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL036
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL038
import MyMathProject.TopologyPilot.HKPL039

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.OriginalHistoryAffineCover
section
set_option maxHeartbeats 1200000
/-!
# Cover the whole original double relation by affine lines

Choose each ordered-face cover from its actual retained motion.
There are finitely many original faces, and swapping coordinates
is affine. Original minimal-face selection puts every distinct
double pair in this full finite union. See Dehn032, section7,
and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual final double relation of the fixed finite motion
history lies in a finite affine cover of dimension at most one in
the original source product. Every selected cover belongs to the
same actual motion family; no cover or position supplier is added.
See Dehn032, section7. -/
theorem Step.exists_finite_history_affine_cover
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
      (convexHull ℝ (a.val : Set V2))) :
    ∃ T : Finset (AffineSubspace ℝ (V2 × V2)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z : V2 × V2, z.1 ∈ K.space → z.2 ∈ K.space → z.1 ≠ z.2 →
        step.projection (step.inclusion ((states n).map z.1)) =
          step.projection (step.inclusion ((states n).map z.2)) →
        ∃ L ∈ T, z ∈ L := by
  classical
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ (states n).map
  let ordered (i k : Fin n) : Set (V2 × V2) :=
    {z | k < i ∧ z.1 ∈ convexHull ℝ ((order i).val : Set V2) ∧
      z.1 ∉ (P i.val).space ∧
      z.2 ∈ convexHull ℝ ((order k).val : Set V2) ∧ p z.1 = p z.2}
  have hinj (l : ℕ) : InjOn (states l).map K.space := by
    intro x hx y hy hxy
    have heq : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states l).embedding.injective hxy
    exact congrArg Subtype.val heq
  have hordered (i k : Fin n) : ∃ T : Finset (AffineSubspace ℝ (V2 × V2)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z ∈ ordered i k, ∃ L ∈ T, z ∈ L := by
    by_cases hki : k < i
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
      obtain ⟨T, hT, hTc⟩ := (motions i).exists_finite_original_pair_affine_cover
        hK (hP i.val).1 (order i).property (hsucc i) (states i.val).original_PL
        (hinj i.val) (states n).original_PL (hinj n) (hQ i)
        (fun x hx => hUQ i ((states i.val).retained (order i) hx)) (hB i)
        (hval i) (hmaps i) (hstable i.val n i.isLt.le le_rfl) hnext
        A hA old hmarked (hcell (order k))
      exact ⟨T, hT, fun z hz => hTc z hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2⟩
    · exact ⟨∅, by simp, fun z hz => False.elim (hki hz.1)⟩
  choose covers hdim hcover using hordered
  let swap : V2 × V2 →ᵃ[ℝ] V2 × V2 :=
    (LinearEquiv.prodComm ℝ V2 V2).toAffineEquiv.toAffineMap
  let pool : Set (AffineSubspace ℝ (V2 × V2)) :=
    ⋃ i, ⋃ k, (covers i k : Set (AffineSubspace ℝ (V2 × V2))) ∪
      (fun L => L.map swap) '' (covers i k : Set (AffineSubspace ℝ (V2 × V2)))
  have hpool : pool.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
    (covers i k).finite_toSet.union ((covers i k).finite_toSet.image (fun L => L.map swap))
  let T := hpool.toFinset
  refine ⟨T, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, k, hL⟩ := mem_iUnion₂.mp (hpool.mem_toFinset.mp hL)
    rcases hL with hL | ⟨A', hA', rfl⟩
    · exact hdim i k L hL
    · rw [AffineSubspace.map_direction]
      exact (Submodule.finrank_map_le _ _).trans (hdim i k A' hA')
  · intro z hx hy hne hpair
    obtain ⟨i, k, x, y, hki, hswap, hxface, hyface, hxold, _, hxy⟩ :=
      SimplicialComplex.exists_ordered_faces_of_double_pair hK order horder hbefore P
        (fun l => (hP l).2) hcell hx hy hne hpair
    have hmem : (x, y) ∈ ordered i k :=
      ⟨hki, intrinsicInterior_subset hxface, hxold, intrinsicInterior_subset hyface, hxy⟩
    obtain ⟨L, hL, hxyL⟩ := hcover i k (x, y) hmem
    rcases hswap with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
    · refine ⟨L, hpool.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨i, k, Or.inl hL⟩), ?_⟩
      exact (show (x, y) = z from Prod.ext hxz hyz) ▸ hxyL
    · refine ⟨L.map swap, hpool.mem_toFinset.mpr
        (mem_iUnion₂.mpr ⟨i, k, Or.inr (mem_image_of_mem (fun A' => A'.map swap) hL)⟩), ?_⟩
      exact ⟨(x, y), hxyL, Prod.ext hyz hxz⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteAffineCoverFaceBounds
section
set_option maxHeartbeats 1200000
/-!
# Bound actual simplices by a finite affine dimension cover

Each nonempty closed simplex is convex, so the checked intrinsic
finite-cover argument puts the entire simplex in one covering
affine subspace. Affine independence gives its actual cardinality
bound. See Dehn032, section7, and Hudson1969, pp.15--19.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- A finite affine dimension cover of the entire carrier bounds
every actual simplex of the unchanged complex. No purity or ambient
full-dimensionality is required. See Dehn032, section7. -/
theorem face_card_le_of_finite_affine_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (T : Finset (AffineSubspace ℝ E)) {d : ℕ}
    (hd : ∀ A ∈ T, Module.finrank ℝ A.direction ≤ d)
    (hcover : ∀ x ∈ K.space, ∃ A ∈ T, x ∈ A)
    {a : Finset E} (ha : a ∈ K.faces) : a.card ≤ d + 1 := by
  classical
  have hcover' : convexHull ℝ (a : Set E) ⊆ ⋃ A : T, (A.val : Set E) := by
    intro x hx
    obtain ⟨A, hAT, hxA⟩ := hcover x (K.convexHull_subset_space ha hx)
    exact mem_iUnion.mpr ⟨⟨A, hAT⟩, hxA⟩
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ha
  have hne : (convexHull ℝ (a : Set E)).Nonempty :=
    ⟨v, subset_convexHull ℝ (a : Set E) hv⟩
  obtain ⟨A, hA⟩ := Convex.exists_subset_affineSubspace_of_subset_iUnion
    (convex_convexHull ℝ (a : Set E)) hne (fun A : T => A.val) hcover'
  have hvertices : Set.range ((↑) : a → E) ⊆ A.val := by
    rintro x ⟨w, rfl⟩
    exact hA (subset_convexHull ℝ (a : Set E) w.property)
  have hdir : vectorSpan ℝ (Set.range ((↑) : a → E)) ≤ A.val.direction :=
    vectorSpan_mono ℝ hvertices
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : a → E))) ≤ d :=
    (Submodule.finrank_mono hdir).trans (hd A.val A.property)
  have hcard := (K.indep ha).card_le_finrank_succ.trans (Nat.add_le_add_right hrank 1)
  simpa only [Fintype.card_coe] using hcard

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.OriginalHistoryDoubleGraph
section
set_option maxHeartbeats 1200000
/-!
# The whole finite double graph of the actual motion history

The finite history covers its entire original double relation by
affine subspaces of dimension at most one. Apply that bound to the
actual finite relation complex and its literal first-projection
image. Both complete carriers and the finite PL inverse are retained.
See Dehn032, section7, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Construct the exact finite relation graph and source double
graph of the actual fixed history. Every actual face has at most
two vertices, and the full first projection is a finite PL
homeomorphism with finite PL inverse. No crossing or surgery
assertion is inferred. See Dehn032, section7. -/
theorem Step.exists_finite_history_double_graph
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
      (convexHull ℝ (a.val : Set V2))) :
    ∃ (L : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
      (H : L.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion ((states n).map z.1)) =
          step.projection (step.inclusion ((states n).map z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ K.space ∧ ∃ y ∈ K.space, x ≠ y ∧
        step.projection (step.inclusion ((states n).map x)) =
          step.projection (step.inclusion ((states n).map y))} ∧
      (∀ a ∈ L.faces, a.card ≤ 2) ∧ (∀ a ∈ G.faces, a.card ≤ 2) ∧
      H.IsFinitePL ∧ H.symm.IsFinitePL ∧ ∀ z : L.space, (H z : V2) = z.val.1 := by
  obtain ⟨T, hT, hcover⟩ := step.exists_finite_history_affine_cover hK A hA
    order horder hbefore hphase P hP hsucc boundary hboundary Q B J hQ hB hval hmaps
    U hUQ states motions htransitions hstable hcell
  obtain ⟨L, G, H, hL, hG, hLs, hGs, hH, hHi, hHval⟩ :=
    step.exists_finite_double_source_polyhedron K hK (states n).original_PL (states n).embedding
  have hLcover : ∀ z ∈ L.space, ∃ A' ∈ T, z ∈ A' := by
    intro z hz
    have h := hLs.subset hz
    exact hcover z h.1 h.2.1 h.2.2.2 h.2.2.1
  have hLcard : ∀ a ∈ L.faces, a.card ≤ 2 :=
    fun a ha => L.face_card_le_of_finite_affine_cover T hT hLcover ha
  let first : V2 × V2 →ᴬ[ℝ] V2 := (ContinuousLinearMap.fst ℝ V2 V2).toContinuousAffineMap
  have hfirst := (L.affineOnFaces_affine first).finitePiecewiseAffineOn hL
  obtain ⟨T', hT', hcover'⟩ :=
    hfirst.exists_finite_affine_image_cover (C := L.space) Subset.rfl T hT hLcover
  have hGcover : ∀ x ∈ G.space, ∃ A' ∈ T', x ∈ A' := by
    intro x hx
    obtain ⟨hxK, y, hyK, hne, hxy⟩ := hGs.subset hx
    exact hcover' x ⟨(x, y), hLs.symm.subset ⟨hxK, hyK, hxy, hne⟩, rfl⟩
  have hGcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
    fun a ha => G.face_card_le_of_finite_affine_cover T' hT' hGcover ha
  exact ⟨L, G, H, hL, hG, hLs, hGs, hLcard, hGcard, hH, hHi, hHval⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryOldGerms
section
set_option maxHeartbeats 1200000
/-!
# Whole old branch germs from one actual marked assembly

Keep the same initial assembly witnesses for its finite graph, exceptional
relation and crossed faces. Compact source complements isolate those
faces in the two actual inverse branches. Restriction then gives both
whole-disk branch equations inside any requested open set and the
original region interior. This is the original application in Dehn039
and signed-tube Step A.2, before protected and boundary regularization.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 800000 in
-- The retained history and its two whole-branch atlas compositions expand in one producer.
/-- Construct the actual initial marked disk, retain its one full face
history and exact finite double graph, and derive whole two-branch
crossings away from its finite original-skeleton exception set. Every
chart fits the requested original open set and the region interior.
The complete upper preimage and both original-atlas transitions are
retained. No protected-contact or surgery conclusion is asserted.
See Dehn039 and signed-tube Steps A.1--A.3. -/
theorem Step.exists_original_old_crossing_assembly
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup) :
    ∃ (new : StageMarkedDisk t R Fmark base Jgroup)
      (eta : old.rim.Homotopy new.rim) (K A : SimplicialComplex ℝ V2),
      new.basepath = old.basepath.trans (eta.evalAt squareRimBase) ∧
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Rim ∧
      ∃ (n : ℕ) (order : Fin n → K.faces) (P : ℕ → SimplicialComplex ℝ V2)
        (boundary : Fin n → Bool)
        (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
        (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
        (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier)
        (states : ℕ → FaceDiskState t K U R Fmark)
        (motions : ∀ i : Fin n, FaceMotionData step K (P i.val) (P (i.val + 1))
          (states i.val).map (Q i) (B i) (J i) U R Fmark (boundary i)),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        (∀ k, P k ≤ K ∧
          (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
        (∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
          convexHull ℝ ((order i).val : Set V2)) ∧
        (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
        (∀ i k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ i k, (s.charts k).symm.trans (B i) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ i z, Q i z = B i (step.projection (step.inclusion z))) ∧
        (∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source) ∧
        (∀ i, U (order i) ⊆ (Q i).source) ∧
        (states 0).map = old.map ∧ new.map = (states n).map ∧
        (∀ i : Fin n, (states (i.val + 1)).map =
          (motions i).ambient 1 ∘ (states i.val).map) ∧
        (∀ i k, i ≤ k → k ≤ n → EqOn (states k).map (states i).map (P i).space) ∧
        (∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ new.map)
          (convexHull ℝ (a.val : Set V2))) ∧
        ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
          (first : Z.space ≃ₜ G.space) (E : Set (V2 × V2)),
          Z.faces.Finite ∧ G.faces.Finite ∧
          Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
            step.projection (step.inclusion (new.map z.1)) =
              step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
          G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
            step.projection (step.inclusion (new.map x)) =
              step.projection (step.inclusion (new.map y))} ∧
          (∀ a ∈ Z.faces, a.card ≤ 2) ∧ (∀ a ∈ G.faces, a.card ≤ 2) ∧
          first.IsFinitePL ∧ first.symm.IsFinitePL ∧
          (∀ z : Z.space, (first z : V2) = z.val.1) ∧ E.Finite ∧
          E = {z | z ∈ Z.space ∧ ∃ a ∈ K.faces, a.card ≤ 2 ∧
            (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))} ∧
          ∀ a b : D, a ≠ b →
            step.projection (step.inclusion (new.map a)) =
              step.projection (step.inclusion (new.map b)) →
            ((a : V2), (b : V2)) ∉ E →
            ∀ W : Set s.Carrier, IsOpen W →
              step.projection (step.inclusion (new.map a)) ∈ W →
              ∃ (a' b' : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
                (c : V3 ≃L[ℝ] C3) (T : OpenPartialHomeomorph s.Carrier V3),
                ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
                new.map a' ∈ w.left.source ∧ new.map b' ∈ w.right.source ∧
                step.projection (step.inclusion (new.map a)) ∈ T.source ∧
                T.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
                T (step.projection (step.inclusion (new.map a))) = 0 ∧
                (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                (∀ k, (t.charts k).symm.trans (w.left.trans T) ∈
                  piecewiseAffineGroupoid V3 ∧
                  (t.charts k).symm.trans (w.right.trans T) ∈ piecewiseAffineGroupoid V3) ∧
                (step.projection ∘ step.inclusion) ⁻¹' T.source =
                  (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                    (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                (∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0 := by
  classical
  obtain ⟨_, K, A, _, _, hK, hKs, hA, hAK, hAs, _,
    n, order, horder, hbefore, hphase, P, hP, _, _, _,
    boundary, Q, B, J, U, hboundary, hPsucc, _, hcharts, _, hUbox,
    states, hstates0, hsteps, hstable, hcell,
    _, rim', eta, _, _, _, _, _, _, hrim', hout'⟩ :=
    step.exists_original_marked_face_assembly he hF hopen old.piecewiseAffine old.embedding
      old.inside old.whole_boundary_iff old.rim old.boundary_values old.basepath Jgroup old.outside
  choose motions htransitions using fun i : Fin n => hsteps i.val i.isLt
  have hP' : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a} := fun k => (hP k).2
  have hQ := fun i => (hcharts i).2.1
  have hB := fun i => (hcharts i).2.2.1
  have hval := fun i => (hcharts i).2.2.2.2.1
  have hmaps := fun i => (hcharts i).2.2.2.2.2.1
  have hUQ : ∀ i, U (order i) ⊆ (Q i).source := fun i _ hx => (hUbox i hx).1
  let new : StageMarkedDisk t R Fmark base Jgroup := {
    map := (states n).map
    rim := rim'
    piecewiseAffine := by simpa only [hKs] using (states n).original_PL
    embedding := (states n).embedding.comp (Homeomorph.setCongr hKs.symm).isEmbedding
    inside := by simpa only [hKs] using (states n).region
    boundary_values := hrim'
    whole_boundary_iff := fun x => (states n).proper x (hKs.symm.subset x.property)
    basepath := old.basepath.trans (eta.evalAt squareRimBase)
    outside := hout' }
  obtain ⟨Z, G, first, hZ, hG, hZs, hGs, hZcard, hGcard, hfirst, hfirstinv, hfirstval⟩ :=
    step.exists_finite_history_double_graph hK A hAs order horder hbefore hphase
      P hP' hPsucc boundary hboundary Q B J hQ hB hval hmaps U hUQ
      states motions htransitions hstable hcell
  let E : Set (V2 × V2) := {z | z ∈ Z.space ∧ ∃ a ∈ K.faces, a.card ≤ 2 ∧
    (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))}
  have hE : E.Finite := by
    apply (step.finite_history_original_edge_pairs hK A hAs order horder hbefore hphase
      P hP' hPsucc boundary hboundary Q B J hQ hval hmaps U hUQ
      states motions htransitions hstable hcell).subset
    intro z hz
    have hz' := hZs.subset hz.1
    exact ⟨hz'.1, hz'.2.1, hz'.2.2.2, hz'.2.2.1, hz.2⟩
  refine ⟨new, eta, K, A, rfl, hK, hKs, hA, hAK, hAs,
    n, order, P, boundary, Q, B, J, U, states, motions,
    horder, hbefore, hphase, hP', hPsucc, hboundary, hQ, hB, hval, hmaps, hUQ,
    hstates0, rfl, htransitions, hstable, hcell,
    Z, G, first, E, hZ, hG, ?_, ?_, hZcard, hGcard,
    hfirst, hfirstinv, hfirstval, hE, rfl, ?_⟩
  · simpa only [hKs] using hZs
  · simpa only [hKs] using hGs
  intro a b hab hpair hoff W hW haW
  let p := step.projection ∘ step.inclusion
  let jf := new.map
  let lower : V2 → s.Carrier := p ∘ jf
  let y₀ := lower a
  have hinj : InjOn jf K.space := by
    intro x hx y hy heq
    have heq' : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states n).embedding.injective heq
    exact congrArg Subtype.val heq'
  have haK : (a : V2) ∈ K.space := hKs.symm.subset a.property
  have hbK : (b : V2) ∈ K.space := hKs.symm.subset b.property
  have hab' : (a : V2) ≠ b := fun h => hab (Subtype.ext h)
  have habZ : ((a : V2), (b : V2)) ∈ Z.space :=
    hZs.symm.subset ⟨haK, hbK, hpair, hab'⟩
  have hoff' : ∀ c ∈ K.faces, c.card ≤ 2 →
      (a : V2) ∉ convexHull ℝ (c : Set V2) ∧ (b : V2) ∉ convexHull ℝ (c : Set V2) := by
    intro c hc hcard
    constructor
    · intro hac
      exact hoff ⟨habZ, c, hc, hcard, Or.inl hac⟩
    · intro hbc
      exact hoff ⟨habZ, c, hc, hcard, Or.inr hbc⟩
  obtain ⟨i, k, x, y, H, hki, hswap, hxface, hyface, hi3, hk3, _hfalse,
    _hxQ, hyB, hcommon, hpH, _hHB, hH0, hHPL, _hHiPL, hleftface, hrightface⟩ :=
    step.exists_history_original_crossed_pair hK A hAs order horder hbefore
      P hP' hPsucc boundary hboundary Q B J hQ hB hval hmaps U hUQ
      states motions htransitions hstable hcell haK hbK hab' hpair hoff'
  have hxK : x ∈ K.space := K.convexHull_subset_space (order i).property
    (intrinsicInterior_subset hxface)
  have hyK : y ∈ K.space := K.convexHull_subset_space (order k).property
    (intrinsicInterior_subset hyface)
  let a' : D := ⟨x, hKs.subset hxK⟩
  let b' : D := ⟨y, hKs.subset hyK⟩
  have hswap' : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) :=
    hswap.elim (fun h => Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      (fun h => Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
  have hxbase : lower x = y₀ := by
    rcases hswap with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact congrArg lower hx
    · exact (congrArg lower hx).trans hpair.symm
  have hybase : lower y = y₀ := by
    rcases hswap with ⟨_, hy⟩ | ⟨_, hy⟩
    · exact (congrArg lower hy).trans hpair.symm
    · exact congrArg lower hy
  have hxne : x ≠ y := by
    intro heq
    have haa : a' = b' := Subtype.ext heq
    rcases hswap' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab haa
    · exact hab haa.symm
  obtain ⟨w, hxw, hyw⟩ := step.projectionInclusion_local.exists_twoBranchWindow
    (fun z => (step.projectionInclusion_fiber z).1)
    (fun z => (step.projectionInclusion_fiber z).2)
    (hxbase.trans hybase.symm) (fun h => hxne (hinj hxK hyK h))
  have hfullInterior {v : V2} {c : Finset V2} (hc : c ∈ K.faces) (hc3 : c.card = 3)
      (hv : v ∈ intrinsicInterior ℝ (convexHull ℝ (c : Set V2))) :
      v ∈ interior (convexHull ℝ (c : Set V2)) := by
    let L := K.vertexSubcomplex (c : Set V2)
    have hs : L.space = convexHull ℝ (c : Set V2) := K.vertexSubcomplex_face_space hc
    have hint := L.mem_interior_space_of_full_face
      (show c ∈ L.faces from ⟨hc, fun _ hz => hz⟩)
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hc3) hv
    simpa only [hs] using hint
  have hxint := hfullInterior (order i).property hi3 hxface
  have hyint := hfullInterior (order k).property hk3 hyface
  have hbad (c : Finset V2) : IsClosed (jf '' (K.space \ interior (convexHull ℝ (c : Set V2)))) :=
    (((K.isCompact_space_of_finite hK).diff isOpen_interior).image_of_continuousOn
      ((states n).original_PL.continuousOn.mono sdiff_subset)).isClosed
  have isolate (branch : OpenPartialHomeomorph t.Carrier s.Carrier)
      (hbranch : (branch : t.Carrier → s.Carrier) = p) (hbt : branch.target = w.target)
      {v : V2} (hvK : v ∈ K.space) (hvb : jf v ∈ branch.source)
      (hvbase : lower v = y₀) {c : Finset V2}
      (hv : v ∈ interior (convexHull ℝ (c : Set V2))) :
      ∃ V : Set s.Carrier, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ w.target ∧
        ∀ z ∈ V, ∀ q ∈ D, jf q ∈ branch.source → lower q = z →
          q ∈ interior (convexHull ℝ (c : Set V2)) := by
    let bad := jf '' (K.space \ interior (convexHull ℝ (c : Set V2)))
    let V := branch.target ∩ branch.symm ⁻¹' badᶜ
    have hV : IsOpen V := branch.isOpen_inter_preimage_symm (hbad c).isOpen_compl
    have hleft (q : t.Carrier) (hq : q ∈ branch.source) : branch.symm (p q) = q := by
      rw [← congrFun hbranch q]
      exact branch.left_inv hq
    have hyV : y₀ ∈ V := by
      refine ⟨?_, ?_⟩
      · have hpoint : branch (jf v) = y₀ := (congrFun hbranch (jf v)).trans hvbase
        exact hpoint ▸ branch.map_source hvb
      · change branch.symm y₀ ∉ bad
        rw [← hvbase]
        change branch.symm (p (jf v)) ∉ bad
        rw [hleft _ hvb]
        rintro ⟨q, ⟨hq, hqout⟩, heq⟩
        exact hqout ((hinj hq hvK heq).symm ▸ hv)
    refine ⟨V, hV, hyV, fun _ hz => hbt.subset hz.1, ?_⟩
    intro z hz q hqD hqb hqz
    by_contra hqout
    apply hz.2
    have hqinv : branch.symm z = jf q := by
      rw [← hqz]
      exact hleft _ hqb
    exact ⟨q, ⟨hKs.symm.subset hqD, hqout⟩, hqinv.symm⟩
  obtain ⟨V, hV, hyV, hVw, hVL⟩ :=
    isolate w.left w.left_eq w.left_target hxK hxw hxbase hxint
  obtain ⟨V', hV', hyV', _hV'w, hVR⟩ :=
    isolate w.right w.right_eq w.right_target hyK hyw hybase hyint
  have haNotRim : (a : V2) ∉ Rim := by
    intro haRim
    obtain ⟨c, hc, hac⟩ := SimplicialComplex.mem_space_iff.mp (hAs.symm.subset haRim)
    have hint : interior A.space = ∅ := by rw [hAs, interior_sphere']
    have hc2 : c.card ≤ 2 := by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        A.face_card_le_of_interior_space_eq_empty hint hc
    exact (hoff' c (hAK hc) hc2).1 hac
  have hyR : y₀ ∈ interior (s.projection ⁻¹' R) := by
    have hyinside : y₀ ∈ s.projection ⁻¹' R :=
      (step.region_preimage R).subset (new.inside a.property)
    by_contra hn
    have hyfront : y₀ ∈ frontier (s.projection ⁻¹' R) := ⟨subset_closure hyinside, hn⟩
    have hupper : new.map a ∈ frontier (t.projection ⁻¹' R) :=
      (step.frontier_preimage R).symm.subset hyfront
    exact haNotRim ((new.whole_boundary_iff a).mp hupper)
  let N := W ∩ (interior (s.projection ⁻¹' R) ∩ (V ∩ V'))
  have hN : IsOpen N := hW.inter (isOpen_interior.inter (hV.inter hV'))
  have hyN : y₀ ∈ N := ⟨haW, hyR, hyV, hyV'⟩
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let coord := H.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  let T₀ := (B i).trans coord
  let T := T₀.restrOpen N hN
  have hyBi : y₀ ∈ (B i).source := by
    change lower y ∈ (B i).source at hyB
    exact hybase ▸ hyB
  have hycoord : B i y₀ = Q i (jf x) := (congrArg (B i) hybase).symm.trans hcommon.symm
  have hyT : y₀ ∈ T.source :=
    ⟨⟨hyBi, hycoord.symm ▸ hpH, mem_univ _⟩, hyN⟩
  have hTw : T.source ⊆ w.target := fun _ hz => hVw hz.2.2.2.1
  have hTvalue (z : s.Carrier) : c (T z) = H (B i z) := c.apply_symm_apply _
  have hTPL (l : s.Index) : (s.charts l).symm.trans T ∈ piecewiseAffineGroupoid V3 := by
    have hcoord := (locallyPiecewiseAffineOn_affine
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hHPL
    have hcomp := hcoord.comp (hB i l).1
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact hcomp.mono ((s.charts l).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1.1⟩, hz.2.1.2⟩)
  have hbranchPL (branch : OpenPartialHomeomorph t.Carrier s.Carrier)
      (hbranch : (branch : t.Carrier → s.Carrier) = p) (k : t.Index) :
      (t.charts k).symm.trans (branch.trans T) ∈ piecewiseAffineGroupoid V3 := by
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    intro z hz
    obtain ⟨l, hl⟩ := s.cover (branch ((t.charts k).symm z))
    let F := (t.charts k).symm.trans (branch.trans (s.charts l))
    let G := (s.charts l).symm.trans T
    have hF : F ∈ piecewiseAffineGroupoid V3 := step.branch_chart_PL branch
      (fun x _ => congrFun hbranch x) k l
    have hG : G ∈ piecewiseAffineGroupoid V3 := hTPL l
    have hzF : z ∈ F.source := ⟨hz.1, hz.2.1, hl⟩
    have hzG : F z ∈ G.source := by
      refine ⟨(s.charts l).map_source hl, ?_⟩
      change (s.charts l).symm ((s.charts l) (branch ((t.charts k).symm z))) ∈ T.source
      rw [(s.charts l).left_inv hl]
      exact hz.2.2
    obtain ⟨L, hL, hzL, hLF, hLG⟩ := hG.1.comp hF.1 z ⟨hzF, hzG⟩
    refine ⟨L, hL, hzL, ?_, ?_⟩
    · intro q hq
      have hf := (hLF hq).1
      have hg := (hLF hq).2
      refine ⟨hf.1, hf.2.1, ?_⟩
      have he := (s.charts l).left_inv hf.2.2
      exact (congrArg (fun v => v ∈ T.source) he).mp hg.2
    · apply hLG.congr
      intro q hq
      have hf := (hLF hq).1
      change T ((s.charts l).symm ((s.charts l) (branch ((t.charts k).symm q)))) =
        T (branch ((t.charts k).symm q))
      exact congrArg T ((s.charts l).left_inv hf.2.2)
  have hwhole : p ⁻¹' T.source =
      (w.left.source ∩ p ⁻¹' T.source) ∪ (w.right.source ∩ p ⁻¹' T.source) := by
    ext z
    constructor
    · intro hz
      rcases w.whole_preimage.subset (hTw hz) with hl | hr
      · exact Or.inl ⟨hl, hz⟩
      · exact Or.inr ⟨hr, hz⟩
    · exact fun hz => hz.elim And.right And.right
  have hdistinct : (order i).val ≠ (order k).val := by
    intro heq
    exact (ne_of_gt hki) (horder.injective (Subtype.ext heq))
  have hno (u v : K.faces) (hu3 : u.val.card = 3) (hv3 : v.val.card = 3)
      (huv : u.val ≠ v.val) {q : V2}
      (hqu : q ∈ convexHull ℝ (u.val : Set V2))
      (hqv : q ∈ interior (convexHull ℝ (v.val : Set V2))) : False := by
    have hsub := K.subset_of_mem_intrinsicInterior_face v.property u.property
      (interior_subset_intrinsicInterior (𝕜 := ℝ) hqv) hqu
    exact huv ((Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  have hleft (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (jf '' D ∩ w.left.source) ↔
        z ∈ lower '' convexHull ℝ ((order i).val : Set V2) := by
    constructor
    · rintro ⟨v, ⟨⟨q, hqD, rfl⟩, hqL⟩, hqz⟩
      exact ⟨q, interior_subset (hVL z hz.2.2.2.1 q hqD hqL hqz), hqz⟩
    · rintro ⟨q, hqface, hqz⟩
      have hqD := hKs.subset (K.convexHull_subset_space (order i).property hqface)
      have hqwindow : jf q ∈ w.left.source ∪ w.right.source := by
        apply w.whole_preimage.subset
        change lower q ∈ w.target
        rw [hqz]
        exact hTw hz
      rcases hqwindow with hqL | hqR
      · exact ⟨jf q, ⟨mem_image_of_mem jf hqD, hqL⟩, hqz⟩
      · exact (hno (order i) (order k) hi3 hk3 hdistinct hqface
          (hVR z hz.2.2.2.2 q hqD hqR hqz)).elim
  have hright (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (jf '' D ∩ w.right.source) ↔
        z ∈ lower '' convexHull ℝ ((order k).val : Set V2) := by
    constructor
    · rintro ⟨v, ⟨⟨q, hqD, rfl⟩, hqR⟩, hqz⟩
      exact ⟨q, interior_subset (hVR z hz.2.2.2.2 q hqD hqR hqz), hqz⟩
    · rintro ⟨q, hqface, hqz⟩
      have hqD := hKs.subset (K.convexHull_subset_space (order k).property hqface)
      have hqwindow : jf q ∈ w.left.source ∪ w.right.source := by
        apply w.whole_preimage.subset
        change lower q ∈ w.target
        rw [hqz]
        exact hTw hz
      rcases hqwindow with hqL | hqR
      · exact (hno (order k) (order i) hk3 hi3 hdistinct.symm hqface
          (hVL z hz.2.2.2.1 q hqD hqL hqz)).elim
      · exact ⟨jf q, ⟨mem_image_of_mem jf hqD, hqR⟩, hqz⟩
  have hcoordinate (c₀ : Finset V2) (z : s.Carrier) (hz : z ∈ (B i).source) :
      z ∈ lower '' convexHull ℝ (c₀ : Set V2) ↔
        B i z ∈ B i '' (lower '' convexHull ℝ (c₀ : Set V2) ∩ (B i).source) := by
    constructor
    · intro hzface
      exact mem_image_of_mem (B i) ⟨hzface, hz⟩
    · rintro ⟨v, ⟨hvface, hvB⟩, heq⟩
      exact (B i).injOn hvB hz heq ▸ hvface
  refine ⟨a', b', w, c, T, hswap', hxw, hyw, hyT,
    fun z hz => ⟨hz.2.1, hz.2.2.1, hTw hz⟩, ?_, hTPL,
    fun k => ⟨hbranchPL w.left w.left_eq k, hbranchPL w.right w.right_eq k⟩,
    hwhole, ?_, ?_⟩
  · change c.symm (H (B i y₀)) = 0
    rw [hycoord, hH0]
    exact map_zero _
  · intro z hz
    rw [hTvalue]
    exact (hleft z hz).trans ((hcoordinate (order i).val z hz.1.1).trans
      (hleftface (B i z) hz.1.2.1))
  · intro z hz
    rw [hTvalue]
    exact (hright z hz).trans ((hcoordinate (order k).val z hz.1.1).trans
      (hrightface (B i z) hz.1.2.1))

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalGeneralPositionData
section
set_option maxHeartbeats 1200000
/-!
# One constructed original general-position history

Retain every witness of the actual original face history in one object.
The finite schedule and both kinds of local repair can therefore use the
same initial disk, exception relation and old ordinary crossing charts.
This object is constructed by the original history theorem; no repair or
post-repair regularity is a field. See Dehn039 and signed-tube Steps A.1--A.3.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {R Fmark : Set M}
  {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}

/-- All witnesses of one actual original face history. -/
structure OriginalGeneralPositionData (step : Step s t)
    (old : StageMarkedDisk t R Fmark base Jgroup) where
  initial : StageMarkedDisk t R Fmark base Jgroup
  eta : old.rim.Homotopy initial.rim
  K : SimplicialComplex ℝ V2
  A : SimplicialComplex ℝ V2
  basepath : initial.basepath = old.basepath.trans (eta.evalAt squareRimBase)
  source_finite : K.faces.Finite
  source_space : K.space = D2
  boundary_finite : A.faces.Finite
  boundary_subcomplex : A ≤ K
  boundary_space : A.space = Q2
  length : ℕ
  order : Fin length → K.faces
  previous : ℕ → SimplicialComplex ℝ V2
  boundary : Fin length → Bool
  upperChart : Fin length → OpenPartialHomeomorph t.Carrier V3
  lowerChart : Fin length → OpenPartialHomeomorph s.Carrier V3
  carrier : Fin length → SimplicialComplex ℝ V3
  window : K.faces → Set t.Carrier
  states : ℕ → FaceDiskState t K window R Fmark
  motions : ∀ i : Fin length, FaceMotionData step K (previous i.val)
    (previous (i.val + 1)) (states i.val).map (upperChart i) (lowerChart i)
    (carrier i) window R Fmark (boundary i)
  order_bijective : Function.Bijective order
  order_before : ∀ i k, (order k).val ⊂ (order i).val → k < i
  boundary_phase : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces
  previous_faces : ∀ k, previous k ≤ K ∧
    (previous k).faces = {a | ∃ i : Fin length, i.val < k ∧ (order i).val = a}
  successor_space : ∀ i : Fin length, (previous (i.val + 1)).space =
    (previous i.val).space ∪ convexHull ℝ ((order i).val : Set V2)
  boundary_iff : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces
  upper_compatible : ∀ i k,
    (t.charts k).symm.trans (upperChart i) ∈ piecewiseAffineGroupoid V3
  lower_compatible : ∀ i k,
    (s.charts k).symm.trans (lowerChart i) ∈ piecewiseAffineGroupoid V3
  chart_values : ∀ i z,
    upperChart i z = lowerChart i (step.projection (step.inclusion z))
  chart_mapsTo : ∀ i, MapsTo (step.projection ∘ step.inclusion)
    (upperChart i).source (lowerChart i).source
  window_subset : ∀ i, window (order i) ⊆ (upperChart i).source
  first_state : (states 0).map = old.map
  final_state : initial.map = (states length).map
  transitions : ∀ i : Fin length,
    (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map
  stable : ∀ i k, i ≤ k → k ≤ length →
    EqOn (states k).map (states i).map (previous i).space
  cell_injective : ∀ a : K.faces,
    InjOn ((step.projection ∘ step.inclusion) ∘ initial.map)
      (convexHull ℝ (a.val : Set V2))
  relation : SimplicialComplex ℝ (V2 × V2)
  locus : SimplicialComplex ℝ V2
  first : relation.space ≃ₜ locus.space
  exceptional : Set (V2 × V2)
  relation_finite : relation.faces.Finite
  locus_finite : locus.faces.Finite
  relation_space : relation.space = {z | z.1 ∈ D2 ∧ z.2 ∈ D2 ∧
    step.projection (step.inclusion (initial.map z.1)) =
      step.projection (step.inclusion (initial.map z.2)) ∧ z.1 ≠ z.2}
  locus_space : locus.space = {x | x ∈ D2 ∧ ∃ y ∈ D2, x ≠ y ∧
    step.projection (step.inclusion (initial.map x)) =
      step.projection (step.inclusion (initial.map y))}
  relation_dimension : ∀ a ∈ relation.faces, a.card ≤ 2
  locus_dimension : ∀ a ∈ locus.faces, a.card ≤ 2
  first_PL : first.IsFinitePL
  first_inverse_PL : first.symm.IsFinitePL
  first_value : ∀ z : relation.space, (first z : V2) = z.val.1
  exceptional_finite : exceptional.Finite
  exceptional_eq : exceptional = {z | z ∈ relation.space ∧
    ∃ a ∈ K.faces, a.card ≤ 2 ∧
      (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))}
  crossings : ∀ a b : D2, a ≠ b →
    step.projection (step.inclusion (initial.map a)) =
      step.projection (step.inclusion (initial.map b)) →
    ((a : V2), (b : V2)) ∉ exceptional →
    ∀ W : Set s.Carrier, IsOpen W →
      step.projection (step.inclusion (initial.map a)) ∈ W →
      ∃ (a' b' : D2) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (T : OpenPartialHomeomorph s.Carrier V3),
        ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
        initial.map a' ∈ w.left.source ∧ initial.map b' ∈ w.right.source ∧
        step.projection (step.inclusion (initial.map a)) ∈ T.source ∧
        T.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
        T (step.projection (step.inclusion (initial.map a))) = 0 ∧
        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans T) ∈ piecewiseAffineGroupoid V3 ∧
          (t.charts k).symm.trans (w.right.trans T) ∈ piecewiseAffineGroupoid V3) ∧
        (step.projection ∘ step.inclusion) ⁻¹' T.source =
          (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
            (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
        (∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
          (initial.map '' D2 ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
        ∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
          (initial.map '' D2 ∩ w.right.source) ↔ (c (T y)).1.1 = 0

/-- The complete common data are supplied by the proved original history. -/
theorem Step.nonempty_originalGeneralPositionData (step : Step s t)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    (old : StageMarkedDisk t R Fmark base Jgroup) :
    Nonempty (OriginalGeneralPositionData step old) := by
  obtain ⟨initial, eta, K, A, hpath, hK, hKs, hA, hAK, hAs,
    n, order, P, boundary, Q, B, J, U, states, motions,
    horder, hbefore, hphase, hP, hsucc, hboundary, hQ, hB, hval, hmaps, hUQ,
    hstart, hend, htrans, hstable, hcell,
    Z, G, first, E, hZ, hG, hZs, hGs, hZdim, hGdim,
    hfirst, hinverse, hfirstval, hE, hEs, hcross⟩ :=
    step.exists_original_old_crossing_assembly he hF hopen old
  exact ⟨⟨initial, eta, K, A, hpath, hK, hKs, hA, hAK, hAs,
    n, order, P, boundary, Q, B, J, U, states, motions,
    horder, hbefore, hphase, hP, hsucc, hboundary, hQ, hB, hval, hmaps, hUQ,
    hstart, hend, htrans, hstable, hcell,
    Z, G, first, E, hZ, hG, hZs, hGs, hZdim, hGdim,
    hfirst, hinverse, hfirstval, hE, hEs, hcross⟩⟩

/-- One fixed actual history for all subsequent schedules and repairs. -/
noncomputable def Step.originalGeneralPositionData (step : Step s t)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    (old : StageMarkedDisk t R Fmark base Jgroup) : OriginalGeneralPositionData step old :=
  Classical.choice (step.nonempty_originalGeneralPositionData he hF hopen old)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLInitialSegment
section
set_option maxHeartbeats 1200000
/-!
# Initial affine formulas along finite PL segments

The first positive breakpoint supplies a fixed affine formula
near an endpoint. Strict positivity off a zero endpoint gives
a positive scalar slope. See Hudson 1969, pp. 15--16,
Alexander 1924, p. 8 and M76 derivation 224.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite PL map has one affine formula on a nontrivial
initial portion of every affine segment in its domain.
Constant segments are allowed. See Hudson pp. 15--16 and
M76 derivation 224. -/
theorem FinitePiecewiseAffineOn.exists_initial_affine_segment
    {f : E → F} {s : Set E} (hf : FinitePiecewiseAffineOn f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ A : ℝ →ᴬ[ℝ] F,
      EqOn (f ∘ a) A (Icc 0 δ) := by
  classical
  obtain ⟨n, t, ht, ht0, ht1, hformula⟩ :=
    hf.exists_common_affine_segment_partition (ι := Unit) (fun _ => a) (fun _ => ha)
  have hδpos : 0 < t (1 : Fin (n + 2)) := by
    rw [← ht0]
    exact ht (by simp)
  have hδle : t (1 : Fin (n + 2)) ≤ 1 := by
    rw [← ht1]
    exact ht.monotone (Fin.le_last _)
  refine ⟨t (1 : Fin (n + 2)), ⟨hδpos, hδle⟩, ?_⟩
  simpa [ht0] using hformula () (0 : Fin (n + 1))

/-- A finite PL scalar function that vanishes at a segment's
initial endpoint and is positive elsewhere on it has a fixed
positive affine slope near that endpoint. See Alexander p. 8
and M76 derivation 224. -/
theorem FinitePiecewiseAffineOn.exists_positive_initial_slope
    {f : E → ℝ} {s : Set E} (hf : FinitePiecewiseAffineOn f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s)
    (hzero : f (a 0) = 0) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < f (a t)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Icc 0 δ, f (a t) = t * m := by
  obtain ⟨δ, hδ, A, hA⟩ := hf.exists_initial_affine_segment a ha
  have hA0 : A 0 = 0 := (hA ⟨le_rfl, hδ.1.le⟩).symm.trans hzero
  have hlin (t : ℝ) : A t = t * A 1 := by
    have h := A.toAffineMap.apply_lineMap (0 : ℝ) 1 t
    change A (AffineMap.lineMap 0 1 t) = AffineMap.lineMap (A 0) (A 1) t at h
    simpa [AffineMap.lineMap_apply_ring', hA0] using h
  have hδval : f (a δ) = δ * A 1 := (hA ⟨hδ.1.le, le_rfl⟩).trans (hlin δ)
  have hm : 0 < A 1 := by
    have hp := hpos δ hδ
    rw [hδval] at hp
    nlinarith [hδ.1]
  exact ⟨δ, hδ, A 1, hm, fun t ht => (hA ht).trans (hlin t)⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CentralLinkSigns
section
set_option maxHeartbeats 1200000
/-!
# Central surface approaches give actual signed link points

A strict signed-height point in the closed-star neighborhood
has a positive radial representation by a link point. Its
height sign therefore occurs on the literal link. See
Alexander 1924, pp. 6--8 and M76 derivation 248c.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- Positive surface accumulation at a vertex forces a
positive-height point on its actual link. No height signs
at other surface points are assumed. See Alexander pp. 6--8
and M76 derivation 248c. -/
theorem exists_positive_link_point_of_surface_accumulation
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hpos : (0 : E) ∈ closure (K.space ∩ {x | 0 < L x})) :
    ∃ y ∈ (K.link 0).space, 0 < L y := by
  obtain ⟨ε, hε, hnear⟩ := K.exists_ball_inter_space_subset_closedStar hK hzero
  obtain ⟨x, hxball, hxK, hxL⟩ := mem_closure_iff.mp hpos (Metric.ball 0 ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  change 0 < L x at hxL
  have hxzero : x ≠ 0 := by
    intro hx
    simp only [hx, map_zero, lt_self_iff_false] at hxL
  obtain ⟨y, hy, r, hr, hxy⟩ := exists_linkPoint_smul (hnear ⟨hxK, hxball⟩) hxzero
  refine ⟨y, hy, ?_⟩
  rw [hxy, map_smul, smul_eq_mul] at hxL
  exact (mul_pos_iff_of_pos_left hr.1).mp hxL

/-- Both central surface approaches yield both strict signs
on the actual link. Empty links cannot satisfy the premises.
See Alexander pp. 6--8 and M76 derivation 248c. -/
theorem exists_both_link_signs_of_surface_accumulation
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hpos : (0 : E) ∈ closure (K.space ∩ {x | 0 < L x}))
    (hneg : (0 : E) ∈ closure (K.space ∩ {x | L x < 0})) :
    (∃ y ∈ (K.link 0).space, 0 < L y) ∧
      ∃ y ∈ (K.link 0).space, L y < 0 := by
  refine ⟨K.exists_positive_link_point_of_surface_accumulation hK hzero L hpos, ?_⟩
  have hneg' : (0 : E) ∈ closure (K.space ∩ {x | 0 < (-L) x}) := by
    simpa only [LinearMap.neg_apply, neg_pos] using hneg
  simpa only [LinearMap.neg_apply, neg_pos] using
    K.exists_positive_link_point_of_surface_accumulation hK hzero (-L) hneg'

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.LocalCrossingLink
section
set_option maxHeartbeats 1200000
/-!
# Link sections and signed approaches from actual local crossing coordinates

The inverse PL chart constructs both initial axis segments. The actual
ambient half-boxes provide points of both strict height signs on the
same source sheet. See Dehn039, section 9, and signed-tube Step A.5.
-/

set_option autoImplicit false

open Set Metric Geometry Topology Filter unitInterval
open scoped Topology

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- A whole local axis in an actual PL crossing chart has exactly two
points on the complete simplicial link. -/
theorem link_zero_ncard_of_crossing_chart (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hzero : (0 : V3) ∈ K.vertices) (ell : V3 →ₗ[ℝ] ℝ)
    (H : OpenPartialHomeomorph V3 C3) (hsource : (0 : V3) ∈ H.source)
    (hcenter : H 0 = 0) (hinverse : LocallyPiecewiseAffineOn H.symm H.target)
    (hsection : ∀ x ∈ H.source, x ∈ K.space ∩ {z | ell z = 0} ↔
      (H x).1.1 = 0 ∧ (H x).2 = 0) :
    ((K.link 0).space ∩ {x | ell x = 0}).ncard = 2 := by
  have htarget : (0 : C3) ∈ H.target := hcenter ▸ H.map_source hsource
  have hinvzero : H.symm 0 = 0 := by
    rw [← hcenter]
    exact H.left_inv hsource
  obtain ⟨N, hN, hzeroN, hNH, hNaff⟩ := hinverse 0 htarget
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hzeroN
  let d := r / 2
  have hd : 0 < d := half_pos hr
  have hdr : d < r := half_lt_self hr
  let axis : ℝ →L[ℝ] C3 :=
    { toLinearMap :=
        { toFun := fun z => ((0, z), 0)
          map_add' := by intros; ext <;> simp
          map_smul' := by intros; ext <;> simp }
      cont := by fun_prop }
  have hnorm (z : ℝ) : ‖axis z‖ = |z| := by
    simp [axis, Prod.norm_def, Real.norm_eq_abs]
  have small (k : ℝ) (hk : |k| = d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      axis (k * u) ∈ N.space := by
    apply interior_subset (hball ?_)
    rw [mem_ball, dist_zero_right, hnorm, abs_mul, hk, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right hd.le hu.2).trans_lt hdr
  have initial (k : ℝ) (hk : |k| = d) :
      ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ v : V3, v ≠ 0 ∧
        ∀ u ∈ Icc (0 : ℝ) 1,
          u • v ∈ H.source ∧ H (u • v) = axis (k * δ * u) := by
    let a : ℝ →ᴬ[ℝ] C3 :=
      axis.toContinuousAffineMap.comp (k • ContinuousAffineMap.id ℝ ℝ)
    have ha : MapsTo a (Icc (0 : ℝ) 1) N.space := fun _ hu => small k hk hu
    obtain ⟨δ, hδ, A, hA⟩ :=
      (hNaff.finitePiecewiseAffineOn hN).exists_initial_affine_segment a ha
    have hA0 : A 0 = 0 := by
      have h := hA ⟨le_rfl, hδ.1.le⟩
      change H.symm (axis (k * 0)) = A 0 at h
      rw [mul_zero, map_zero, hinvzero] at h
      exact h.symm
    have hlin (u : ℝ) : A u = u • A 1 := by
      have h := A.toAffineMap.apply_lineMap (0 : ℝ) 1 u
      change A (AffineMap.lineMap 0 1 u) = AffineMap.lineMap (A 0) (A 1) u at h
      simpa [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_module', hA0] using h
    let v := δ • A 1
    have hmap (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        u • v ∈ H.source ∧ H (u • v) = axis (k * δ * u) := by
      have hdu : δ * u ∈ Icc (0 : ℝ) δ :=
        ⟨mul_nonneg hδ.1.le hu.1, mul_le_of_le_one_right hδ.1.le hu.2⟩
      have hdu1 : δ * u ∈ Icc (0 : ℝ) 1 := ⟨hdu.1, hdu.2.trans hδ.2⟩
      have hval : H.symm (axis (k * δ * u)) = u • v := by
        have h := (hA hdu).trans (hlin (δ * u))
        change H.symm (axis (k * (δ * u))) = (δ * u) • A 1 at h
        simpa only [v, smul_smul, mul_assoc, mul_comm δ u] using h
      have hpoint : axis (k * δ * u) ∈ H.target := by
        apply hNH
        simpa only [mul_assoc] using small k hk hdu1
      exact ⟨hval ▸ H.map_target hpoint, by rw [← hval]; exact H.right_inv hpoint⟩
    have hv : v ≠ 0 := by
      intro hv0
      have h := (hmap 1 (by simp)).2
      rw [one_smul, hv0, hcenter, mul_one] at h
      have hkδ : k * δ = 0 := (congrArg (fun x : C3 => x.1.2) h).symm
      have hk0 : k ≠ 0 := by
        intro hk0
        have hd0 : d = 0 := by simpa only [hk0, abs_zero] using hk.symm
        exact hd.ne' hd0
      exact (mul_ne_zero hk0 hδ.1.ne') hkδ
    exact ⟨δ, hδ, v, hv, hmap⟩
  obtain ⟨a, ha, u, hu, hplus⟩ := initial d (abs_of_pos hd)
  obtain ⟨b, hb, v, hv, hminus⟩ := initial (-d) (by rw [abs_neg, abs_of_pos hd])
  have hda : 0 < d * a := mul_pos hd ha.1
  have hdb : 0 < d * b := mul_pos hd hb.1
  have radial (w : V3) {x : V3} (hx : x ∈ segment ℝ 0 w) :
      ∃ u ∈ Icc (0 : ℝ) 1, u • w = x := by
    obtain ⟨u, hu, hux⟩ := (segment_eq_image_lineMap ℝ (0 : V3) w).subset hx
    exact ⟨u, hu, by simpa [AffineMap.lineMap_apply_module] using hux⟩
  have hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0} := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := radial u hx.1
    obtain ⟨j, hj, hjx⟩ := radial v hx.2
    have heq : H (i • u) = H (j • v) := congrArg H (hix.trans hjx.symm)
    rw [(hplus i hi).2, (hminus j hj).2] at heq
    have hcoeff : d * a * i = -d * b * j := congrArg (fun z : C3 => z.1.2) heq
    have hprod : d * a * i = 0 := by
      apply le_antisymm
      · rw [hcoeff]
        simp only [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hdb.le hj.1)
      · exact mul_nonneg hda.le hi.1
    have hi0 := (mul_eq_zero.mp hprod).resolve_left hda.ne'
    exact hix.symm.trans (by rw [hi0, zero_smul])
  let O : Set C3 := {x | -(d * b) < x.1.2 ∧ x.1.2 < d * a}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const)
  have hzeroO : H 0 ∈ O := by
    rw [hcenter]
    exact ⟨neg_neg_of_pos hdb, hda⟩
  have hlocal : ∀ᶠ x in 𝓝 (0 : V3), x ∈ K.space ∩ {z | ell z = 0} ↔
      x ∈ segment ℝ 0 u ∪ segment ℝ 0 v := by
    filter_upwards [(H.isOpen_inter_preimage hO).mem_nhds ⟨hsource, hzeroO⟩] with x hx
    constructor
    · intro hsectionx
      have haxes := (hsection x hx.1).mp hsectionx
      have hxaxis : H x = axis (H x).1.2 := Prod.ext (Prod.ext haxes.1 rfl) haxes.2
      by_cases hn : 0 ≤ (H x).1.2
      · let t := (H x).1.2 / (d * a)
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hn hda.le, (div_le_one hda).mpr hx.2.2.le⟩
        have htx : t • u = x := H.injOn (hplus t ht).1 hx.1 (by
          rw [(hplus t ht).2, hxaxis]
          dsimp only [t]
          rw [mul_div_cancel₀ _ hda.ne'])
        exact Or.inl (htx ▸ (convex_segment (0 : V3) u).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u) ht)
      · have hn' : (H x).1.2 ≤ 0 := le_of_not_ge hn
        let t := -(H x).1.2 / (d * b)
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (neg_nonneg.mpr hn') hdb.le,
            (div_le_one hdb).mpr (by linarith [hx.2.1])⟩
        have htx : t • v = x := H.injOn (hminus t ht).1 hx.1 (by
          rw [(hminus t ht).2, hxaxis]
          dsimp only [t]
          rw [neg_mul, neg_mul, mul_div_cancel₀ _ hdb.ne', neg_neg])
        exact Or.inr (htx ▸ (convex_segment (0 : V3) v).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 v) (right_mem_segment ℝ 0 v) ht)
    · intro hsegment
      apply (hsection x hx.1).mpr
      rcases hsegment with hxu | hxv
      · obtain ⟨i, hi, rfl⟩ := radial u hxu
        rw [(hplus i hi).2]
        exact ⟨rfl, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := radial v hxv
        rw [(hminus i hi).2]
        exact ⟨rfl, rfl⟩
  exact K.ncard_link_zero_of_local_segments hK hzero ell hu hv hinter hlocal

/-- An actual transverse sheet approaches the crossing from both strict
height signs, including when the chart reverses those signs. -/
theorem signed_approach_of_crossing_chart (K : SimplicialComplex ℝ V3) (ell : V3 →L[ℝ] ℝ)
    (w : V3) (hw : ell w = 1) (H : OpenPartialHomeomorph V3 C3)
    (hsource : (0 : V3) ∈ H.source) (hcenter : H 0 = 0)
    (hflat : ∀ x ∈ H.source, ell x = 0 ↔ (H x).2 = 0)
    (hsheet : ∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) :
    (0 : V3) ∈ closure (K.space ∩ {x | 0 < ell x}) ∧
      (0 : V3) ∈ closure (K.space ∩ {x | ell x < 0}) := by
  have htarget : (0 : C3) ∈ H.target := hcenter ▸ H.map_source hsource
  have hinvzero : H.symm 0 = 0 := by
    rw [← hcenter]
    exact H.left_inv hsource
  have positive (L : V3 →L[ℝ] ℝ) (w : V3) (hw : L w = 1)
      (hflat : ∀ x ∈ H.source, L x = 0 ↔ (H x).2 = 0) :
      (0 : V3) ∈ closure (K.space ∩ {x | 0 < L x}) := by
    apply _root_.mem_closure_iff.mpr
    intro N hN hzeroN
    have hN' := H.symm.isOpen_inter_preimage hN
    have hzeroN' : (0 : C3) ∈ H.target ∩ H.symm ⁻¹' N := by
      refine ⟨htarget, ?_⟩
      change H.symm 0 ∈ N
      rw [hinvzero]
      exact hzeroN
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hN' 0 hzeroN'
    let I₀ := Ioo (-r) r
    let P := (I₀ ×ˢ I₀) ×ˢ I₀
    have hPopen : IsOpen P := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
    have hzeroP : (0 : C3) ∈ P := by
      have hz : (0 : ℝ) ∈ I₀ := ⟨neg_neg_of_pos hr, hr⟩
      exact ⟨⟨hz, hz⟩, hz⟩
    have hP (z : C3) (hz : z ∈ P) : z ∈ H.target ∩ H.symm ⁻¹' N := by
      apply hball
      rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs, max_lt_iff, abs_lt]
      exact hz
    have hpre : H.source ∩ H ⁻¹' P ∈ 𝓝 (0 : V3) := by
      apply (H.isOpen_inter_preimage hPopen).mem_nhds
      refine ⟨hsource, ?_⟩
      change H 0 ∈ P
      rw [hcenter]
      exact hzeroP
    obtain ⟨a, ha, haw⟩ := Set.exists_pos_smul_mem_of_mem_nhds hpre w
    have hawpos : 0 < L (a • w) := by rw [map_smul, hw, smul_eq_mul, mul_one]; exact ha.1
    let f : C3 → ℝ := L ∘ H.symm
    have hf : ContinuousOn f P :=
      L.continuous.comp_continuousOn (H.continuousOn_symm.mono fun z hz => (hP z hz).1)
    have hfv : 0 < f (H (a • w)) := by
      change 0 < L (H.symm (H (a • w)))
      rw [H.left_inv haw.1]
      exact hawpos
    have hnz : (H (a • w)).2 ≠ 0 := fun h =>
      hawpos.ne' ((hflat _ haw.1).mpr h)
    have nonzero (z : C3) (hz : z ∈ P) (hz0 : z.2 ≠ 0) : f z ≠ 0 := by
      intro heq
      have h := (hflat _ (H.map_target (hP z hz).1)).mp heq
      rw [H.right_inv (hP z hz).1] at h
      exact hz0 h
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · let z : C3 := ((0, 0), -(r / 2))
      have hz : z ∈ (I₀ ×ˢ I₀) ×ˢ Ioo (-r) 0 := by
        dsimp only [z, I₀]
        exact ⟨hzeroP.1, ⟨by linarith, by linarith⟩⟩
      have hsub : (I₀ ×ˢ I₀) ×ˢ Ioo (-r) 0 ⊆ P :=
        fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hr⟩
      have hzpos : 0 < f z :=
        ((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).lt_of_ne
          (hf.mono hsub) (fun z hz => nonzero z (hsub hz) hz.2.2.ne)
          ⟨H (a • w), ⟨haw.2.1, haw.2.2.1, hneg⟩, hfv⟩ hz
      refine ⟨H.symm z, (hP z (hsub hz)).2, ?_, hzpos⟩
      apply (hsheet _ (H.map_target (hP z (hsub hz)).1)).mpr
      rw [H.right_inv (hP z (hsub hz)).1]
    · let z : C3 := ((0, 0), r / 2)
      have hz : z ∈ (I₀ ×ˢ I₀) ×ˢ Ioo 0 r := by
        dsimp only [z, I₀]
        exact ⟨hzeroP.1, ⟨half_pos hr, half_lt_self hr⟩⟩
      have hsub : (I₀ ×ˢ I₀) ×ˢ Ioo 0 r ⊆ P :=
        fun z hz => ⟨hz.1, (neg_neg_of_pos hr).trans hz.2.1, hz.2.2⟩
      have hzpos : 0 < f z :=
        ((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).lt_of_ne
          (hf.mono hsub) (fun z hz => nonzero z (hsub hz) hz.2.1.ne')
          ⟨H (a • w), ⟨haw.2.1, hpos, haw.2.2.2⟩, hfv⟩ hz
      refine ⟨H.symm z, (hP z (hsub hz)).2, ?_, hzpos⟩
      apply (hsheet _ (H.map_target (hP z (hsub hz)).1)).mpr
      rw [H.right_inv (hP z (hsub hz)).1]
  have hpos := positive ell w hw hflat
  have hneg := positive (-ell) (-w)
    (by simp only [neg_apply, map_neg, neg_neg, hw])
    (fun x hx => by simpa only [neg_apply, neg_eq_zero] using hflat x hx)
  exact ⟨hpos, by simpa only [neg_apply, neg_pos] using hneg⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalGeneralPositionLinks
section
set_option maxHeartbeats 1200000
/-!
# Protected old links from one fixed original general-position history

Use the already constructed initial disk and exact finite exceptional
relation throughout the local operation. The complete off-exception
crossing charts and their actual link sections come from that same
history. See Dehn039, section 9, and signed-tube Step A.5.
-/

set_option autoImplicit false

open Set Metric Geometry Topology Filter unitInterval
open scoped Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The protected-link operation for the same constructed initial disk. -/
theorem OriginalGeneralPositionData.exists_protected_link_sections_with_closed_support
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (_hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
  ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
    step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)) →
    ∀ U : Set s.Carrier, IsOpen U →
      step.projection (step.inclusion (data.initial.map a)) ∈ U →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
        (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
        (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
        data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
        step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
        Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
        Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
          (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ y ∈ Q.source,
          y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
            (c (Q y)).2 = 0) ∧
        J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
        0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
        closedBall (0 : V3) ρ ⊆ interior J.space ∧
        P.space = (w.right.trans Q) ''
          (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
        P₀.space = P.space \ ball (0 : V3) ρ ∧
        R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧ K.space = P.space ∧
        K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
        (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
        (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
          (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          ∃ T : OpenPartialHomeomorph V3 C3,
            (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
              (T z).1.1 = 0) ∧
            ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
          v ∈ closure (K.space ∩ {z | (c z).2 < 0})) ∧
        (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
          ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
          (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
          ∃ z ∈ (K.link v).space, (c z).2 < 0) ∧
        (∀ v ∈ K.vertices, v ∈ interior J.space →
          ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
            T.HasSimplicialEdges ∧ T.boundary ℝ = (K.link v).space) ∧
        L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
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
          ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : StageMarkedDisk t R Fmark base Jgroup),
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
            (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
            HEq new.basepath data.initial.basepath ∧
            (∀ x : Rim, new.map x = data.initial.map x) ∧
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
  let initial := data.initial
  let E := data.exceptional
  have hE := data.exceptional_finite
  have hcross := data.crossings
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' E
  have hbad : bad.Finite := hE.image _
  intro a b hab haint hpair U hU haU
  let W := U \ (bad \ {lower a})
  have hW : IsOpen W := hU.sdiff (hbad.subset sdiff_subset).isClosed
  have haW : lower a ∈ W := ⟨haU, fun h => h.2 rfl⟩
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQW, hQw, hQPL, hbranches, hplane,
    hJ, _hcv, hJQ, hzeroJ, hρ, hball, hclosed, _hP, _hP₀, hPs, hP₀s,
    _hbB, _hzeroP, _hq, hqi, hqint, hR₀, hR₀J, hKR, hKs, hqK,
    hK₀K, hK₀s, hL, hLs, hlinks, hwhole, hδ, hmargin, hmotions⟩ :=
    step.exists_original_protected_branch_operation_with_closed_support
      he hF initial a b hab haint hpair hW haW
  have hK : K.faces.Finite := hR₀.subset hKR
  have old_chart (v : V3) (hvP₀ : v ∈ P₀.space) (hvJ : v ∈ interior J.space)
      (hvzero : (c v).2 = 0) :
      ∃ T : OpenPartialHomeomorph V3 C3,
        (0 : V3) ∈ T.source ∧ T 0 = 0 ∧ LocallyPiecewiseAffineOn T.symm T.target ∧
        (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔ (T z).1.1 = 0) ∧
        ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0 := by
    have hvP : v ∈ P.space := (hP₀s.subset hvP₀).1
    have hv0 : v ≠ 0 := by
      intro heq
      exact (hP₀s.subset hvP₀).2 (heq.symm ▸ mem_ball_self hρ)
    let y := Q.symm v
    have hyQ : y ∈ Q.source := Q.map_target (hJQ (interior_subset hvJ))
    have hQy : Q y = v := Q.right_inv (hJQ (interior_subset hvJ))
    obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (hPs.subset hvP).1
    have hyr : p xr = y := by
      have hxrQ : w.right xr ∈ Q.source := hxr.2
      rw [congrFun w.right_eq xr] at hxrQ
      apply Q.injOn hxrQ hyQ
      change Q (w.right xr) = v at hrv
      rw [congrFun w.right_eq xr] at hrv
      exact hrv.trans hQy.symm
    have hleft : y ∈ p '' (initial.map '' D ∩ w.left.source) :=
      (hplane y hyQ).mpr (by rw [hQy]; exact hvzero)
    obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hleft
    let al : D := ⟨ul, hul⟩
    let ar : D := ⟨ur, hur⟩
    have hlar : al ≠ ar := by
      intro heq
      have he : xl = xr :=
        hlu.symm.trans ((congrArg initial.map (congrArg Subtype.val heq)).trans hru)
      exact w.disjoint.ne_of_mem hxl hxr.1 he
    have hlower : lower al = y := (congrArg p hlu).trans hly
    have hupper : lower ar = y := (congrArg p hru).trans hyr
    have hnotE : ((al : V2), (ar : V2)) ∉ E := by
      intro hmem
      have hybad : y ∈ bad := ⟨((al : V2), (ar : V2)), hmem, hlower⟩
      have hyW := (hQW hyQ).1
      have hycenter : y = lower a := by
        by_contra hn
        exact hyW.2 ⟨hybad, hn⟩
      exact hv0 (hQy.symm.trans ((congrArg Q hycenter).trans hQzero))
    obtain ⟨a', b', w', c', T, horder, ha', hb', hyT, _hTinside, hTzero,
      hTPL, _hTbranches, _hTwhole, hTleft, hTright⟩ :=
      hcross al ar hlar (hlower.trans hupper.symm) hnotE Q.source Q.open_source
        (by change lower al ∈ Q.source; rw [hlower]; exact hyQ)
    have hyT' : y ∈ T.source := by
      change lower al ∈ T.source at hyT
      exact hlower ▸ hyT
    have hTy : T y = 0 := by
      change T (lower al) = 0 at hTzero
      simpa only [hlower] using hTzero
    obtain ⟨left, right, coord, hleftpoint, hrightpoint, hleq, hreq,
      hleftplane, hrightplane⟩ :
        ∃ (left right : OpenPartialHomeomorph t.Carrier s.Carrier)
          (coord : V3 ≃L[ℝ] C3),
          xl ∈ left.source ∧ xr ∈ right.source ∧
          (left : t.Carrier → s.Carrier) = p ∧
          (right : t.Carrier → s.Carrier) = p ∧
          (∀ x ∈ T.source, x ∈ p '' (initial.map '' D ∩ left.source) ↔
            (coord (T x)).2 = 0) ∧
          ∀ x ∈ T.source, x ∈ p '' (initial.map '' D ∩ right.source) ↔
            (coord (T x)).1.1 = 0 := by
      rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w'.left, w'.right, c', hlu ▸ ha', hru ▸ hb',
          w'.left_eq, w'.right_eq, hTleft, hTright⟩
      · let perm : C3 ≃ₗ[ℝ] C3 :=
          { toFun := fun z => ((z.2, z.1.2), z.1.1)
            invFun := fun z => ((z.2, z.1.2), z.1.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ⟨w'.right, w'.left, c'.trans perm.toContinuousLinearEquiv,
          hlu ▸ hb', hru ▸ ha', w'.right_eq, w'.left_eq, hTright, hTleft⟩
    let V := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
      (w.right.target ∩ w.right.symm ⁻¹' right.source)
    have hV : IsOpen V := (w.left.symm.isOpen_inter_preimage left.open_source).inter
      (w.right.symm.isOpen_inter_preimage right.open_source)
    have hyV : y ∈ V := by
      have hly' : w.left xl = y := by rw [congrFun w.left_eq xl]; exact hly
      have hry' : w.right xr = y := by rw [congrFun w.right_eq xr]; exact hyr
      refine ⟨⟨hly' ▸ w.left.map_source hxl, ?_⟩,
        ⟨hry' ▸ w.right.map_source hxr.1, ?_⟩⟩
      · change w.left.symm y ∈ left.source
        rw [← hly', w.left.left_inv hxl]
        exact hleftpoint
      · change w.right.symm y ∈ right.source
        rw [← hry', w.right.left_inv hxr.1]
        exact hrightpoint
    have same_image (A B : OpenPartialHomeomorph t.Carrier s.Carrier)
        (hA : (A : t.Carrier → s.Carrier) = p)
        (hB : (B : t.Carrier → s.Carrier) = p) (x : s.Carrier)
        (hx : x ∈ A.target ∩ A.symm ⁻¹' B.source) :
        (x ∈ p '' (initial.map '' D ∩ A.source) ↔
          x ∈ p '' (initial.map '' D ∩ B.source)) := by
      have hp : p (A.symm x) = x := by rw [← hA]; exact A.right_inv hx.1
      have hAx := A.map_target hx.1
      constructor
      · rintro ⟨u, ⟨hu, huA⟩, hux⟩
        have heu : u = A.symm x := A.injOn huA hAx (by rw [hA]; exact hux.trans hp.symm)
        exact ⟨u, ⟨hu, heu.symm ▸ hx.2⟩, hux⟩
      · rintro ⟨u, ⟨hu, huB⟩, hux⟩
        have heu : u = A.symm x := B.injOn huB hx.2 (by rw [hB]; exact hux.trans hp.symm)
        exact ⟨u, ⟨hu, heu.symm ▸ hAx⟩, hux⟩
    obtain ⟨i, hyi⟩ := s.cover y
    let A := (s.charts i).symm.trans Q
    let B := (s.charts i).symm.trans T
    let F := A.symm.trans B
    have hF : F ∈ piecewiseAffineGroupoid V3 :=
      (piecewiseAffineGroupoid V3).trans ((piecewiseAffineGroupoid V3).symm (hQPL i)) (hTPL i)
    have hviA : v ∈ A.target := ⟨hJQ (interior_subset hvJ), hyi⟩
    have hviB : A.symm v ∈ B.source := by
      refine ⟨(s.charts i).map_source hyi, ?_⟩
      change (s.charts i).symm ((s.charts i) y) ∈ T.source
      rw [(s.charts i).left_inv hyi]
      exact hyT'
    have hvF : v ∈ F.source := ⟨hviA, hviB⟩
    have hFvalue (z : V3) (hz : z ∈ F.source) : F z = T (Q.symm z) := by
      change T ((s.charts i).symm ((s.charts i) (Q.symm z))) = T (Q.symm z)
      rw [(s.charts i).left_inv hz.1.2]
    let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
    have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
    have hshiftinv : shift.symm 0 = v := by rw [← hshift, shift.symm_apply_apply]
    let Dcoord := coord.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
    let H₀ := shift.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (F.trans Dcoord.toHomeomorph.toOpenPartialHomeomorph)
    let O := shift '' (interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' V))
    have hO : IsOpen O := shift.toHomeomorph.isOpenMap _
      (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hV))
    let H := H₀.restrOpen O hO
    have hzeroH : (0 : V3) ∈ H.source := by
      refine ⟨⟨mem_univ _, ?_, mem_univ _⟩, ?_⟩
      · change shift.symm 0 ∈ F.source
        rw [hshiftinv]
        exact hvF
      · exact ⟨v, ⟨hvJ, hJQ (interior_subset hvJ), hyV⟩, hshift⟩
    have hHcenter : H 0 = 0 := by
      change Dcoord (F (shift.symm 0)) = 0
      rw [hshiftinv, hFvalue v hvF, hTy]
      exact map_zero coord
    have hHinv : LocallyPiecewiseAffineOn H.symm H.target := by
      have hfirst := hF.2.comp
        (locallyPiecewiseAffineOn_affine Dcoord.symm.toContinuousAffineMap isOpen_univ)
      have hsecond := (locallyPiecewiseAffineOn_affine
        shift.toContinuousAffineMap isOpen_univ).comp hfirst
      apply hsecond.mono H.open_target
      intro z hz
      exact ⟨⟨mem_univ _, hz.1.1.2⟩, mem_univ _⟩
    have hshiftK := K.affineOnFaces_affine shift.toContinuousAffineMap
    let Kshift := hshiftK.embeddedImage shift.injective.injOn
    have hKshifts : Kshift.space = shift '' K.space :=
      hshiftK.embeddedImage_space shift.injective.injOn
    let height : V3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
    have hheight (z : V3) : height (shift z) = (c z).2 := by
      change (c (-v + z)).2 = (c z).2
      rw [map_add, map_neg]
      change -(c v).2 + (c z).2 = (c z).2
      rw [hvzero, neg_zero, zero_add]
    have hparts (z : V3) (hz : z ∈ H.source) :
        (z ∈ Kshift.space ↔ (H z).1.1 = 0) ∧
          (height z = 0 ↔ (H z).2 = 0) := by
      let x := shift.symm z
      let y' := Q.symm x
      have hxF : x ∈ F.source := hz.1.2.1
      have hxJ : x ∈ interior J.space := by
        obtain ⟨a, ha, haz⟩ := hz.2
        change shift.symm z ∈ interior J.space
        rw [← haz, shift.symm_apply_apply]
        exact ha.1
      have hy'V : y' ∈ V := by
        obtain ⟨a, ha, haz⟩ := hz.2
        change Q.symm (shift.symm z) ∈ V
        rw [← haz, shift.symm_apply_apply]
        exact ha.2.2
      have hy'Q : y' ∈ Q.source := Q.map_target (hJQ (interior_subset hxJ))
      have hy'T : y' ∈ T.source := by
        have h := hxF.2.2
        change (s.charts i).symm ((s.charts i) y') ∈ T.source at h
        rwa [(s.charts i).left_inv hxF.1.2] at h
      have hQy' : Q y' = x := Q.right_inv (hJQ (interior_subset hxJ))
      have hrightimage : x ∈ K.space ↔
          y' ∈ p '' (initial.map '' D ∩ w.right.source) := by
        rw [hKs, hPs]
        constructor
        · rintro ⟨⟨u, ⟨hu, huT⟩, hux⟩, _⟩
          refine ⟨u, ⟨hu, huT.1⟩, ?_⟩
          have huQ : w.right u ∈ Q.source := huT.2
          rw [congrFun w.right_eq u] at huQ
          apply Q.injOn huQ hy'Q
          change Q (w.right u) = x at hux
          rw [congrFun w.right_eq u] at hux
          exact hux.trans hQy'.symm
        · rintro ⟨u, ⟨hu, huw⟩, huy⟩
          refine ⟨⟨u, ⟨hu, huw, ?_⟩, ?_⟩, interior_subset hxJ⟩
          · change w.right u ∈ Q.source
            rw [congrFun w.right_eq u]
            change p u ∈ Q.source
            rw [huy]
            exact hy'Q
          · change Q (w.right u) = x
            rw [congrFun w.right_eq u]
            change Q (p u) = x
            rw [huy, hQy']
      have hzeroimage : (c x).2 = 0 ↔
          y' ∈ p '' (initial.map '' D ∩ w.left.source) := by
        simpa only [hQy'] using (hplane y' hy'Q).symm
      have hback : z ∈ Kshift.space ↔ x ∈ K.space := by
        rw [hKshifts]
        constructor
        · rintro ⟨u, hu, huz⟩
          change shift.symm z ∈ K.space
          rwa [← huz, shift.symm_apply_apply]
        · intro h
          exact ⟨x, h, shift.apply_symm_apply z⟩
      have hheightback : height z = (c x).2 := by
        have hh := hheight x
        change height (shift (shift.symm z)) = (c x).2 at hh
        simpa only [shift.apply_symm_apply] using hh
      have hHval : H z = coord (T y') := by
        change Dcoord (F x) = coord (T y')
        rw [hFvalue x hxF]
        rfl
      constructor
      · rw [hback, hrightimage, same_image w.right right w.right_eq hreq y' hy'V.2,
          hrightplane y' hy'T, hHval]
      · rw [hheightback, hzeroimage, same_image w.left left w.left_eq hleq y' hy'V.1,
          hleftplane y' hy'T, hHval]
    refine ⟨H, hzeroH, hHcenter, hHinv, ?_, fun z hz => (hparts z hz).2⟩
    intro z hz
    change z ∈ shift '' K.space ↔ (H z).1.1 = 0
    rw [← hKshifts]
    exact (hparts z hz).1
  have happroach (v : V3) (hvP₀ : v ∈ P₀.space) (hvJ : v ∈ interior J.space)
      (hvzero : (c v).2 = 0) :
      v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
      v ∈ closure (K.space ∩ {z | (c z).2 < 0}) := by
    obtain ⟨H, hzeroH, hHcenter, _hHinv, hsheet, hflat⟩ := old_chart v hvP₀ hvJ hvzero
    let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
    have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
    have hshiftK := K.affineOnFaces_affine shift.toContinuousAffineMap
    let Kshift := hshiftK.embeddedImage shift.injective.injOn
    have hKshifts : Kshift.space = shift '' K.space :=
      hshiftK.embeddedImage_space shift.injective.injOn
    let height : V3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
    have hheight (z : V3) : height (shift z) = (c z).2 := by
      change (c (-v + z)).2 = (c z).2
      rw [map_add, map_neg]
      change -(c v).2 + (c z).2 = (c z).2
      rw [hvzero, neg_zero, zero_add]
    have hsigns := signed_approach_of_crossing_chart Kshift height
      (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
      H hzeroH hHcenter hflat (fun z hz => by rw [hKshifts]; exact hsheet z hz)
    have pull (test : ℝ → Prop)
        (hcl : (0 : V3) ∈ closure (Kshift.space ∩ {x | test (height x)})) :
        v ∈ closure (K.space ∩ {x | test ((c x).2)}) := by
      apply _root_.mem_closure_iff.mpr
      intro O hO hvO
      obtain ⟨z, hzO, hzK, hzt⟩ := _root_.mem_closure_iff.mp hcl (shift '' O)
        (shift.toHomeomorph.isOpenMap _ hO) ⟨v, hvO, hshift⟩
      obtain ⟨x, hxO, rfl⟩ := hzO
      have hxK : x ∈ K.space := shift.injective.mem_set_image.mp (hKshifts.subset hzK)
      have hxTest : test ((c x).2) := by
        rw [← hheight x]
        exact hzt
      exact ⟨x, hxO, hxK, hxTest⟩
    exact ⟨pull (fun x => 0 < x) hsigns.1, pull (fun x => x < 0) hsigns.2⟩
  have hcount (v : V3) (hv : v ∈ K₀.vertices) (hvJ : v ∈ interior J.space)
      (hvzero : (c v).2 = 0) :
      ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
      (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
      ∃ z ∈ (K.link v).space, (c z).2 < 0 := by
    have hvK : v ∈ K.vertices := hK₀K hv
    have hvP₀ : v ∈ P₀.space := hK₀s.subset (K₀.vertices_subset_space hv)
    obtain ⟨H, hzeroH, hHcenter, hHinv, hsheet, hflat⟩ := old_chart v hvP₀ hvJ hvzero
    let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
    have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
    have hshiftK := K.affineOnFaces_affine shift.toContinuousAffineMap
    let Kshift := hshiftK.embeddedImage shift.injective.injOn
    have hKshift : Kshift.faces.Finite := hshiftK.embeddedImage_finite shift.injective.injOn hK
    have hKshifts : Kshift.space = shift '' K.space :=
      hshiftK.embeddedImage_space shift.injective.injOn
    have hzeroKshift : (0 : V3) ∈ Kshift.vertices := by
      rw [hshiftK.embeddedImage_vertices shift.injective.injOn]
      exact ⟨v, hvK, hshift⟩
    let height : V3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
    have hheight (z : V3) : height (shift z) = (c z).2 := by
      change (c (-v + z)).2 = (c z).2
      rw [map_add, map_neg]
      change -(c v).2 + (c z).2 = (c z).2
      rw [hvzero, neg_zero, zero_add]
    have hparts (z : V3) (hz : z ∈ H.source) :
        (z ∈ Kshift.space ↔ (H z).1.1 = 0) ∧ (height z = 0 ↔ (H z).2 = 0) := by
      refine ⟨?_, hflat z hz⟩
      rw [hKshifts]
      exact hsheet z hz
    have hzeroCount := link_zero_ncard_of_crossing_chart Kshift hKshift hzeroKshift
      height.toLinearMap
      H hzeroH hHcenter hHinv (fun z hz => and_congr (hparts z hz).1 (hparts z hz).2)
    have hsurface := signed_approach_of_crossing_chart Kshift height
      (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
      H hzeroH hHcenter (fun z hz => (hparts z hz).2) (fun z hz => (hparts z hz).1)
    have hsigns := Kshift.exists_both_link_signs_of_surface_accumulation
      hKshift hzeroKshift height.toLinearMap hsurface.1 hsurface.2
    have hlink : (Kshift.link 0).space = shift '' (K.link v).space := by
      have h := hshiftK.embeddedImage_link_space shift.injective.injOn hvK
      change (Kshift.link (shift v)).space = shift '' (K.link v).space at h
      simpa only [hshift] using h
    have hzeros : shift '' ((K.link v).space ∩ {z | (c z).2 = 0}) =
        (Kshift.link 0).space ∩ {z | height z = 0} := by
      rw [hlink]
      ext x
      constructor
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact ⟨mem_image_of_mem shift hz, (hheight z).trans hz0⟩
      · rintro ⟨⟨z, hz, rfl⟩, hz0⟩
        exact ⟨z, ⟨hz, (hheight z).symm.trans hz0⟩, rfl⟩
    change ((Kshift.link 0).space ∩ {z | height z = 0}).ncard = 2 at hzeroCount
    rw [← hzeros, shift.injective.injOn.ncard_image] at hzeroCount
    obtain ⟨⟨u, hu, hupos⟩, v', hv', hvneg⟩ := hsigns
    obtain ⟨u', hu', rfl⟩ := hlink.subset hu
    obtain ⟨v'', hv'', rfl⟩ := hlink.subset hv'
    exact ⟨hzeroCount, ⟨u', hu', by
      calc
        0 < height (shift u') := hupos
        _ = (c u').2 := hheight u'⟩,
      v'', hv'', by
        calc
          (c v'').2 = height (shift v'') := (hheight v'').symm
          _ < 0 := hvneg⟩
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, fun x hx => ⟨(hQW hx).1.1, (hQW hx).2⟩,
    hQw, hQPL, hbranches, hplane, hJ, hJQ, hzeroJ, hρ, hball, hclosed, hPs, hP₀s, hR₀, hR₀J,
    hKR, hKs, hqK, hqi.mono hKs.subset, hK₀K, hK₀s, hqint, hwhole,
    old_chart, happroach, hcount, hlinks,
    hL, hLs, hδ, hmargin, hmotions⟩


theorem OriginalGeneralPositionData.exists_protected_link_sections
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (_hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
  ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
    step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)) →
    ∀ U : Set s.Carrier, IsOpen U →
      step.projection (step.inclusion (data.initial.map a)) ∈ U →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
        (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
        (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
        data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
        step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
        Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
        Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
          (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ y ∈ Q.source,
          y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
            (c (Q y)).2 = 0) ∧
        J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
        0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
        P.space = (w.right.trans Q) ''
          (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
        P₀.space = P.space \ ball (0 : V3) ρ ∧
        R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧ K.space = P.space ∧
        K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
        (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
        (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
          (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          ∃ T : OpenPartialHomeomorph V3 C3,
            (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
              (T z).1.1 = 0) ∧
            ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
          v ∈ closure (K.space ∩ {z | (c z).2 < 0})) ∧
        (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
          ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
          (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
          ∃ z ∈ (K.link v).space, (c z).2 < 0) ∧
        (∀ v ∈ K.vertices, v ∈ interior J.space →
          ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
            T.HasSimplicialEdges ∧ T.boundary ℝ = (K.link v).space) ∧
        L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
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
          ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : StageMarkedDisk t R Fmark base Jgroup),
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
            (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
            HEq new.basepath data.initial.basepath ∧
            (∀ x : Rim, new.map x = data.initial.map x) ∧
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
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, h⟩ :=
    data.exists_protected_link_sections_with_closed_support he hF _hopen
      a b hab haint hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, ?_⟩
  rcases h with ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, _hclosed, hrest⟩
  exact ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hrest⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalGeneralPositionCrossings
section
set_option maxHeartbeats 1200000
/-!
# Protected crossing charts from one fixed original face history

The actual motion and old link sections refer to the same previously
constructed initial marked disk. See Dehn039, section 9, and signed-tube
Step A.5. Existing public existential producers remain unchanged.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open scoped Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 1600000 in
-- The same original operation carries the link, ambient star and atlas compositions.
/-- Construct protected crossed charts for the fixed original initial disk. -/
theorem OriginalGeneralPositionData.exists_protected_crossed_charts_with_closed_support
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
  ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
    step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)) →
    ∀ U : Set s.Carrier, IsOpen U →
      step.projection (step.inclusion (data.initial.map a)) ∈ U →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
        (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
        (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
        data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
        step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
        Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
        Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
          (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ y ∈ Q.source,
          y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
            (c (Q y)).2 = 0) ∧
        J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
        0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
        closedBall (0 : V3) ρ ⊆ interior J.space ∧
        P.space = (w.right.trans Q) ''
          (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
        P₀.space = P.space \ ball (0 : V3) ρ ∧
        R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧ K.space = P.space ∧
        K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
        (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
        (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
          (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          ∃ T : OpenPartialHomeomorph V3 C3,
            (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
              (T z).1.1 = 0) ∧
            ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
          v ∈ closure (K.space ∩ {z | (c z).2 < 0})) ∧
        (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
          ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
          (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
          ∃ z ∈ (K.link v).space, (c z).2 < 0) ∧
        (∀ v ∈ K.vertices, v ∈ interior J.space →
          ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
            T.HasSimplicialEdges ∧ T.boundary ℝ = (K.link v).space) ∧
        L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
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
          ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : StageMarkedDisk t R Fmark base Jgroup),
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
          (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
          HEq new.basepath data.initial.basepath ∧
          (∀ x : Rim, new.map x = data.initial.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
            ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
              ∃ T : OpenPartialHomeomorph s.Carrier V3,
                Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                (step.projection ∘ step.inclusion) ⁻¹' T.source =
                  (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                    (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                (∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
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
  let initial := data.initial
  have hop := data.exists_protected_link_sections_with_closed_support he hF hopen
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, _hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hclosed, hPs, hP₀s, hR₀, _hR₀J, hKR, hKs,
    _hqK, _hqi, hK₀K, hK₀s, _hqint, hwhole, holdcharts, happroach, hsections, hlinks,
    _hL, _hLs, _hδ, _hmargin, hmotions⟩ := hop a b hab haint hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, _hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hclosed, hPs, hP₀s, hR₀, _hR₀J, hKR, hKs,
    _hqK, _hqi, hK₀K, hK₀s, _hqint, hwhole, holdcharts, happroach, hsections, hlinks,
    _hL, _hLs, _hδ, _hmargin, ?_⟩
  intro ε hε
  obtain ⟨H, hH, hsigns, _hzero, _hfaces, _hposition,
    Kamb, Knew, hKamb, hKambs, hKN, hKnews, hK₀N, _hqnew, _hqin,
    hincidence, _hnewlinks, G, new, hG, hGinv, hGzero, _hformula,
    hGout, _hGprotected, hGleft, hGfront, hGregion, _hGPL, hnewmap,
    hrim, hnewpath, _hrimpoint, hnewimage, relation⟩ := hmotions ε hε
  have hK : K.faces.Finite := hR₀.subset hKR
  have hKnew : Knew.faces.Finite := hKamb.subset hKN
  let p := step.projection ∘ step.inclusion
  have hleft (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0 := by
    rw [← hplane y hy]
    constructor
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have hfix : G 1 (new.map x) = new.map x := hGleft 1 hxl
      have heq : new.map x = initial.map x := (G 1).injective (hfix.trans (hnewmap x))
      exact ⟨initial.map x, ⟨mem_image_of_mem initial.map hx, heq ▸ hxl⟩, heq ▸ hxy⟩
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have heq : new.map x = initial.map x := (hnewmap x).trans (hGleft 1 hxl)
      exact ⟨new.map x, ⟨mem_image_of_mem new.map hx, heq.symm ▸ hxl⟩, heq.symm ▸ hxy⟩
  refine ⟨H, hH, hsigns, _hzero, _hfaces, _hposition,
    Kamb, Knew, hKamb, hKambs, hKN, hKnews, hK₀N, _hqnew, _hqin,
    hincidence, _hnewlinks, G, new, hG, hGinv, hGzero, _hformula,
    hGout, _hGprotected, hGleft, hGfront, hGregion, _hGPL, hnewmap,
    hrim, hnewpath, _hrimpoint, hnewimage, ?_, relation⟩
  intro v hv hvJ hvzero W hW hvW
  have hvK : v ∈ K.vertices := hK₀K hv
  have hvP₀ : v ∈ P₀.space := hK₀s.subset (K₀.vertices_subset_space hv)
  have hfix : H.map 1 v = v := H.fixed_protected 1 v hvP₀
  have hvN : v ∈ Knew.vertices := hK₀N hv
  have hvA : v ∈ Kamb.vertices := hKN hvN
  have hlinknew : (Knew.link v).space = H.map 1 '' (K.link v).space := by
    simpa only [hfix] using (hincidence v hvK).1
  obtain ⟨n, oldP, holdPi, holdP, holdPs⟩ := hlinks v hvK hvJ
  obtain ⟨hzeros, hpos, hneg⟩ := hsections v hv hvJ hvzero
  let E : V3 ≃ᴬ[ℝ] C3 :=
    c.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ C3 (-c v))
  have hEv : E v = 0 := by change -c v + c v = 0; exact neg_add_cancel _
  have hEheight (x : V3) : (E x).2 = (c x).2 := by
    change -(c v).2 + (c x).2 = (c x).2
    rw [hvzero, neg_zero, zero_add]
  let A : V3 →ᵃ[ℝ] ℝ := ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toLinearMap).toAffineMap
  let B : C3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  let f₁ : V3 → C3 := E ∘ H.map 1
  have hf₁ : (K.link v).AffineOnFaces f₁ := by
    intro face hface
    obtain ⟨a, ha⟩ := hH face (hKR hface.1)
    exact ⟨E.toContinuousAffineMap.comp a, fun x hx => congrArg E (ha hx)⟩
  have hfi : Function.Injective f₁ := E.injective.comp (H.map 1).injective
  have hpositive (x : V3) (hx : x ∈ (K.link v).vertices) (hp : 0 < A x) :
      0 < B (f₁ x) := by
    change 0 < (E (H.map 1 x)).2
    rw [hEheight]
    exact ((hsigns x (hKR hx.1) hp.ne' 1).1).mpr hp
  have hnegative (x : V3) (hx : x ∈ (K.link v).vertices) (hn : A x < 0) :
      B (f₁ x) < 0 := by
    change (E (H.map 1 x)).2 < 0
    rw [hEheight]
    exact ((hsigns x (hKR hx.1) hn.ne 1).2).mpr hn
  obtain ⟨m, Pnew, a₀, b₀, hPi, hP, hPimage, hab₀, hPzero, _, _, _⟩ :=
    exists_repaired_crossed_link_bands (K.link v) (finite_link_faces hK v)
      oldP holdP holdPi holdPs hf₁ hfi.injOn A B hpositive hnegative hzeros hneg hpos
  have new_positive (A : V3 →ᵃ[ℝ] ℝ) (B : C3 →ᵃ[ℝ] ℝ)
      (hsign : ∀ x ∈ (K.link v).vertices, 0 < A x → 0 < B (f₁ x))
      (hpoint : ∃ x ∈ (K.link v).space, 0 < A x) :
      ∃ y ∈ Pnew.boundary ℝ, 0 < B y := by
    obtain ⟨x, hx, hxpos⟩ := hpoint
    obtain ⟨face, hface, hxface⟩ := mem_space_iff.mp hx
    have hex : ∃ u ∈ face, 0 < A u := by
      by_contra h
      push Not at h
      have hbound : convexHull ℝ (face : Set V3) ⊆ {z | A z ≤ 0} :=
        convexHull_min h ((convex_Iic (0 : ℝ)).affine_preimage A)
      exact hxpos.not_ge (hbound hxface)
    obtain ⟨u, hu, hupos⟩ := hex
    have huK := (K.link v).face_subset_vertices hface hu
    refine ⟨f₁ u, hPimage.symm.subset ?_, hsign u huK hupos⟩
    exact mem_image_of_mem f₁ ((K.link v).vertices_subset_space huK)
  have hPpos : ∃ x ∈ Pnew.boundary ℝ, x.2 > 0 := new_positive A B hpositive hpos
  have hPneg : ∃ x ∈ Pnew.boundary ℝ, x.2 < 0 := by
    have hnegA : ∃ x ∈ (K.link v).space, A x < 0 := hneg
    obtain ⟨x, hx, hxn⟩ := new_positive (-A) (-B)
      (fun x hx hp => neg_pos.mpr (hnegative x hx (neg_pos.mp hp)))
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hnegA)
    refine ⟨x, hx, ?_⟩
    change 0 < -x.2 at hxn
    exact neg_pos.mp hxn
  have hEA := Kamb.affineOnFaces_affine E.toContinuousAffineMap
  have hEN := Knew.affineOnFaces_affine E.toContinuousAffineMap
  let Ambient := hEA.embeddedImage E.injective.injOn
  let Branch := hEN.embeddedImage E.injective.injOn
  have hAmbient : Ambient.faces.Finite := hEA.embeddedImage_finite E.injective.injOn hKamb
  have hBranch : Branch.faces.Finite := hEN.embeddedImage_finite E.injective.injOn hKnew
  have hAmbientS : Ambient.space = E '' Kamb.space := hEA.embeddedImage_space _
  have hBranchS : Branch.space = E '' Knew.space := hEN.embeddedImage_space _
  have hBA : Branch ≤ Ambient := by
    have hfacesN : Branch.faces = (fun face => face.image E) '' Knew.faces :=
      hEN.embeddedImage_faces E.injective.injOn
    have hfacesA : Ambient.faces = (fun face => face.image E) '' Kamb.faces :=
      hEA.embeddedImage_faces E.injective.injOn
    intro face hface
    change face ∈ Branch.faces at hface
    change face ∈ Ambient.faces
    rw [hfacesN] at hface
    rw [hfacesA]
    obtain ⟨u, hu, rfl⟩ := hface
    exact ⟨u, hKN hu, rfl⟩
  have hzeroA : (0 : C3) ∈ Ambient.vertices := by
    have heq : Ambient.vertices = E '' Kamb.vertices :=
      hEA.embeddedImage_vertices E.injective.injOn
    exact heq.symm.subset ⟨v, hvA, hEv⟩
  have hzeroB : (0 : C3) ∈ Branch.vertices := by
    have heq : Branch.vertices = E '' Knew.vertices :=
      hEN.embeddedImage_vertices E.injective.injOn
    exact heq.symm.subset ⟨v, hvN, hEv⟩
  have hintA : (0 : C3) ∈ interior Ambient.space := by
    rw [hAmbientS, hKambs]
    change (0 : C3) ∈ interior (E.toHomeomorph '' J.space)
    rw [← E.toHomeomorph.image_interior]
    exact ⟨v, hvJ, hEv⟩
  have hPlink : Pnew.boundary ℝ = (Branch.link 0).space := by
    have h := hEN.embeddedImage_link_space E.injective.injOn hvN
    change (Branch.link (E v)).space = E '' (Knew.link v).space at h
    rw [hEv, hlinknew, image_image] at h
    exact hPimage.trans h.symm
  have hPambient : Pnew.boundary ℝ ⊆ (Ambient.link 0).space := by
    rw [hPlink]
    apply space_subset_of_le
    intro face hface
    exact ⟨hBA hface.1, hface.2.1, hBA hface.2.2⟩
  obtain ⟨C, g, h, boundary, _hC, _hcv, _hC0, hh, _hboundary,
    hhg, hgzero, _hbase, _hray, _hrim, hflat, _hside, hcone⟩ :=
    exists_original_crossed_star Ambient hAmbient hzeroA hintA Pnew hP hPi
      hPambient hab₀ hPzero hPneg hPpos
  obtain ⟨χ, hχsource, _hχtarget, hχ, _hχinv, _hχfinite, _hχifinite, hχval, _hχival⟩ :=
    hh.exists_interior_chart rfl
  have hstarint : (0 : C3) ∈ interior (Ambient.closedStar 0).space := by
    obtain ⟨d, hd, hnear⟩ := Ambient.exists_ball_inter_space_subset_closedStar hAmbient hzeroA
    apply interior_maximal (fun x hx => hnear ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter isOpen_ball)
    exact ⟨hintA, mem_ball_self hd⟩
  have hχzero : (0 : C3) ∈ χ.source := hχsource.symm.subset hstarint
  have hχcenter : χ 0 = 0 :=
    (hχval ⟨0, interior_subset hstarint⟩).trans ((hhg _).trans hgzero)
  obtain ⟨d, hd, hnear⟩ := Branch.exists_ball_inter_space_subset_closedStar hBranch hzeroB
  have hbranchCone : (Branch.closedStar 0).space = convexJoin ℝ {0} (Pnew.boundary ℝ) := by
    have hne : (Branch.link 0).space.Nonempty :=
      ⟨a₀, hPlink.subset (hPzero.symm.subset (by simp)).1⟩
    rw [hPlink, ← coneAtZero_link_eq_closedStar Branch hzeroB]
    exact (Branch.link 0).coneAtZero_space_eq_convexJoin
      (fun _ hs => linearIndependent_of_mem_link_zero hs) Branch.injOn_normalize_link hne
  let V := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hV : IsOpen V := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
  have hvV : v ∈ V := ⟨hvJ, hJQ (interior_subset hvJ), hvW⟩
  let O := ball (0 : C3) d ∩ E '' V
  have hO : IsOpen O := isOpen_ball.inter (E.toHomeomorph.isOpenMap _ hV)
  let localChart := E.toHomeomorph.toOpenPartialHomeomorph.trans (χ.restrOpen O hO)
  have hvLocal : v ∈ localChart.source := by
    refine ⟨mem_univ _, ?_, ?_, mem_image_of_mem E hvV⟩
    · change E v ∈ χ.source
      rw [hEv]
      exact hχzero
    · change E v ∈ ball 0 d
      rw [hEv]
      exact mem_ball_self hd
  have hLocalPL : LocallyPiecewiseAffineOn localChart localChart.source :=
    (hχ.comp (locallyPiecewiseAffineOn_affine E.toContinuousAffineMap isOpen_univ)).mono
      localChart.open_source (fun _ hx => ⟨hx.1, hx.2.1⟩)
  have hlocal (x : V3) (hx : x ∈ localChart.source) :
      x ∈ V ∧ ((c x).2 = 0 ↔ (localChart x).1.1 = 0) ∧
        (x ∈ Knew.space ↔ (localChart x).2 = 0) := by
    have hxV : x ∈ V := by
      obtain ⟨y, hy, heq⟩ := hx.2.2.2
      exact E.injective heq ▸ hy
    have hxstar : E x ∈ (Ambient.closedStar 0).space :=
      interior_subset (hχsource.subset hx.2.1)
    have hvalue : localChart x = h ⟨E x, hxstar⟩ := hχval ⟨E x, hxstar⟩
    have hBmem : E x ∈ Branch.space ↔ x ∈ Knew.space := by
      rw [hBranchS]
      exact E.injective.mem_set_image
    have hBstar : E x ∈ Branch.space ↔ E x ∈ (Branch.closedStar 0).space :=
      ⟨fun h => hnear ⟨h, hx.2.2.1⟩,
        fun h => space_subset_of_le
          (show Branch.closedStar 0 ≤ Branch from fun _ hs => hs.1) h⟩
    refine ⟨hxV, ?_, ?_⟩
    · rw [← hEheight, hvalue]
      exact hflat ⟨E x, hxstar⟩
    · rw [← hBmem, hBstar, hbranchCone, hvalue]
      exact hcone ⟨E x, hxstar⟩
  let coord := localChart.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  let T := Q.trans coord
  have hvT : Q.symm v ∈ T.source := by
    refine ⟨Q.map_target (hJQ (interior_subset hvJ)), ?_, mem_univ _⟩
    change Q (Q.symm v) ∈ localChart.source
    rw [Q.right_inv (hJQ (interior_subset hvJ))]
    exact hvLocal
  have hvalue (y : s.Carrier) : c (T y) = localChart (Q y) := c.apply_symm_apply _
  have hTPL (k : s.Index) : (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3 := by
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    have hf := (locallyPiecewiseAffineOn_affine
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hLocalPL
    exact (hf.comp (hQPL k).1).mono ((s.charts k).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2.1, mem_univ _⟩)
  have hsource (y : s.Carrier) (hy : y ∈ T.source) :
      y ∈ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) := by
    have hV := (hlocal (Q y) hy.2.1).1
    have hyW : y ∈ W := by
      have h := hV.2.2
      change Q.symm (Q y) ∈ W at h
      rwa [Q.left_inv hy.1] at h
    exact ⟨hyW, hy.1, (hQU hy.1).2⟩
  refine ⟨T, hvT, ?_, hsource, hTPL, ?_, ?_, ?_⟩
  · change c.symm (χ (E (Q (Q.symm v)))) = 0
    rw [Q.right_inv (hJQ (interior_subset hvJ)), hEv, hχcenter, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.whole_preimage.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx => hx.elim And.right And.right
  · intro y hy
    rw [hleft y hy.1, hvalue]
    exact (hlocal (Q y) hy.2.1).2.1
  · intro y hy
    have hyJ := interior_subset (hlocal (Q y) hy.2.1).1.1
    have hright : y ∈ p '' (new.map '' D ∩ w.right.source) ↔ Q y ∈ Knew.space := by
      rw [hKnews, ← hnewimage]
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.right_eq x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.right_eq x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.right_eq x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.right_eq x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact (hlocal (Q y) hy.2.1).2.2


theorem OriginalGeneralPositionData.exists_protected_crossed_charts
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
  ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
    step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)) →
    ∀ U : Set s.Carrier, IsOpen U →
      step.projection (step.inclusion (data.initial.map a)) ∈ U →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
        (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
        (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
        data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
        step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
        Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
        Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
          (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ y ∈ Q.source,
          y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
            (c (Q y)).2 = 0) ∧
        J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
        0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
        P.space = (w.right.trans Q) ''
          (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
        P₀.space = P.space \ ball (0 : V3) ρ ∧
        R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧ K.space = P.space ∧
        K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
        (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
        (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
          (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          ∃ T : OpenPartialHomeomorph V3 C3,
            (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
              (T z).1.1 = 0) ∧
            ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
          v ∈ closure (K.space ∩ {z | (c z).2 < 0})) ∧
        (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
          ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
          (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
          ∃ z ∈ (K.link v).space, (c z).2 < 0) ∧
        (∀ v ∈ K.vertices, v ∈ interior J.space →
          ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
            T.HasSimplicialEdges ∧ T.boundary ℝ = (K.link v).space) ∧
        L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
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
          ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : StageMarkedDisk t R Fmark base Jgroup),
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
          (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
          HEq new.basepath data.initial.basepath ∧
          (∀ x : Rim, new.map x = data.initial.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
            ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
              ∃ T : OpenPartialHomeomorph s.Carrier V3,
                Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                (step.projection ∘ step.inclusion) ⁻¹' T.source =
                  (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                    (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                (∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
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
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, h⟩ :=
    data.exists_protected_crossed_charts_with_closed_support he hF hopen
      a b hab haint hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, ?_⟩
  rcases h with ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, _hclosed, hrest⟩
  exact ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hrest⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryProtectedEdges
section
set_option maxHeartbeats 1200000
/-!
# Actual protected zero-edge crossings of the same operation

The original operation constructs its own old signed approaches and
literal planar parameter. The actual exhaustive two cofaces therefore
have opposite third heights. The same affine motion preserves these
signs and the entire protected edge. Its image of the complete carrier
neighborhood and the height-preserving two-ray shear give both whole
original branch equations. See Dehn039 section9 and signed-tube A.5.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open scoped BigOperators
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 1600000 in
/-- Construct the protected edge charts from one fixed original face history,
retaining the whole stationary branch equation for the same repaired map. -/
theorem OriginalGeneralPositionData.exists_protected_edge_crossed_charts_with_closed_support
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
      ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
        step.projection (step.inclusion (data.initial.map a)) =
          step.projection (step.inclusion (data.initial.map b)) →
        ∀ U : Set s.Carrier, IsOpen U →
          step.projection (step.inclusion (data.initial.map a)) ∈ U →
          ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
            (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
            (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
            data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
            J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
            closedBall (0 : V3) ρ ⊆ interior J.space ∧
            P.space = (w.right.trans Q) ''
              (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            P₀.space = P.space \ ball (0 : V3) ρ ∧ K.faces.Finite ∧ K.space = P.space ∧
            R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧
            K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
            (∀ z ∈ K.space, z ∈ interior J.space → q z ∈ interior (q '' K.space)) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
            0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
            (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
              ∃ T : OpenPartialHomeomorph V3 C3,
                (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
                LocallyPiecewiseAffineOn T.symm T.target ∧
                (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
                  (T z).1.1 = 0) ∧
                ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
            (∀ z ∈ P₀.space, z ∈ interior J.space → (c z).2 = 0 →
              z ∈ closure (K.space ∩ {x | 0 < (c x).2}) ∧
              z ∈ closure (K.space ∩ {x | (c x).2 < 0})) ∧
            ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
              K.AffineOnFaces (H.map 1) ∧
              (∀ v ∈ K.vertices, (c v).2 ≠ 0 → ∀ u,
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
              ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
                (new : StageMarkedDisk t R Fmark base Jgroup),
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
                (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
                HEq new.basepath data.initial.basepath ∧
                (∀ x : Rim, new.map x = data.initial.map x) ∧
                (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
                  H.map 1 '' P.space ∧
                (∀ y ∈ Q.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
                (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
                  ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
                    ∃ T : OpenPartialHomeomorph s.Carrier V3,
                      Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                      T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                      (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                      (step.projection ∘ step.inclusion) ⁻¹' T.source =
                        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                      (∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                      ∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
                (∀ edge ∈ K₀.faces, edge.card = 2 → (∀ v ∈ edge, (c v).2 = 0) →
                  ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)),
                    z ∈ interior J.space → ∀ W : Set s.Carrier,
                      IsOpen W → Q.symm z ∈ W → ∃ T : OpenPartialHomeomorph s.Carrier V3,
                        Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧
                        T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                        (step.projection ∘ step.inclusion) ⁻¹' T.source =
                          (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                            (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                        (∀ y ∈ T.source,
                          y ∈ (step.projection ∘ step.inclusion) ''
                            (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                        ∀ y ∈ T.source,
                          y ∈ (step.projection ∘ step.inclusion) ''
                            (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0) ∧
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
  let initial := data.initial
  have hop := data.exists_protected_crossed_charts_with_closed_support he hF hopen
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hclosed, hPs, hP₀s, hR₀, hR₀J, hKR, hKs,
    hqK, hqi, hK₀K, hK₀s, hqint, hwhole, holdcharts, happroach,
    _hsections, _hlinks, hL, hLs, hδ, hmargin, hmotions⟩ :=
    hop a b hab haint hpair U hU haU
  have hK : K.faces.Finite := hR₀.subset hKR
  have hparam (z : V3) (hz : z ∈ K.space) (hzJ : z ∈ interior J.space) :
      q z ∈ interior (q '' K.space) := by
    rw [hKs]
    exact hqint z (hKs.subset hz) hzJ
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hJ, hJQ, hzeroJ,
    hρ, hball, hclosed, hPs, hP₀s, hK, hKs, hR₀, hR₀J, hKR, hqK, hqi, hK₀K,
    hK₀s, hparam, hwhole, hL, hLs, hδ, hmargin, holdcharts,
    happroach, ?_⟩
  intro ε hε
  obtain ⟨H, hH, hsigns, hzeroVertices, hfaces, hposition,
    Kamb, Knew, hKamb, hKambs, hKN, hKnews, hK₀N, hqnew, hqin,
    hincidence, hnewlinks, G, new, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGfront, hGregion, hGPL, hnewmap,
    hrim, hnewpath, hrimpoint, hnewimage, hvertexcharts, relation⟩ := hmotions ε hε
  have hHK : K.AffineOnFaces (H.map 1) := fun face hf => hH face (hKR hf)
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let N := hHK.embeddedImage hHi
  have hNs : N.space = H.map 1 '' K.space := hHK.embeddedImage_space hHi
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  let p := step.projection ∘ step.inclusion
  have hleft (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (new.map '' D ∩ w.left.source) ↔ ell (Q y) = 0 := by
    change y ∈ p '' (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0
    rw [← hplane y hy]
    constructor
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have hfix : G 1 (new.map x) = new.map x := hGleft 1 hxl
      have heq : new.map x = initial.map x := (G 1).injective (hfix.trans (hnewmap x))
      exact ⟨initial.map x, ⟨mem_image_of_mem initial.map hx, heq ▸ hxl⟩, heq ▸ hxy⟩
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have heq : new.map x = initial.map x := (hnewmap x).trans (hGleft 1 hxl)
      exact ⟨new.map x, ⟨mem_image_of_mem new.map hx, heq.symm ▸ hxl⟩, heq.symm ▸ hxy⟩
  refine ⟨H, hHK, fun v hv => hsigns v (hKR hv), hzeroVertices, hfaces, hposition,
    Kamb, Knew, hKamb, hKambs, hKN, hKnews, hK₀N, hqnew, hqin,
    hincidence, hnewlinks,
    G, new, hG, hGinv, hGzero, hformula, hGout, hGprotected, hGleft, hGfront,
    hGregion, hGPL, hnewmap, hrim, hnewpath, hrimpoint, hnewimage,
    hleft, hvertexcharts, ?_, relation⟩
  intro edge hedge he2 hezero z hzedge hzJ W hW hzW
  have heK : edge ∈ K.faces := hK₀K hedge
  have hzP₀ : z ∈ P₀.space := hK₀s.subset
    (K₀.convexHull_subset_space hedge (intrinsicInterior_subset hzedge))
  have hzK : z ∈ K.space := K.convexHull_subset_space heK (intrinsicInterior_subset hzedge)
  have hzeroHull : convexHull ℝ (edge : Set V3) ⊆ {x | ell x = 0} :=
    convexHull_min hezero ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
  have hz0 : ell z = 0 := hzeroHull (intrinsicInterior_subset hzedge)
  have hfix (x : V3) (hx : x ∈ convexHull ℝ (edge : Set V3)) : H.map 1 x = x :=
    H.fixed_protected 1 x (hK₀s.subset (K₀.convexHull_subset_space hedge hx))
  have hzfix : H.map 1 z = z := hfix z (intrinsicInterior_subset hzedge)
  let Kq := hqK.embeddedImage hqi
  have hKq : Kq.faces.Finite := hqK.embeddedImage_finite hqi hK
  have heq : edge.image q ∈ Kq.faces :=
    (hqK.image_mem_embeddedImage_iff hqi (K.subset_space heK)).mpr heK
  have heqcard : (edge.image q).card = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Finset.card_image_iff.mpr (hqi.mono (K.subset_space heK)), he2]
    simp [Module.finrank_prod]
  have hzq : q z ∈ convexHull ℝ (edge.image q : Set (ℝ × ℝ)) := by
    rw [Finset.coe_image, ← hqK.image_convexHull heK]
    exact mem_image_of_mem q (intrinsicInterior_subset hzedge)
  have hzqint : q z ∈ interior Kq.space := by
    rw [hqK.embeddedImage_space hqi]
    exact hparam z hzK hzJ
  have hcount := Kq.faceLink_ncard_eq_two_of_hull_meets_interior hKq heq heqcard
    ⟨q z, hzq, hzqint⟩
  rw [hqK.ncard_embeddedImage_faceLink hqi heK,
    K.ncard_faceLink_vertices_eq_cofaces, he2] at hcount
  obtain ⟨a₀, b₀, _hab₀, hset⟩ := ncard_eq_two.mp hcount
  have ha₀ : a₀ ∈ K.faces ∧ a₀.card = 3 ∧ edge ⊆ a₀ := by
    change a₀ ∈ {face | face ∈ K.faces ∧ face.card = 3 ∧ edge ⊆ face}
    rw [hset]
    exact Or.inl rfl
  have hb₀ : b₀ ∈ K.faces ∧ b₀.card = 3 ∧ edge ⊆ b₀ := by
    change b₀ ∈ {face | face ∈ K.faces ∧ face.card = 3 ∧ edge ⊆ face}
    rw [hset]
    exact Or.inr rfl
  have hexhaust (face : Finset V3) (hf : face ∈ K.faces) (hef : edge ⊆ face) :
      face ⊆ a₀ ∨ face ⊆ b₀ := by
    have hhi : face.card ≤ 3 := by
      simpa [Module.finrank_prod] using hqK.face_card_le_of_injOn hqi hf
    have hlo := Finset.card_le_card hef
    by_cases htwo : face.card = 2
    · have he : edge = face := Finset.eq_of_subset_of_card_le hef (by omega)
      exact Or.inl (he ▸ ha₀.2.2)
    · have hmem : face ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ edge ⊆ f} :=
        ⟨hf, by omega, hef⟩
      rw [hset] at hmem
      exact hmem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
        (fun h => Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨V, hV, hzV, hgerm⟩ := K.exists_open_two_coface_carrier_germ hK
    heK ha₀.1 hb₀.1 hexhaust hzedge
  obtain ⟨u₀, _hu₀, hua⟩ := Finset.exists_eq_insert_iff.mpr ⟨ha₀.2.2, by omega⟩
  obtain ⟨v₀, _hv₀, hvb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hb₀.2.2, by omega⟩
  obtain ⟨hpositive, hnegative⟩ := happroach z hzP₀ hzJ hz0
  have signed (L : V3 →L[ℝ] ℝ) (heL : ∀ x ∈ edge, L x = 0)
      (hcl : z ∈ closure (K.space ∩ {x | 0 < L x})) :
      0 < L u₀ ∨ 0 < L v₀ := by
    by_contra hn
    have hu : L u₀ ≤ 0 := not_lt.mp (fun h => hn (Or.inl h))
    have hv : L v₀ ≤ 0 := not_lt.mp (fun h => hn (Or.inr h))
    obtain ⟨x, hxV, hxK, hxpos⟩ := _root_.mem_closure_iff.mp hcl V hV hzV
    have half (u : V3) (hu : L u ≤ 0) :
        convexHull ℝ ((insert u edge : Finset V3) : Set V3) ⊆ {x | L x ≤ 0} := by
      apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).linear_preimage L.toLinearMap)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (heL x hx).le
    rcases (hgerm x hxV).mp hxK with hx | hx
    · have hle : L x ≤ 0 := half u₀ hu (hua.symm ▸ hx)
      exact (not_lt_of_ge hle) hxpos
    · have hle : L x ≤ 0 := half v₀ hv (hvb.symm ▸ hx)
      exact (not_lt_of_ge hle) hxpos
  have hpos := signed ell hezero hpositive
  have hneg : ell u₀ < 0 ∨ ell v₀ < 0 := by
    have hzeroNeg : ∀ x ∈ edge, (-ell) x = 0 := by
      intro x hx
      change -(c x).2 = 0
      rw [hezero x hx, neg_zero]
    have hnegcl : z ∈ closure (K.space ∩ {x | (-ell) x > 0}) := by
      simpa [ell, neg_pos] using hnegative
    have h := signed (-ell) hzeroNeg hnegcl
    simpa only [neg_apply, neg_pos] using h
  obtain ⟨a₁, b₁, u, v, ha₁, hb₁, hau, hbv, hu, hv, hgerm'⟩ :
      ∃ (a₁ b₁ : Finset V3) (u v : V3), a₁ ∈ K.faces ∧ b₁ ∈ K.faces ∧
        insert u edge = a₁ ∧ insert v edge = b₁ ∧ ell u < 0 ∧ 0 < ell v ∧
        ∀ x ∈ V, x ∈ K.space ↔
          x ∈ convexHull ℝ (a₁ : Set V3) ∪ convexHull ℝ (b₁ : Set V3) := by
    rcases hneg with hu | hv
    · exact ⟨a₀, b₀, u₀, v₀, ha₀.1, hb₀.1, hua, hvb, hu,
        hpos.resolve_left hu.not_gt, hgerm⟩
    · refine ⟨b₀, a₀, v₀, u₀, hb₀.1, ha₀.1, hvb, hua, hv,
        hpos.resolve_right hv.not_gt, ?_⟩
      intro x hx
      exact (hgerm x hx).trans or_comm
  have huK : u ∈ K.vertices := K.face_subset_vertices ha₁
    (hau ▸ Finset.mem_insert_self _ _)
  have hvK : v ∈ K.vertices := K.face_subset_vertices hb₁
    (hbv ▸ Finset.mem_insert_self _ _)
  have hunew : ell (H.map 1 u) < 0 := ((hsigns u (hKR huK) hu.ne 1).2).mpr hu
  have hvnew : 0 < ell (H.map 1 v) := ((hsigns v (hKR hvK) hv.ne' 1).1).mpr hv
  have huedge : u ∉ edge := fun h => hu.ne (hezero u h)
  have ha3 : a₁.card = 3 := by rw [← hau, Finset.card_insert_of_notMem huedge, he2]
  have hNa : a₁.image (H.map 1) ∈ N.faces :=
    (hHK.image_mem_embeddedImage_iff hHi (K.subset_space ha₁)).mpr ha₁
  have hNa3 : (a₁.image (H.map 1)).card = 3 := by
    rw [Finset.card_image_iff.mpr (H.map 1).injective.injOn, ha3]
  have hedgefix : edge.image (H.map 1) = edge := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      exact ((hfix y (subset_convexHull ℝ _ hy)).symm.trans hyx) ▸ hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, hfix x (subset_convexHull ℝ _ hx)⟩
  have hNahull : convexHull ℝ (a₁.image (H.map 1) : Set V3) =
      H.map 1 '' convexHull ℝ (a₁ : Set V3) := by
    rw [Finset.coe_image, ← hHK.image_convexHull ha₁]
  have hzNa : z ∈ convexHull ℝ (a₁.image (H.map 1) : Set V3) := by
    rw [hNahull]
    exact ⟨z, convexHull_mono (by rw [← hau]; exact Finset.subset_insert _ _)
      (intrinsicInterior_subset hzedge), hzfix⟩
  let plane := affineSpan ℝ (a₁.image (H.map 1) : Set V3)
  have hzplane : z ∈ plane := convexHull_subset_affineSpan (s :=
    (a₁.image (H.map 1) : Set V3)) hzNa
  have huplane : H.map 1 u ∈ plane := subset_affineSpan ℝ _
    (Finset.mem_image.mpr ⟨u, hau ▸ Finset.mem_insert_self _ _, rfl⟩)
  have hA : ∃ x ∈ plane, ∃ y ∈ plane, ell x ≠ ell y := by
    refine ⟨H.map 1 u, huplane, z, hzplane, ?_⟩
    intro heq
    apply (ne_of_lt hunew)
    exact heq.trans hz0
  obtain ⟨F, hFzero, hFell', hFplane⟩ := plane.exists_centered_height_plane_coordinates
    (by simp) (N.finrank_faceDirection_of_card hNa hNa3) ell.toLinearMap.toAffineMap
    hA hzplane
  have hFell (x : C3) : ell (F x) = x.1.1 := by
    have h := hFell' x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hz0, zero_add] using h
  let swap : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := F.symm.trans swap.toAffineEquiv.toContinuousAffineEquiv
  have hAzero : A z = 0 := by
    change swap (F.symm z) = 0
    rw [← hFzero, F.symm_apply_apply, map_zero]
  have hAz : (A z).2 = 0 := congrArg Prod.snd hAzero
  have hAell (x : V3) : (A x).1.1 = ell x := by
    change (F.symm x).1.1 = ell x
    simpa only [F.apply_symm_apply] using (hFell (F.symm x)).symm
  have hAedge (x : V3) (hx : x ∈ edge) : (A x).1 = 0 := by
    apply Prod.ext
    · exact (hAell x).trans (hezero x hx)
    · change (F.symm x).2 = 0
      apply (hFplane _).mp
      rw [F.apply_symm_apply]
      apply subset_affineSpan ℝ _
      rw [← hau, Finset.image_insert, hedgefix]
      exact Finset.mem_insert_of_mem hx
  obtain ⟨r₀, s₀, hrs, hepair⟩ := Finset.card_eq_two.mp he2
  have hr₀ : r₀ ∈ edge := hepair.symm ▸ Finset.mem_insert_self _ _
  have hs₀ : s₀ ∈ edge := hepair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hAr : A r₀ = (0, (A r₀).2) := Prod.ext (hAedge r₀ hr₀) rfl
  have hAs : A s₀ = (0, (A s₀).2) := Prod.ext (hAedge s₀ hs₀) rfl
  obtain ⟨wt, hwt, hsum, hval⟩ := (K.indep heK).exists_positive_weights_of_mem_intrinsicInterior
    hzedge
  have hmap := Finset.map_affineCombination (s := edge) id wt hsum A.toAffineEquiv.toAffineMap
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply] at hmap
  rw [hval] at hmap
  change A z = ∑ x ∈ edge, wt x • A x at hmap
  have hbalance : wt r₀ * (A r₀).2 + wt s₀ * (A s₀).2 = 0 := by
    have h := congrArg Prod.snd hmap.symm
    rw [hepair, Finset.sum_pair hrs] at h
    change wt r₀ * (A r₀).2 + wt s₀ * (A s₀).2 = (A z).2 at h
    exact h.trans hAz
  have hwr := hwt r₀ hr₀
  have hws := hwt s₀ hs₀
  have hparameters : (A r₀).2 ≠ (A s₀).2 := fun h =>
    hrs (A.injective (hAr.trans ((congrArg (fun d : ℝ => ((0 : ℝ × ℝ), d)) h).trans hAs.symm)))
  have hrnonzero : (A r₀).2 ≠ 0 := by
    intro hr0
    have hs0 : (A s₀).2 = 0 := by
      have hprod : wt s₀ * (A s₀).2 = 0 := by simpa only [hr0, mul_zero, zero_add] using hbalance
      exact (mul_eq_zero.mp hprod).resolve_left hws.ne'
    exact hparameters (hr0.trans hs0.symm)
  obtain ⟨r₁, s₁, hr₁, hs₁, hAr₁, hAs₁, hepair'⟩ :
      ∃ r₁ s₁ : V3, (A r₁).2 < 0 ∧ 0 < (A s₁).2 ∧
        A r₁ = (0, (A r₁).2) ∧ A s₁ = (0, (A s₁).2) ∧ edge = {r₁, s₁} := by
    rcases lt_or_gt_of_ne hrnonzero with hr | hr
    · have hs : 0 < (A s₀).2 := by
        by_contra hn
        have h₁ := mul_neg_of_pos_of_neg hwr hr
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hws.le (not_lt.mp hn)
        linarith
      exact ⟨r₀, s₀, hr, hs, hAr, hAs, hepair⟩
    · have hs : (A s₀).2 < 0 := by
        by_contra hn
        have h₁ := mul_pos hwr hr
        have h₂ := mul_nonneg hws.le (not_lt.mp hn)
        linarith
      exact ⟨s₀, r₀, hs, hr, hAs, hAr, hepair.trans (Finset.pair_comm _ _)⟩
  let u' := (A (H.map 1 u)).1
  let v' := (A (H.map 1 v)).1
  let hgt := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hu' : hgt u' < 0 := by change (A (H.map 1 u)).1.1 < 0; rw [hAell]; exact hunew
  have hv' : 0 < hgt v' := by change 0 < (A (H.map 1 v)).1.1; rw [hAell]; exact hvnew
  have hu'0 : u' ≠ 0 := fun h => hu'.ne (by rw [h, map_zero])
  have hv'0 : v' ≠ 0 := fun h => hv'.ne' (by rw [h, map_zero])
  obtain ⟨Nu, hNu, h0Nu, htriU⟩ := exists_open_vertical_triangle_germ hu'0 hr₁ hs₁
    (A (H.map 1 u)).2
  obtain ⟨Nv, hNv, h0Nv, htriV⟩ := exists_open_vertical_triangle_germ hv'0 hr₁ hs₁
    (A (H.map 1 v)).2
  have hcoord (d : V3) (face : Finset V3) (hf : face ∈ K.faces)
      (hface : insert d edge = face) :
      A '' (H.map 1 '' convexHull ℝ (face : Set V3)) =
        convexHull ℝ ({(0, (A r₁).2), (0, (A s₁).2), A (H.map 1 d)} : Set C3) := by
    rw [hHK.image_convexHull hf]
    rw [← Finset.coe_image]
    change A.toAffineEquiv.toAffineMap ''
      convexHull ℝ (face.image (H.map 1) : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face.image (H.map 1) : Set V3)) = _
    rw [← hface, Finset.image_insert, hedgefix, hepair']
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [Set.image_insert_eq, Set.image_pair, hAr₁, hAs₁]
    dsimp only
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨axis, haxis, shear, hshear, hshear0, hheight, hnegativeRay, hpositiveRay⟩ :=
    hgt.exists_two_ray_straightening u' v' hu' hv'
  have hwholeRay (x : ℝ × ℝ) :
      ((∃ t : ℝ, 0 ≤ t ∧ x = t • u') ∨ (∃ t : ℝ, 0 ≤ t ∧ x = t • v')) ↔
        (shear x).2 - axis.2 * (shear x).1 = 0 := by
    have haxis₁ : axis.1 = 1 := haxis
    have hline (y : ℝ × ℝ) : (∃ t : ℝ, y = t • axis) ↔ y.2 - axis.2 * y.1 = 0 := by
      constructor
      · rintro ⟨t, rfl⟩
        change t * axis.2 - axis.2 * (t * axis.1) = 0
        rw [haxis₁]
        ring
      · intro h
        refine ⟨y.1, Prod.ext ?_ ?_⟩
        · change y.1 = y.1 * axis.1
          rw [haxis₁, mul_one]
        · change y.2 = y.1 * axis.2
          linarith
    rw [← hline]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t * hgt u', hnegativeRay t ht⟩
      · exact ⟨t * hgt v', hpositiveRay t ht⟩
    · rintro ⟨t, ht⟩
      by_cases ht0 : 0 ≤ t
      · have hquot := div_nonneg ht0 hv'.le
        refine Or.inr ⟨t / hgt v', hquot, shear.injective ?_⟩
        rw [ht, hpositiveRay _ hquot, div_mul_cancel₀ _ hv'.ne']
      · have hquot := div_nonneg_of_nonpos (lt_of_not_ge ht0).le hu'.le
        refine Or.inl ⟨t / hgt u', hquot, shear.injective ?_⟩
        rw [ht, hnegativeRay _ hquot, div_mul_cancel₀ _ hu'.ne]
  let product := shear.prodCongr (Homeomorph.refl ℝ)
  have hproduct : product.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid C3 := by
    have hs : LocallyPiecewiseAffineOn shear univ ∧
        LocallyPiecewiseAffineOn shear.symm univ := hshear
    have hid : LocallyPiecewiseAffineOn (id : ℝ → ℝ) univ :=
      locallyPiecewiseAffineOn_affine (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
    constructor
    · change LocallyPiecewiseAffineOn (Prod.map shear id) univ
      simpa only [univ_prod_univ] using hs.1.prodMap hid
    · change LocallyPiecewiseAffineOn (Prod.map shear.symm id) univ
      simpa only [univ_prod_univ] using hs.2.prodMap hid
  let normalize : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.1.2 - axis.2 * x.1.1, x.2), x.1.1)
      invFun := fun x => ((x.2, x.1.1 + axis.2 * x.2), x.1.2)
      left_inv := by intro x; ext <;> dsimp <;> ring
      right_inv := by intro x; ext <;> dsimp <;> ring
      map_add' := by intro x y; ext <;> dsimp <;> ring
      map_smul' := by intro r x; ext <;> dsimp <;> ring }
  let B := normalize.toAffineEquiv.toContinuousAffineEquiv
  let Fglobal := (A.toHomeomorph.trans product).trans B.toHomeomorph
  have hglobal (x : V3) :
      Fglobal x = (( (shear (A x).1).2 - axis.2 * (shear (A x).1).1,
        (A x).2), (shear (A x).1).1) := rfl
  have hglobal0 : Fglobal z = 0 := by
    rw [hglobal, hAzero]
    change (((shear (0 : ℝ × ℝ)).2 - axis.2 * (shear 0).1, 0), (shear 0).1) = 0
    rw [hshear0]
    change ((0 - axis.2 * 0, (0 : ℝ)), (0 : ℝ)) = ((0, 0), 0)
    simp
  have hglobalHeight (x : V3) : (Fglobal x).2 = ell x :=
    (hheight (A x).1).trans (hAell x)
  have hglobalPL : LocallyPiecewiseAffineOn Fglobal univ := by
    have h := (locallyPiecewiseAffineOn_affine B.toContinuousAffineMap isOpen_univ).comp
      (hproduct.1.comp (locallyPiecewiseAffineOn_affine A.toContinuousAffineMap isOpen_univ))
    change LocallyPiecewiseAffineOn (B ∘ product ∘ A)
      ((univ ∩ A ⁻¹' univ) ∩ (product ∘ A) ⁻¹' univ) at h
    change LocallyPiecewiseAffineOn (B ∘ product ∘ A) univ
    simpa only [preimage_univ, inter_univ] using h
  let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
  let Tsource := O ∩ ((H.map 1) '' V ∩ A ⁻¹' (Nu ∩ Nv))
  have hTsource : IsOpen Tsource := hO.inter
    (((H.map 1).isOpenMap _ hV).inter ((hNu.inter hNv).preimage A.continuous))
  have hzTsource : z ∈ Tsource :=
    ⟨⟨hzJ, hJQ (interior_subset hzJ), hzW⟩,
      ⟨z, hzV, hzfix⟩, by change A z ∈ Nu ∩ Nv; rw [hAzero]; exact ⟨h0Nu, h0Nv⟩⟩
  let localChart := Fglobal.toOpenPartialHomeomorphOfImageEq Tsource hTsource
    (Fglobal '' Tsource) rfl
  have hlocal (x : V3) (hx : x ∈ Tsource) :
      x ∈ N.space ↔ (localChart x).1.1 = 0 := by
    have hxn := hx.2.1
    obtain ⟨y, hyV, rfl⟩ := hxn
    have hmem : H.map 1 y ∈ N.space ↔ y ∈ K.space := by
      rw [hNs]
      exact (H.map 1).injective.mem_set_image
    rw [hmem, hgerm' y hyV]
    change _ ↔ (Fglobal (H.map 1 y)).1.1 = 0
    rw [hglobal]
    change y ∈ convexHull ℝ (a₁ : Set V3) ∪ convexHull ℝ (b₁ : Set V3) ↔
      (shear (A (H.map 1 y)).1).2 - axis.2 * (shear (A (H.map 1 y)).1).1 = 0
    have htriangle (face : Finset V3) :
        A (H.map 1 y) ∈ A '' (H.map 1 '' convexHull ℝ (face : Set V3)) ↔
          y ∈ convexHull ℝ (face : Set V3) := by
      rw [A.injective.mem_set_image, (H.map 1).injective.mem_set_image]
    rw [Set.mem_union, ← htriangle a₁, ← htriangle b₁,
      hcoord u a₁ ha₁ hau, hcoord v b₁ hb₁ hbv]
    have hucoord : A (H.map 1 u) = (u', (A (H.map 1 u)).2) := rfl
    have hvcoord : A (H.map 1 v) = (v', (A (H.map 1 v)).2) := rfl
    rw [hucoord, hvcoord, htriU _ hx.2.2.1, htriV _ hx.2.2.2]
    exact hwholeRay (A (H.map 1 y)).1
  let T := Q.trans (localChart.trans c.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hzT : Q.symm z ∈ T.source := by
    refine ⟨Q.map_target (hJQ (interior_subset hzJ)), ?_, mem_univ _⟩
    change Q (Q.symm z) ∈ Tsource
    rw [Q.right_inv (hJQ (interior_subset hzJ))]
    exact hzTsource
  have hvalue (y : s.Carrier) : c (T y) = localChart (Q y) := c.apply_symm_apply _
  have hsource (y : s.Carrier) (hy : y ∈ T.source) :
      y ∈ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) := by
    have hinside : Q y ∈ O := hy.2.1.1
    have hyW : y ∈ W := by
      have h := hinside.2.2
      change Q.symm (Q y) ∈ W at h
      rwa [Q.left_inv hy.1] at h
    exact ⟨hyW, hy.1, (hQU hy.1).2⟩
  refine ⟨T, hzT, ?_, hsource, ?_, ?_, ?_, ?_⟩
  · change c.symm (Fglobal (Q (Q.symm z))) = 0
    rw [Q.right_inv (hJQ (interior_subset hzJ)), hglobal0, map_zero]
  · intro k
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    have hf := (locallyPiecewiseAffineOn_affine
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp
      (hglobalPL.mono localChart.open_source (subset_univ _))
    exact (hf.comp (hQPL k).1).mono ((s.charts k).symm.trans T).open_source
      (fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, mem_univ _⟩)
  · ext x
    constructor
    · intro hx
      rcases w.whole_preimage.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun h => h.elim And.right And.right
  · intro y hy
    rw [hleft y hy.1, hvalue]
    change ell (Q y) = 0 ↔ (Fglobal (Q y)).2 = 0
    rw [hglobalHeight]
  · intro y hy
    have hyJ : Q y ∈ J.space := interior_subset hy.2.1.1.1
    have hright : y ∈ p '' (new.map '' D ∩ w.right.source) ↔ Q y ∈ N.space := by
      rw [hNs, hKs, ← hnewimage]
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.right_eq x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.right_eq x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.right_eq x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.right_eq x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact hlocal (Q y) hy.2.1


theorem OriginalGeneralPositionData.exists_protected_edge_crossed_charts
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
      ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
        step.projection (step.inclusion (data.initial.map a)) =
          step.projection (step.inclusion (data.initial.map b)) →
        ∀ U : Set s.Carrier, IsOpen U →
          step.projection (step.inclusion (data.initial.map a)) ∈ U →
          ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
            (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
            (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
            data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
            J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
            P.space = (w.right.trans Q) ''
              (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            P₀.space = P.space \ ball (0 : V3) ρ ∧ K.faces.Finite ∧ K.space = P.space ∧
            R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧
            K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
            (∀ z ∈ K.space, z ∈ interior J.space → q z ∈ interior (q '' K.space)) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
            0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
            (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
              ∃ T : OpenPartialHomeomorph V3 C3,
                (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
                LocallyPiecewiseAffineOn T.symm T.target ∧
                (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
                  (T z).1.1 = 0) ∧
                ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
            (∀ z ∈ P₀.space, z ∈ interior J.space → (c z).2 = 0 →
              z ∈ closure (K.space ∩ {x | 0 < (c x).2}) ∧
              z ∈ closure (K.space ∩ {x | (c x).2 < 0})) ∧
            ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
              K.AffineOnFaces (H.map 1) ∧
              (∀ v ∈ K.vertices, (c v).2 ≠ 0 → ∀ u,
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
              ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
                (new : StageMarkedDisk t R Fmark base Jgroup),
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
                (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
                HEq new.basepath data.initial.basepath ∧
                (∀ x : Rim, new.map x = data.initial.map x) ∧
                (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
                  H.map 1 '' P.space ∧
                (∀ y ∈ Q.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
                (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
                  ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
                    ∃ T : OpenPartialHomeomorph s.Carrier V3,
                      Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                      T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                      (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                      (step.projection ∘ step.inclusion) ⁻¹' T.source =
                        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                      (∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                      ∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
                (∀ edge ∈ K₀.faces, edge.card = 2 → (∀ v ∈ edge, (c v).2 = 0) →
                  ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)),
                    z ∈ interior J.space → ∀ W : Set s.Carrier,
                      IsOpen W → Q.symm z ∈ W → ∃ T : OpenPartialHomeomorph s.Carrier V3,
                        Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧
                        T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                        (step.projection ∘ step.inclusion) ⁻¹' T.source =
                          (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                            (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                        (∀ y ∈ T.source,
                          y ∈ (step.projection ∘ step.inclusion) ''
                            (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                        ∀ y ∈ T.source,
                          y ∈ (step.projection ∘ step.inclusion) ''
                            (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0) ∧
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
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, h⟩ :=
    data.exists_protected_edge_crossed_charts_with_closed_support he hF hopen
      a b hab haint hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ, ?_⟩
  rcases h with ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches,
    hJ, hJQ, hzeroJ, hρ, hball, _hclosed, hrest⟩
  exact ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches,
    hJ, hJQ, hzeroJ, hρ, hball, hrest⟩


set_option maxHeartbeats 1600000 in
-- Keep the actual operation, coface calculation and original atlas transport together.
/-- Construct the original protected zero-edge charts from the same
marked operation, including edges whose endpoints lie on the support
frontier. The whole moving carrier is identified, not only its selected
two triangles. No coface or ordinary-chart supplier is assumed.
See Dehn039 section9 and signed-tube A.5. -/
theorem Step.exists_original_protected_edge_crossed_charts
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup) :
    ∃ (initial : StageMarkedDisk t R Fmark base Jgroup)
      (eta : old.rim.Homotopy initial.rim),
      initial.basepath = old.basepath.trans (eta.evalAt squareRimBase) ∧
      ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
        step.projection (step.inclusion (initial.map a)) =
          step.projection (step.inclusion (initial.map b)) →
        ∀ U : Set s.Carrier, IsOpen U →
          step.projection (step.inclusion (initial.map a)) ∈ U →
          ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
            (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
            (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
            initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
            J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
            P.space = (w.right.trans Q) ''
              (initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            P₀.space = P.space \ ball (0 : V3) ρ ∧ K.faces.Finite ∧ K.space = P.space ∧
            R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ K ≤ R₀ ∧
            K.AffineOnFaces q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
            (∀ z ∈ K.space, z ∈ interior J.space → q z ∈ interior (q '' K.space)) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
            0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
            (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
              ∃ T : OpenPartialHomeomorph V3 C3,
                (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
                LocallyPiecewiseAffineOn T.symm T.target ∧
                (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
                  (T z).1.1 = 0) ∧
                ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
            (∀ z ∈ P₀.space, z ∈ interior J.space → (c z).2 = 0 →
              z ∈ closure (K.space ∩ {x | 0 < (c x).2}) ∧
              z ∈ closure (K.space ∩ {x | (c x).2 < 0})) ∧
            ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
              K.AffineOnFaces (H.map 1) ∧
              (∀ v ∈ K.vertices, (c v).2 ≠ 0 → ∀ u,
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
              ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
                (new : StageMarkedDisk t R Fmark base Jgroup),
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
                (∀ x, new.map x = G 1 (initial.map x)) ∧ new.rim = initial.rim ∧
                HEq new.basepath initial.basepath ∧
                (∀ x : Rim, new.map x = initial.map x) ∧
                (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
                  H.map 1 '' P.space ∧
                (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
                  ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
                    ∃ T : OpenPartialHomeomorph s.Carrier V3,
                      Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                      T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                      (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                      (step.projection ∘ step.inclusion) ⁻¹' T.source =
                        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                      (∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                      ∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
                (∀ edge ∈ K₀.faces, edge.card = 2 → (∀ v ∈ edge, (c v).2 = 0) →
                  ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)),
                    z ∈ interior J.space → ∀ W : Set s.Carrier,
                      IsOpen W → Q.symm z ∈ W → ∃ T : OpenPartialHomeomorph s.Carrier V3,
                        Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧
                        T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                        (step.projection ∘ step.inclusion) ⁻¹' T.source =
                          (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                            (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                        (∀ y ∈ T.source,
                          y ∈ (step.projection ∘ step.inclusion) ''
                            (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                        ∀ y ∈ T.source,
                          y ∈ (step.projection ∘ step.inclusion) ''
                            (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0) ∧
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
  let data := step.originalGeneralPositionData he hF hopen old
  refine ⟨data.initial, data.eta, data.basepath, ?_⟩
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hJ, hJQ, hzeroJ,
    hρ, hball, hPs, hP₀s, hK, hKs, hR₀, hR₀J, hKR, hqK, hqi, hK₀K,
    hK₀s, hparam, hwhole, hL, hLs, hδ, hmargin, holdcharts,
    happroach, hmotions⟩ :=
    data.exists_protected_edge_crossed_charts he hF hopen a b hab haint hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, hbranches, hJ, hJQ, hzeroJ,
    hρ, hball, hPs, hP₀s, hK, hKs, hR₀, hR₀J, hKR, hqK, hqi, hK₀K,
    hK₀s, hparam, hwhole, hL, hLs, hδ, hmargin, holdcharts, happroach, ?_⟩
  intro ε hε
  obtain ⟨H, hHK, hsigns, hzeroVertices, hfaces, hposition,
    Kamb, Knew, hKamb, hKambs, hKN, hKnews, hK₀N, hqnew, hqin,
    hincidence, hnewlinks, G, new, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGfront, hGregion, hGPL, hnewmap,
    hrim, hnewpath, hrimpoint, hnewimage, _hleft, hvertexcharts, hedgecharts, relation⟩ :=
    hmotions ε hε
  exact ⟨H, hHK, hsigns, hzeroVertices, hfaces, hposition,
    Kamb, Knew, hKamb, hKambs, hKN, hKnews, hK₀N, hqnew, hqin,
    hincidence, hnewlinks, G, new, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGfront, hGregion, hGPL, hnewmap,
    hrim, hnewpath, hrimpoint, hnewimage, hvertexcharts, hedgecharts, relation⟩

end Geometry.OriginalPLTower
end
