-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.ZMod
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.FinitePLMarkedCycle
section
/-!
# Select the actual image cycle with the original mark and subgroup

Construct the complete image graph from the original closed PL
interval. Map its actual edge paths into the original marked space
and retain the given basepoint whisker throughout the strict walk
reduction. No graph, image walk or excluded simple loop is a premise.
See Stallings, section 2.A.2, p. 11, and Dehn derivation 024.
-/

set_option autoImplicit false

open Set

namespace Path

variable {E : Type*} [TopologicalSpace E]

/-- The exact closed interval formula is a loop in its entire
original image, based at its literal zero value.
See Dehn 024, sections 1--2. -/
def imageIntervalLoop (f : ℝ → E) (hc : ContinuousOn f (Icc (0 : ℝ) 1))
    (hclosed : f 1 = f 0) :
    Path (⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩ :
      f '' Icc (0 : ℝ) 1) ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩ :=
  (intervalIn _ f hc (fun _ hx => mem_image_of_mem f hx)).cast rfl
    (Subtype.ext hclosed.symm)

end Path

namespace SimpleGraph.Walk

private theorem realizePath_copy {V X : Type*} [TopologicalSpace X] {G : SimpleGraph V}
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v u' v' : V} (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    realizePath a edge (w.copy hu hv) =
      (realizePath a edge w).cast (congrArg a hu.symm) (congrArg a hv.symm) := by
  subst u'
  subst v'
  rfl

private theorem realizePath_map {V X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : SimpleGraph V} (a : V → X)
    (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    (F : C(X, Y)) {u v : V} (w : G.Walk u v) :
    (realizePath a edge w).map F.continuous =
      realizePath (F ∘ a) (fun h => (edge h).map F.continuous) w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    change ((edge h).trans (realizePath a edge w)).map F.continuous = _
    rw [Path.map_trans, ih]
    rfl

end SimpleGraph.Walk

namespace Geometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The actual closed PL rim and its original marked-space map
produce a simple cycle with a retained original basepoint whisker
and exclusion from the same subgroup. The entire finite graph is
constructed from the literal image. See Stallings p. 11 and Dehn024. -/
theorem FinitePiecewiseAffineOn.exists_excluded_marked_image_cycle
    {f : ℝ → E} (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (hclosed : f 1 = f 0) (j : C(f '' Icc (0 : ℝ) 1, X)) {b : X}
    (p : Path b (j ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩))
    (J : Subgroup (FundamentalGroup X b))
    (houtside : p.whiskeredLoopClass
      ((Path.imageIntervalLoop f hf.continuousOn hclosed).map j.continuous) ∉ J) :
    ∃ (K : SimplicialComplex ℝ E) (hspace : K.space = f '' Icc (0 : ℝ) 1)
      (G : C(K.space, X)),
      (∀ x : K.space, G x = j (Homeomorph.setCongr hspace x)) ∧
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∃ (v : K.vertices) (c : K.vertexAbstractComplex.edgeGraph.Walk v v)
        (q : Path b (G ⟨v, K.vertices_subset_space v.property⟩)),
        c.IsCycle ∧ q.whiskeredLoopClass
          ((K.geometricWalkPath c).map G.continuous) ∉ J := by
  classical
  obtain ⟨K, hzero, hone, hm, hK, hspace, hdim, w, hw⟩ := hf.exists_image_graph_walk
  let H := Homeomorph.setCongr hspace
  let G : C(K.space, X) := j.comp ⟨H, H.continuous⟩
  let a : K.vertices → K.space := fun v => ⟨v, K.vertices_subset_space v.property⟩
  have hend : (⟨f 1, hone⟩ : K.vertices) = ⟨f 0, hzero⟩ := Subtype.ext hclosed
  let W := w.copy rfl hend
  have hcopy : K.geometricWalkPath W =
      (K.geometricWalkPath w).cast rfl (congrArg a hend.symm) :=
    SimpleGraph.Walk.realizePath_copy a (fun h => K.geometricEdgePath h) w rfl hend
  have hloop : (K.geometricWalkPath W).Homotopic
      ((Path.intervalIn K.space f hf.continuousOn hm).cast rfl
        (congrArg a hend.symm)) := by
    rw [hcopy]
    exact hw.pathCast rfl (congrArg a hend.symm)
  have hmap := hloop.map G
  have hsame :
      (((Path.intervalIn K.space f hf.continuousOn hm).cast rfl
        (congrArg a hend.symm)).map G.continuous) =
      (Path.imageIntervalLoop f hf.continuousOn hclosed).map j.continuous := by
    apply Path.ext
    funext z
    rfl
  rw [hsame] at hmap
  have hclass : p.whiskeredLoopClass ((K.geometricWalkPath W).map G.continuous) =
      p.whiskeredLoopClass
        ((Path.imageIntervalLoop f hf.continuousOn hclosed).map j.continuous) :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
      (((Path.Homotopic.refl p).hcomp hmap).hcomp (Path.Homotopic.refl p.symm)))
  have hW : p.whiskeredLoopClass
      (SimpleGraph.Walk.realizePath (G ∘ a)
        (fun h => (K.geometricEdgePath h).map G.continuous) W) ∉ J := by
    rw [← SimpleGraph.Walk.realizePath_map a (fun h => K.geometricEdgePath h) G W]
    exact hclass.symm ▸ houtside
  have hreverse {u v : K.vertices} (h : K.vertexAbstractComplex.edgeGraph.Adj u v) :
      ((K.geometricEdgePath h.symm).map G.continuous).Homotopic
        ((K.geometricEdgePath h).map G.continuous).symm := by
    rw [K.geometricEdgePath_symm h, Path.map_symm]
  obtain ⟨v, c, q, hc, hout⟩ := SimpleGraph.Walk.exists_excluded_realized_cycle
    (G ∘ a) (fun h => (K.geometricEdgePath h).map G.continuous) hreverse J W p hW
  refine ⟨K, hspace, G, fun _ => rfl, hK, hdim, v, c, q, hc, ?_⟩
  rw [← SimpleGraph.Walk.realizePath_map a (fun h => K.geometricEdgePath h) G c] at hout
  exact hout

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Coordinates.SquareRimCoordinates
section
/-!
# Exact quarter coordinates of the single fixed square rim loop

Unfold the actual balanced concatenation and its four original
segments. The formulas retain every quarter endpoint and the fixed
basepoint. See Wall derivation007, section1, and Dehn020.
-/

set_option autoImplicit false

open Set Metric
open scoped unitInterval

namespace PoincareMT.M76.Wall

open Dehn

local notation "V2" => (Fin 2 → ℝ)

private theorem edge_zero_coordinates (t : unitInterval) :
    (squareRimEdge 0 t : V2) = ![-1 + 2 * (t : ℝ), -1] := by
  change Path.segment (![-1, -1] : V2) ![1, -1] t = _
  ext i
  fin_cases i <;>
    simp [Path.segment_apply, AffineMap.lineMap_apply_module] <;> ring

private theorem edge_one_coordinates (t : unitInterval) :
    (squareRimEdge 1 t : V2) = ![1, -1 + 2 * (t : ℝ)] := by
  change Path.segment (![1, -1] : V2) ![1, 1] t = _
  ext i
  fin_cases i
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring

private theorem edge_two_coordinates (t : unitInterval) :
    (squareRimEdge 2 t : V2) = ![1 - 2 * (t : ℝ), 1] := by
  change Path.segment (![1, 1] : V2) ![-1, 1] t = _
  ext i
  fin_cases i
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]

private theorem edge_three_coordinates (t : unitInterval) :
    (squareRimEdge 3 t : V2) = ![-1, 1 - 2 * (t : ℝ)] := by
  change Path.segment (![-1, 1] : V2) ![-1, -1] t = _
  ext i
  fin_cases i
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring

/-- The literal fixed loop has these four original affine formulas
on its quarter intervals. The branch endpoints agree exactly.
See Wall007, section1. -/
theorem squareRimLoop_coordinates (t : unitInterval) :
    (squareRimLoop t : V2) =
      if (t : ℝ) ≤ 1 / 4 then ![-1 + 8 * (t : ℝ), -1]
      else if (t : ℝ) ≤ 1 / 2 then ![1, -3 + 8 * (t : ℝ)]
      else if (t : ℝ) ≤ 3 / 4 then ![5 - 8 * (t : ℝ), 1]
      else ![-1, 7 - 8 * (t : ℝ)] := by
  by_cases hq : (t : ℝ) ≤ 1 / 4
  · have hh : (t : ℝ) ≤ 1 / 2 := by linarith
    have hi : 2 * (t : ℝ) ≤ 1 / 2 := by linarith
    let s : unitInterval := ⟨2 * t, ⟨by linarith [t.property.1], by linarith⟩⟩
    let r : unitInterval := ⟨2 * s, ⟨by dsimp [s]; linarith [t.property.1],
      by dsimp [s]; linarith⟩⟩
    have hout : squareRimLoop t = ((squareRimEdge 0).trans (squareRimEdge 1)) s :=
      (Path.trans_apply _ _ t).trans (dif_pos hh)
    have hin : ((squareRimEdge 0).trans (squareRimEdge 1)) s = squareRimEdge 0 r :=
      (Path.trans_apply _ _ s).trans (dif_pos hi)
    have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
    rw [if_pos hq, hval, edge_zero_coordinates]
    ext i
    fin_cases i
    · change -1 + 2 * (2 * (2 * (t : ℝ))) = -1 + 8 * (t : ℝ)
      ring
    · rfl
  · by_cases hh : (t : ℝ) ≤ 1 / 2
    · have hi : ¬2 * (t : ℝ) ≤ 1 / 2 := by linarith
      let s : unitInterval := ⟨2 * t, ⟨by linarith [t.property.1], by linarith⟩⟩
      let r : unitInterval := ⟨2 * s - 1,
        ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩⟩
      have hout : squareRimLoop t = ((squareRimEdge 0).trans (squareRimEdge 1)) s :=
        (Path.trans_apply _ _ t).trans (dif_pos hh)
      have hin : ((squareRimEdge 0).trans (squareRimEdge 1)) s = squareRimEdge 1 r :=
        (Path.trans_apply _ _ s).trans (dif_neg hi)
      have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
      rw [if_neg hq, if_pos hh, hval, edge_one_coordinates]
      ext i
      fin_cases i
      · rfl
      · change -1 + 2 * (2 * (2 * (t : ℝ)) - 1) = -3 + 8 * (t : ℝ)
        ring
    · by_cases hthree : (t : ℝ) ≤ 3 / 4
      · have hi : 2 * (t : ℝ) - 1 ≤ 1 / 2 := by linarith
        let s : unitInterval := ⟨2 * t - 1,
          ⟨by linarith, by linarith [t.property.2]⟩⟩
        let r : unitInterval := ⟨2 * s,
          ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩⟩
        have hout : squareRimLoop t = ((squareRimEdge 2).trans (squareRimEdge 3)) s :=
          (Path.trans_apply _ _ t).trans (dif_neg hh)
        have hin : ((squareRimEdge 2).trans (squareRimEdge 3)) s = squareRimEdge 2 r :=
          (Path.trans_apply _ _ s).trans (dif_pos hi)
        have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
        rw [if_neg hq, if_neg hh, if_pos hthree, hval, edge_two_coordinates]
        ext i
        fin_cases i
        · change 1 - 2 * (2 * (2 * (t : ℝ) - 1)) = 5 - 8 * (t : ℝ)
          ring
        · rfl
      · have hi : ¬2 * (t : ℝ) - 1 ≤ 1 / 2 := by linarith
        let s : unitInterval := ⟨2 * t - 1,
          ⟨by linarith, by linarith [t.property.2]⟩⟩
        let r : unitInterval := ⟨2 * s - 1,
          ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [t.property.2]⟩⟩
        have hout : squareRimLoop t = ((squareRimEdge 2).trans (squareRimEdge 3)) s :=
          (Path.trans_apply _ _ t).trans (dif_neg hh)
        have hin : ((squareRimEdge 2).trans (squareRimEdge 3)) s = squareRimEdge 3 r :=
          (Path.trans_apply _ _ s).trans (dif_neg hi)
        have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
        rw [if_neg hq, if_neg hh, if_neg hthree, hval, edge_three_coordinates]
        ext i
        fin_cases i
        · rfl
        · change 1 - 2 * (2 * (2 * (t : ℝ) - 1) - 1) = 7 - 8 * (t : ℝ)
          ring

end PoincareMT.M76.Wall
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.SquareRimFinitePL
section
/-!
# The fixed balanced square rim has its literal finite PL formula

The four actual quarter formulas give a finite PL scalar path on
the whole unit interval. Composing an original finite PL rim map
therefore produces precisely its original once-around path, with
both endpoints and all four quarter joins retained.
See Dehn derivation 024, section 1, and Stallings p. 11.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- The total scalar formula agrees with the one fixed rim loop
on its whole original unit interval. See Dehn 024, section 1. -/
noncomputable def squareRimParameter (t : ℝ) : V2 :=
  (squareRimLoop.extend t : V2)

/-- On the whole unit interval, the scalar formula retains the
literal value of the fixed balanced loop. See Dehn 024, section 1. -/
theorem squareRimParameter_apply (t : unitInterval) :
    squareRimParameter t = (squareRimLoop t : V2) :=
  congrArg Subtype.val (Path.extend_extends' squareRimLoop t)

private theorem finitePL_affine_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : ℝ →ᴬ[ℝ] E) (l u : ℝ) :
    FinitePiecewiseAffineOn A (Icc l u) := by
  classical
  let H : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {AffineMap.const ℝ ℝ l - AffineMap.id ℝ ℝ,
      AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ u}
  have hrep : Icc l u = {t | ∀ B ∈ H, B t ≤ 0} := by
    ext t
    simp [H]
  obtain ⟨K, hK, hspace⟩ := isCompact_Icc.exists_finite_triangulation_of_halfspaces H hrep
  exact ⟨K, hK, hspace, K.affineOnFaces_affine A⟩

/-- The literal four-quarter square-rim map is finite PL on the
entire unit interval, including every common endpoint.
See Dehn 024, section 1, using Wall007's checked quarter formulas. -/
theorem finitePiecewiseAffineOn_squareRimParameter :
    FinitePiecewiseAffineOn squareRimParameter (Icc (0 : ℝ) 1) := by
  let S (i : Fin 4) := Icc ((i : ℝ) / 4) (((i : ℝ) + 1) / 4)
  let A (i : Fin 4) : ℝ →ᴬ[ℝ] V2 :=
    (ContinuousAffineMap.lineMap (squareRimVertex i : V2) (squareRimVertex (i + 1) : V2)).comp
      ((4 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (i : ℝ))
  have hformula (i : Fin 4) : EqOn squareRimParameter (A i) (S i) := by
    intro t ht
    have hi : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hnonneg : (0 : ℝ) ≤ i := by positivity
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      change (i : ℝ) / 4 ≤ t ∧ t ≤ ((i : ℝ) + 1) / 4 at ht
      constructor <;> linarith
    rw [squareRimParameter_apply ⟨t, ht01⟩, Wall.squareRimLoop_coordinates]
    change (if t ≤ 1 / 4 then ![-1 + 8 * t, -1]
      else if t ≤ 1 / 2 then ![1, -3 + 8 * t]
      else if t ≤ 3 / 4 then ![5 - 8 * t, 1]
      else ![-1, 7 - 8 * t]) =
        AffineMap.lineMap (squareRimVertex i : V2) (squareRimVertex (i + 1) : V2)
          (4 * t - (i : ℝ))
    fin_cases i <;> norm_num [S] at ht
    all_goals
      split_ifs <;> ext j <;> fin_cases j <;>
        norm_num [squareRimVertex, Fin.add_def, AffineMap.lineMap_apply_module] <;> linarith
  have hcover : (⋃ i : Fin 4, S i) = Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_iUnion, S, mem_Icc, Fin.exists_fin_succ, Fin.exists_fin_zero,
      Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    norm_num
    constructor
    · rintro (h | h | h | h) <;> constructor <;> linarith
    · intro h
      by_cases hq : t ≤ 1 / 4
      · exact Or.inl ⟨h.1, hq⟩
      · by_cases hh : t ≤ 1 / 2
        · exact Or.inr (Or.inl ⟨by linarith, hh⟩)
        · by_cases hthree : t ≤ 3 / 4
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hthree⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h.2⟩))
  rw [← hcover]
  exact FinitePiecewiseAffineOn.iUnion fun i =>
    (finitePL_affine_Icc (A i) _ _).congr (hformula i).symm

/-- Composing an actual finite PL rim formula with the fixed loop
gives a finite PL interval formula with exactly the original
pointwise values. See Dehn 024, section 1. -/
theorem finitePL_squareRim_composition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : V2 → E} (hf : FinitePiecewiseAffineOn f Q) :
    FinitePiecewiseAffineOn (f ∘ squareRimParameter) (Icc (0 : ℝ) 1) ∧
      ∀ t : unitInterval, (f ∘ squareRimParameter) t = f (squareRimLoop t) := by
  refine ⟨hf.comp finitePiecewiseAffineOn_squareRimParameter (fun t _ => ?_), ?_⟩
  · exact (squareRimLoop.extend t).property
  · intro t
    exact congrArg f (squareRimParameter_apply t)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.MarkedSquareImageCycle
section
/-!
# The actual square rim gives the excluded marked image cycle

Use the one fixed square parametrization, its entire finite PL image,
and the original marked-space map. Endpoint transport only changes
the displayed path endpoints; the pointwise rim and the class at
the original basepoint remain unchanged. See Stallings p. 11 and
Dehn derivation 024, sections 1--4.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The entire original finite PL square rim produces its actual
image graph and an excluded simple cycle in the unchanged marked
space. Its original based path class is preserved exactly.
See Stallings p. 11 and Dehn024, sections 1--4. -/
theorem exists_marked_square_image_cycle {a : V2 → E}
    (ha : FinitePiecewiseAffineOn a Q) (gamma : C(Q, X))
    (j : C(a '' Q, X))
    (hj : ∀ x : Q, j ⟨a x, mem_image_of_mem a x.property⟩ = gamma x)
    {b : X} (p : Path b (gamma squareRimBase))
    (J : Subgroup (FundamentalGroup X b))
    (houtside : p.whiskeredLoopClass (squareRimLoop.map gamma.continuous) ∉ J) :
    ∃ (K : SimplicialComplex ℝ E) (himage : K.space ⊆ a '' Q) (G : C(K.space, X)),
      K.space = (a ∘ squareRimParameter) '' Icc (0 : ℝ) 1 ∧
      (∀ x : K.space, G x = j ⟨x, himage x.property⟩) ∧
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∃ (v : K.vertices) (c : K.vertexAbstractComplex.edgeGraph.Walk v v)
        (q : Path b (G ⟨v, K.vertices_subset_space v.property⟩)),
        c.IsCycle ∧ q.whiskeredLoopClass
          ((K.geometricWalkPath c).map G.continuous) ∉ J := by
  classical
  let f := a ∘ squareRimParameter
  obtain ⟨hf, hformula⟩ := finitePL_squareRim_composition ha
  have hclosed : f 1 = f 0 := by
    have hzero := hformula (0 : unitInterval)
    have hone := hformula (1 : unitInterval)
    simp only [Set.Icc.coe_zero, Path.source] at hzero
    simp only [Set.Icc.coe_one, Path.target] at hone
    exact hone.trans hzero.symm
  have himageQ : f '' Icc (0 : ℝ) 1 ⊆ a '' Q := by
    rintro _ ⟨t, _, rfl⟩
    exact mem_image_of_mem a (squareRimLoop.extend t).property
  let inc : C(f '' Icc (0 : ℝ) 1, a '' Q) :=
    ⟨fun z => ⟨z, himageQ z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let jI : C(f '' Icc (0 : ℝ) 1, X) := j.comp inc
  have hvalue (t : unitInterval) :
      jI ⟨f t, mem_image_of_mem f t.property⟩ = gamma (squareRimLoop t) := by
    change j ⟨f t, himageQ (mem_image_of_mem f t.property)⟩ = _
    have heq : (⟨f t, himageQ (mem_image_of_mem f t.property)⟩ : a '' Q) =
        ⟨a (squareRimLoop t), mem_image_of_mem a (squareRimLoop t).property⟩ :=
      Subtype.ext (hformula t)
    rw [heq]
    exact hj (squareRimLoop t)
  have hbase :
      jI ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩ =
        gamma squareRimBase := by
    simpa only [Set.Icc.coe_zero, Path.source] using hvalue (0 : unitInterval)
  let pI := p.cast rfl hbase
  have hloop : (Path.imageIntervalLoop f hf.continuousOn hclosed).map jI.continuous =
      (squareRimLoop.map gamma.continuous).cast hbase hbase := by
    apply Path.ext
    funext t
    exact hvalue t
  have hclass : pI.whiskeredLoopClass
      ((Path.imageIntervalLoop f hf.continuousOn hclosed).map jI.continuous) =
        p.whiskeredLoopClass (squareRimLoop.map gamma.continuous) := by
    rw [hloop]
    rfl
  obtain ⟨K, hspace, G, hG, hK, hdim, v, c, q, hc, hout⟩ :=
    hf.exists_excluded_marked_image_cycle hclosed jI pI J (hclass.symm ▸ houtside)
  have himage : K.space ⊆ a '' Q := hspace.subset.trans himageQ
  refine ⟨K, himage, G, hspace, ?_, hK, hdim, v, c, q, hc, hout⟩
  intro x
  rw [hG x]
  rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.OriginalEdgeComponent
section
/-!
# Full original subcomplex of an actual edge-graph component

The selected component retains its original vertices and all incident
cofaces. In particular its vertex links are the complete original
links. See Dehn derivation 019 and Putman, The Classification of
Surfaces, Theorem 5.1, pp. 15--16.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- Keep exactly the original vertices in this actual edge component.
See Dehn derivation 019. -/
def edgeComponentComplex (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    SimplicialComplex ℝ E := K.vertexSubcomplex (Subtype.val '' C.supp)

/-- The component is a literal subcomplex of the original complex.
See Dehn derivation 019. -/
theorem edgeComponentComplex_le (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    K.edgeComponentComplex C ≤ K := K.vertexSubcomplex_le _

/-- Component membership of an original vertex is exactly its
membership in the actual graph component. See Dehn derivation 019. -/
theorem edgeComponentComplex_vertex_iff
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) (p : K.vertices) :
    p.val ∈ (K.edgeComponentComplex C).vertices ↔ p ∈ C.supp := by
  rw [edgeComponentComplex, K.vertexSubcomplex_vertices]
  simp only [mem_inter_iff, p.property, true_and, Subtype.val_injective.mem_set_image]

/-- Any two original vertices of one original face belong to the
same actual edge component. See Dehn derivation 019. -/
theorem edge_component_face_vertex
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    {t : Finset E} (ht : t ∈ K.faces) {p q : K.vertices}
    (hp : p.val ∈ t) (hq : q.val ∈ t) (hpC : p ∈ C.supp) : q ∈ C.supp := by
  by_cases hpq : p = q
  · exact hpq ▸ hpC
  · apply C.mem_supp_of_adj_mem_supp hpC
    refine ⟨hpq, ?_⟩
    change ({p, q} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
    apply K.down_closed ht
      (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩)
    exact Finset.insert_nonempty _ _

/-- Every original coface of a retained nonempty face is retained.
No incident triangle is discarded at the component boundary.
See Dehn derivation 019. -/
theorem edgeComponentComplex_coface
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    {s t : Finset E} (hs : s ∈ (K.edgeComponentComplex C).faces)
    (ht : t ∈ K.faces) (hst : s ⊆ t) : t ∈ (K.edgeComponentComplex C).faces := by
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs.1
  obtain ⟨p0, hpC, hpp⟩ := hs.2 p hps
  have hp0t : p0.val ∈ t := hpp.symm ▸ hst hps
  refine ⟨ht, ?_⟩
  intro q hqt
  have hqK : q ∈ K.vertices := K.down_closed ht
    (Finset.singleton_subset_iff.mpr hqt) (Finset.singleton_nonempty q)
  exact ⟨⟨q, hqK⟩, K.edge_component_face_vertex C ht hp0t hqt hpC, rfl⟩

/-- The entire coface set, at every cardinality, is unchanged for
a retained original face. See Dehn derivation 019. -/
theorem edgeComponentComplex_cofaces
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    {s : Finset E} (hs : s ∈ (K.edgeComponentComplex C).faces) (n : ℕ) :
    {t : Finset E | t ∈ (K.edgeComponentComplex C).faces ∧ t.card = n ∧ s ⊆ t} =
      {t : Finset E | t ∈ K.faces ∧ t.card = n ∧ s ⊆ t} := by
  ext t
  constructor
  · intro ht
    exact ⟨ht.1.1, ht.2⟩
  · intro ht
    exact ⟨K.edgeComponentComplex_coface C hs ht.1 ht.2.2, ht.2⟩

/-- Full original purity descends by taking the same actual coface.
See Dehn derivation 019. -/
theorem edgeComponentComplex_pure
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) {n : ℕ}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n) :
    ∀ s ∈ (K.edgeComponentComplex C).faces,
      ∃ t ∈ (K.edgeComponentComplex C).faces, s ⊆ t ∧ t.card = n := by
  intro s hs
  obtain ⟨t, ht, hst, hcard⟩ := hpure s hs.1
  exact ⟨t, K.edgeComponentComplex_coface C hs ht hst, hst, hcard⟩

/-- The full link of a retained original vertex is unchanged as an
actual geometric complex. See Dehn derivation 019. -/
theorem edgeComponentComplex_vertex_link
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    {p : E} (hp : p ∈ (K.edgeComponentComplex C).vertices) :
    (K.edgeComponentComplex C).faceLink {p} = K.faceLink {p} := by
  apply SimplicialComplex.ext
  ext t
  change (t ∈ (K.edgeComponentComplex C).faces ∧ Disjoint {p} t ∧
      {p} ∪ t ∈ (K.edgeComponentComplex C).faces) ↔
    (t ∈ K.faces ∧ Disjoint {p} t ∧ {p} ∪ t ∈ K.faces)
  constructor
  · intro ht
    exact ⟨ht.1.1, ht.2.1, ht.2.2.1⟩
  · intro ht
    have hcoface : {p} ∪ t ∈ (K.edgeComponentComplex C).faces :=
      K.edgeComponentComplex_coface C hp ht.2.2 Finset.subset_union_left
    have htC : t ∈ (K.edgeComponentComplex C).faces :=
      (K.edgeComponentComplex C).down_closed hcoface Finset.subset_union_right
        (K.nonempty_of_mem_faces ht.1)
    exact ⟨htC, ht.2.1, hcoface⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.AffineZeroCrossing
section
/-!
# The unique affine-zero crossing of an edge

An edge with endpoints on opposite sides of an affine zero
plane has one crossing point in its open segment. Uniqueness
holds on the entire affine line. See Alexander 1924, p. 6 and
M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The totalized affine zero-crossing formula on an ordered
pair of endpoints. Geometric use requires distinct endpoint
heights. See Alexander p. 6 and M76 derivation 93. -/
noncomputable def zeroCrossing (A : E →ᵃ[ℝ] ℝ) (u v : E) : E :=
  lineMap u v (-A u / (A v - A u))

/-- The crossing lies on the zero level when endpoint heights
differ. See Alexander p. 6 and M76 derivation 93. -/
theorem zeroCrossing_apply (A : E →ᵃ[ℝ] ℝ) {u v : E} (h : A u ≠ A v) :
    A (A.zeroCrossing u v) = 0 := by
  rw [zeroCrossing, apply_lineMap, lineMap_apply_ring']
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm), neg_add_cancel]

/-- Opposite strict signs put the zero crossing in the open
edge. See Alexander p. 6 and M76 derivation 93. -/
theorem zeroCrossing_mem_openSegment (A : E →ᵃ[ℝ] ℝ) {u v : E}
    (hu : A u < 0) (hv : 0 < A v) : A.zeroCrossing u v ∈ openSegment ℝ u v := by
  apply lineMap_mem_openSegment
  have hgap : 0 < A v - A u := by linarith
  exact ⟨div_pos (neg_pos.mpr hu) hgap, (div_lt_one hgap).mpr (by linarith)⟩

/-- A nonconstant affine height has at most one zero on an
affine line. See Alexander p. 6 and M76 derivation 93. -/
theorem eq_zeroCrossing_of_mem_affineSpan (A : E →ᵃ[ℝ] ℝ) {u v x : E}
    (h : A u ≠ A v) (hx : x ∈ affineSpan ℝ ({u, v} : Set E)) (hAx : A x = 0) :
    x = A.zeroCrossing u v := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [apply_lineMap, lineMap_apply_ring'] at hAx
  have ht : t = -A u / (A v - A u) := by
    apply (eq_div_iff (sub_ne_zero.mpr h.symm)).mpr
    linarith
  rw [zeroCrossing, ht]

/-- An edge with opposite strict endpoint signs meets the
zero level in precisely one point. See Alexander p. 6 and M76
derivation 93. -/
theorem convexHull_pair_inter_zero (A : E →ᵃ[ℝ] ℝ) {u v : E}
    (hu : A u < 0) (hv : 0 < A v) :
    convexHull ℝ ({u, v} : Set E) ∩ {x | A x = 0} = {A.zeroCrossing u v} := by
  have hne : A u ≠ A v := ne_of_lt (hu.trans hv)
  ext x
  constructor
  · intro hx
    exact A.eq_zeroCrossing_of_mem_affineSpan hne (convexHull_subset_affineSpan _ hx.1) hx.2
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    refine ⟨?_, A.zeroCrossing_apply hne⟩
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ u v (A.zeroCrossing_mem_openSegment hu hv)

/-- A finite edge straddles the zero level if its endpoints
can be ordered with negative then positive height.
See Alexander p. 6 and M76 derivation 93. -/
def StraddlesZero (A : E →ᵃ[ℝ] ℝ) (e : Finset E) : Prop :=
  ∃ u v, A u < 0 ∧ 0 < A v ∧ (e : Set E) = {u, v}

/-- Every straddling edge has a unique actual zero point in
its geometric carrier. See Alexander p. 6 and M76 derivation 93. -/
theorem StraddlesZero.existsUnique (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.StraddlesZero e) : ∃! x, x ∈ convexHull ℝ (e : Set E) ∧ A x = 0 := by
  obtain ⟨u, v, hu, hv, he⟩ := he
  have hset : convexHull ℝ (e : Set E) ∩ {x | A x = 0} = {A.zeroCrossing u v} := by
    rw [he]
    exact A.convexHull_pair_inter_zero hu hv
  refine ⟨A.zeroCrossing u v, ?_, ?_⟩
  · change A.zeroCrossing u v ∈ convexHull ℝ (e : Set E) ∩ {x | A x = 0}
    rw [hset]
    exact mem_singleton _
  · intro x hx
    exact mem_singleton_iff.mp (hset ▸ hx)

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.RegularEdgeCrossing
section
/-!
# Distinct crossing edges give distinct geometric points

The intersection law of a geometric complex prevents different
edges from sharing a regular zero point. This realizes the
vertices of Alexander's regular section graph. See Alexander
1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A strictly straddling edge has exactly two vertices.
See Alexander p. 6 and M76 derivation 93. -/
theorem StraddlesZero.card (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.StraddlesZero e) : e.card = 2 := by
  classical
  obtain ⟨u, v, hu, hv, he⟩ := he
  have hefin : e = {u, v} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_pair] using he
  rw [hefin]
  exact Finset.card_pair (fun h => by subst v; exact hu.not_gt hv)

/-- The unique geometric crossing point of a strictly
straddling finite edge. See Alexander p. 6 and M76 derivation 93. -/
noncomputable def straddlingPoint (A : E →ᵃ[ℝ] ℝ) (e : Finset E)
    (he : A.StraddlesZero e) : E :=
  (StraddlesZero.existsUnique A he).exists.choose

/-- The chosen crossing lies in the actual edge hull and on
the zero level. See Alexander p. 6 and M76 derivation 93. -/
theorem straddlingPoint_mem (A : E →ᵃ[ℝ] ℝ) (e : Finset E)
    (he : A.StraddlesZero e) :
    A.straddlingPoint e he ∈ convexHull ℝ (e : Set E) ∧ A (A.straddlingPoint e he) = 0 :=
  (StraddlesZero.existsUnique A he).exists.choose_spec

end AffineMap

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A zero point common to two geometric edges at a regular
level forces the edges to agree. See Alexander p. 6 and M76
derivation 93. -/
theorem eq_edges_of_regular_zero_point (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) {e f : Finset E}
    (he : e ∈ K.faces) (hf : f ∈ K.faces) (hecard : e.card = 2) (hfcard : f.card = 2)
    {x : E} (hxe : x ∈ convexHull ℝ (e : Set E))
    (hxf : x ∈ convexHull ℝ (f : Set E)) (hAx : A x = 0) : e = f := by
  classical
  by_contra hne
  have hx : x ∈ convexHull ℝ ((e ∩ f : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull he hf]
    exact ⟨hxe, hxf⟩
  have hneinter : e ∩ f ≠ e := by
    intro hi
    have hef : e ⊆ f := hi ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hef (by omega))
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hneinter⟩)
  have hpos := (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)).card_pos
  have hcard : (e ∩ f).card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hve : v ∈ e := Finset.inter_subset_left (by rw [hv]; exact Finset.mem_singleton_self v)
  have hvK : v ∈ K.vertices := K.down_closed he (Finset.singleton_subset_iff.mpr hve)
    (Finset.singleton_nonempty v)
  rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
  exact hreg v hvK (hx ▸ hAx)

/-- The vertices of the strict crossing-edge graph have
distinct geometric realization points at a regular level.
See Alexander p. 6 and M76 derivation 93. -/
theorem straddlingPoint_injective (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) :
    Function.Injective (fun e : {e : Finset E | e ∈ K.faces ∧ A.StraddlesZero e} =>
      A.straddlingPoint e.val e.property.2) := by
  intro e f hef
  change A.straddlingPoint e.val e.property.2 = A.straddlingPoint f.val f.property.2 at hef
  apply Subtype.ext
  have he := A.straddlingPoint_mem e.val e.property.2
  have hf := A.straddlingPoint_mem f.val f.property.2
  apply K.eq_edges_of_regular_zero_point A hreg e.property.1 f.property.1
    (AffineMap.StraddlesZero.card A e.property.2) (AffineMap.StraddlesZero.card A f.property.2)
    he.1
  · rw [hef]
    exact hf.1
  · exact he.2

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.StrictCrossingPointIncidence
section
/-!
# Strict crossing points at exceptional levels

The endpoints of a strictly crossing edge have nonzero heights,
even when other original vertices lie in the plane. Geometric
intersection then separates crossing labels from each other and
from all original vertices. See Alexander 1924, pp. 6--8 and
M76 derivation 146.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every endpoint of a strictly crossing edge has nonzero
height. No assertion about other vertices is needed.
See Alexander p. 6 and M76 derivation 146. -/
theorem StraddlesZero.ne_zero {A : E →ᵃ[ℝ] ℝ} {e : Finset E}
    (he : A.StraddlesZero e) {v : E} (hv : v ∈ e) : A v ≠ 0 := by
  obtain ⟨u, w, hu, hw, heq⟩ := he
  have hv' : v ∈ ({u, w} : Set E) := heq ▸ hv
  rcases hv' with rfl | rfl
  · exact hu.ne
  · exact hw.ne'

end AffineMap

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A zero point of a strict crossing edge cannot also lie on
a different geometric edge. Regularity away from the crossing
edge is unnecessary. See Alexander p. 6 and derivation 146. -/
theorem eq_edge_of_straddling_zero_point (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {e f : Finset E}
    (he : e ∈ K.faces) (hf : f ∈ K.faces) (hAe : A.StraddlesZero e)
    (hfcard : f.card = 2) {x : E}
    (hxe : x ∈ convexHull ℝ (e : Set E))
    (hxf : x ∈ convexHull ℝ (f : Set E)) (hAx : A x = 0) : e = f := by
  classical
  have hecard := AffineMap.StraddlesZero.card A hAe
  by_contra hne
  have hx : x ∈ convexHull ℝ ((e ∩ f : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull he hf]
    exact ⟨hxe, hxf⟩
  have hneinter : e ∩ f ≠ e := by
    intro hi
    exact hne (Finset.eq_of_subset_of_card_le
      (hi ▸ Finset.inter_subset_right) (by omega))
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hneinter⟩)
  have hpos := (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)).card_pos
  have hcard : (e ∩ f).card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hve : v ∈ e := Finset.inter_subset_left (by rw [hv]; exact Finset.mem_singleton_self v)
  rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
  exact hAe.ne_zero hve (hx ▸ hAx)

/-- Strict crossing labels realize injectively at arbitrary
levels, including exceptional levels through other vertices.
See Alexander pp. 6--8 and M76 derivation 146. -/
theorem straddlingPoint_injective_without_regularity (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) :
    Function.Injective (fun e : {e : Finset E | e ∈ K.faces ∧ A.StraddlesZero e} =>
      A.straddlingPoint e.val e.property.2) := by
  intro e f hef
  change A.straddlingPoint e.val e.property.2 = A.straddlingPoint f.val f.property.2 at hef
  apply Subtype.ext
  have he := A.straddlingPoint_mem e.val e.property.2
  have hf := A.straddlingPoint_mem f.val f.property.2
  exact K.eq_edge_of_straddling_zero_point A e.property.1 f.property.1 e.property.2
    (AffineMap.StraddlesZero.card A f.property.2) he.1 (by rw [hef]; exact hf.1) he.2

/-- A strict geometric crossing is never an original vertex,
including a possible exceptional zero vertex. See Alexander
pp. 6--8 and M76 derivation 146. -/
theorem straddlingPoint_ne_vertex (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    {e : Finset E} (he : e ∈ K.faces) (hAe : A.StraddlesZero e)
    {q : E} (hq : q ∈ K.vertices) : A.straddlingPoint e hAe ≠ q := by
  intro hpq
  have hp := A.straddlingPoint_mem e hAe
  rw [hpq] at hp
  exact hAe.ne_zero ((K.vertex_mem_convexHull_iff hq he).mp hp.1) hp.2

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.ZeroApexSlice
section
/-!
# Slicing a cone through its zero-height apex

The zero slice retains the apex even when the base slice is
empty. This gives the exceptional triangle sections used in
Alexander 1924, pp. 6--8. See M76 derivation 146.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Intersecting a convex cone from a zero-height apex with the
zero plane is the convex hull of that apex and the base slice.
The base, and its slice, may be empty. No independence is needed.
See Alexander pp. 6--8 and M76 derivation 146. -/
theorem convexHull_insert_inter_zero_of_zero (A : E →ᵃ[ℝ] ℝ)
    {q : E} (hq : A q = 0) (s : Set E) :
    convexHull ℝ (insert q s) ∩ {x | A x = 0} =
      convexHull ℝ (insert q (convexHull ℝ s ∩ {x | A x = 0})) := by
  by_cases hs : s.Nonempty
  · apply Subset.antisymm
    · rintro x ⟨hx, hAx⟩
      rw [convexHull_insert hs] at hx
      obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
      have haq : a = q := mem_singleton_iff.mp ha
      subst a
      rw [segment_eq_image_lineMap] at hxy
      obtain ⟨t, ht, rfl⟩ := hxy
      change A (lineMap q y t) = 0 at hAx
      have hz : t * A y = 0 := by
        simpa only [A.apply_lineMap, hq, lineMap_apply_ring', sub_zero, add_zero] using hAx
      rcases mul_eq_zero.mp hz with ht0 | hy0
      · subst t
        simpa only [lineMap_apply_zero] using
          (subset_convexHull ℝ _ (mem_insert q (convexHull ℝ s ∩ {x | A x = 0})))
      · exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_insert _ _))
          (subset_convexHull ℝ _ (mem_insert_of_mem q
            (show y ∈ convexHull ℝ s ∩ {x | A x = 0} from ⟨hy, hy0⟩)))
          (lineMap_mem_segment ℝ q y ht)
    · apply convexHull_min
      · intro x hx
        rcases mem_insert_iff.mp hx with rfl | hx
        · exact ⟨subset_convexHull ℝ _ (mem_insert _ _), hq⟩
        · exact ⟨convexHull_mono (subset_insert q s) hx.1, hx.2⟩
      · exact (convex_convexHull ℝ _).inter ((convex_singleton (0 : ℝ)).affine_preimage A)
  · have hs0 : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp only [hs0, convexHull_empty, empty_inter, insert_empty_eq, convexHull_singleton]
    ext x
    constructor
    · exact fun hx => hx.1
    · rintro rfl
      exact ⟨mem_singleton _, hq⟩

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.OneSidedSimplexSlice
section
/-!
# Slicing a simplex with one vertex on the other side

With one positive apex and all remaining vertices negative,
the zero slice is exactly the convex hull of the edge crossings.
No affine independence is needed for this convex identity.
See Alexander 1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem weighted_zeroCrossing (A : E →ᵃ[ℝ] ℝ) {u v : E} (w : ℝ)
    (hu : A u < 0) (hv : 0 < A v) :
    (w * (A v - A u) / A v) • A.zeroCrossing u v =
      w • u + (-w * A u / A v) • v := by
  have hgap : A v - A u ≠ 0 := ne_of_gt (by linarith)
  simp only [zeroCrossing, lineMap_apply_module, smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp [hgap, hv.ne']
    ring
  · congr 1
    field_simp [hgap, hv.ne']

/-- The zero slice of a finite convex hull with one positive
apex is the hull of its negative-to-positive edge crossings.
The set of negative vertices can be empty. See Alexander p. 6
and M76 derivation 93. -/
theorem convexHull_insert_inter_zero (A : E →ᵃ[ℝ] ℝ) (s : Finset E) {v : E}
    (hs : ∀ u ∈ s, A u < 0) (hv : 0 < A v) :
    convexHull ℝ (insert v (s : Set E)) ∩ {x | A x = 0} =
      convexHull ℝ ((fun u => A.zeroCrossing u v) '' (s : Set E)) := by
  classical
  have hvs : v ∉ s := fun h => (hs v h).not_gt hv
  apply Subset.antisymm
  · rintro x ⟨hx, hAx⟩
    change A x = 0 at hAx
    have hxt : x ∈ convexHull ℝ ((insert v s : Finset E) : Set E) := by
      simpa only [Finset.coe_insert] using hx
    obtain ⟨w, hw, hsum, hval⟩ := Finset.mem_convexHull'.mp hxt
    have hheight := (insert v s).map_affineCombination (fun u : E => u) w hsum A
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
      Function.comp_apply, smul_eq_mul, hval, hAx] at hheight
    have hsum' : w v + ∑ u ∈ s, w u = 1 := by
      simpa only [Finset.sum_insert hvs] using hsum
    have hheight' : w v * A v + ∑ u ∈ s, w u * A u = 0 := by
      simpa only [Finset.sum_insert hvs] using hheight.symm
    let k : E → ℝ := fun u => w u * (A v - A u) / A v
    have hksum : ∑ u ∈ s, k u = 1 := by
      simp only [k, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      apply (div_eq_one_iff_eq hv.ne').mpr
      nlinarith [hsum', hheight']
    have hvsum : (∑ u ∈ s, -w u * A u / A v) = w v := by
      simp only [neg_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
      apply (div_eq_iff hv.ne').mpr
      linarith
    apply mem_convexHull_of_exists_fintype (fun u : s => k u)
      (fun u : s => A.zeroCrossing u v)
    · intro u
      exact div_nonneg (mul_nonneg (hw u (Finset.mem_insert_of_mem u.property))
        (sub_nonneg.mpr ((hs u u.property).le.trans hv.le))) hv.le
    · simpa only [Finset.sum_coe_sort] using hksum
    · intro u
      exact mem_image_of_mem _ u.property
    · change (∑ u : s, k u • A.zeroCrossing u v) = x
      rw [Finset.sum_coe_sort s (fun u => k u • A.zeroCrossing u v)]
      have he : (∑ u ∈ s, k u • A.zeroCrossing u v) =
          (∑ u ∈ s, w u • u) + w v • v := by
        calc
          _ = ∑ u ∈ s, (w u • u + (-w u * A u / A v) • v) :=
            Finset.sum_congr rfl (fun u hu => weighted_zeroCrossing A _ (hs u hu) hv)
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_smul, hvsum]
      rw [he, add_comm]
      simpa only [Finset.sum_insert hvs] using hval
  · apply convexHull_min
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, A.zeroCrossing_apply (ne_of_lt ((hs u hu).trans hv))⟩
      apply convexHull_mono (s := ({u, v} : Set E)) (by
        intro y hy
        rcases hy with rfl | rfl
        · exact mem_insert_of_mem _ hu
        · exact mem_insert _ _)
      rw [convexHull_pair]
      exact openSegment_subset_segment ℝ u v (A.zeroCrossing_mem_openSegment (hs u hu) hv)
    · exact (convex_convexHull ℝ _).inter ((convex_singleton (0 : ℝ)).affine_preimage A)

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.BichromaticTriangle
section
/-!
# Crossing edges in a two-colored triangle

A triangle containing one edge of opposite colors has exactly
one other such edge. Two distinct edges determine their common
triangle. These are the local incidence facts for the regular
surface sections in Alexander 1924, p. 6; see M76 derivation 93.
-/

set_option autoImplicit false

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A two-vertex edge whose endpoints have different colors.
See Alexander p. 6 and M76 derivation 93. -/
def IsBichromaticPair (c : V → Bool) (e : Finset V) : Prop :=
  ∃ x y, c x ≠ c y ∧ e = {x, y}

/-- Opposite colors ensure two distinct endpoints.
See Alexander p. 6 and M76 derivation 93. -/
theorem IsBichromaticPair.card {c : V → Bool} {e : Finset V}
    (he : IsBichromaticPair c e) : e.card = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := he
  exact card_pair (fun h => hxy (congrArg c h))

/-- Two different edges of a triangle have the whole triangle
as their union. See Alexander p. 6 and M76 derivation 93. -/
theorem union_eq_triangle {e f t : Finset V} (he : e.card = 2) (hf : f.card = 2)
    (ht : t.card = 3) (het : e ⊆ t) (hft : f ⊆ t) (hne : e ≠ f) : e ∪ f = t := by
  have hfne : ¬f ⊆ e := by
    intro hfe
    exact hne (eq_of_subset_of_card_le hfe (by omega)).symm
  have hes : e ⊂ e ∪ f := ssubset_iff_subset_ne.mpr ⟨subset_union_left, by
    intro heq
    exact hfne (heq.symm ▸ subset_union_right)⟩
  have hcard := card_lt_card hes
  exact eq_of_subset_of_card_le (union_subset het hft) (by omega)

private theorem other_bichromaticPair_in_triple (c : V → Bool) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcolor : c x ≠ c y) (hcz : c z = c x) :
    ∃! f : Finset V, IsBichromaticPair c f ∧ f ⊆ {x, y, z} ∧ f ≠ {x, y} := by
  refine ⟨{z, y}, ⟨⟨z, y, by simpa only [hcz] using hcolor, rfl⟩, ?_, ?_⟩, ?_⟩
  · simp [insert_subset_iff]
  · intro heq
    have hz : z ∈ ({x, y} : Finset V) := heq ▸ mem_insert_self z {y}
    simp only [mem_insert, mem_singleton] at hz
    exact hz.elim (Ne.symm hxz) (Ne.symm hyz)
  · rintro f ⟨⟨u, v, huv, rfl⟩, hf, hne⟩
    have hu : u = x ∨ u = y ∨ u = z := by
      simpa only [mem_insert, mem_singleton] using hf (mem_insert_self u {v})
    have hv : v = x ∨ v = y ∨ v = z := by
      simpa only [mem_insert, mem_singleton] using hf (mem_insert_of_mem (mem_singleton_self v))
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, pair_comm]

/-- A crossing edge of a triangle has exactly one different
crossing edge in that triangle. No geometric assumption is
needed. See Alexander p. 6 and M76 derivation 93. -/
theorem IsBichromaticPair.existsUnique_other {c : V → Bool} {e t : Finset V}
    (he : IsBichromaticPair c e) (ht : t.card = 3) (het : e ⊆ t) :
    ∃! f : Finset V, IsBichromaticPair c f ∧ f ⊆ t ∧ f ≠ e := by
  have hdiff : (t \ e).card = 1 := by
    rw [card_sdiff_of_subset het, ht, he.card]
  obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
  have hzt : z ∈ t \ e := hz ▸ mem_singleton_self z
  have hte : t = insert z e := by
    rw [← union_sdiff_of_subset het, hz, union_singleton]
  obtain ⟨x, y, hcolor, rfl⟩ := he
  have hxy : x ≠ y := fun h => hcolor (congrArg c h)
  have hxz : x ≠ z := by
    intro heq
    exact (mem_sdiff.mp hzt).2 (heq ▸ mem_insert_self x {y})
  have hyz : y ≠ z := by
    intro heq
    exact (mem_sdiff.mp hzt).2 (heq ▸ mem_insert_of_mem (mem_singleton_self y))
  have hcolors : c z = c x ∨ c z = c y := by
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all
  rcases hcolors with hzcolor | hzcolor
  · have htxyz : t = {x, y, z} := by
      rw [hte]
      ext v
      simp only [mem_insert, mem_singleton]
      tauto
    simpa only [← htxyz] using
      other_bichromaticPair_in_triple c hxy hxz hyz hcolor hzcolor
  · have htyxz : t = {y, x, z} := by
      rw [hte]
      ext v
      simp only [mem_insert, mem_singleton]
      tauto
    rw [pair_comm x y]
    simpa only [← htyxz] using
      other_bichromaticPair_in_triple c hxy.symm hyz hxz hcolor.symm hzcolor

/-- Once two different crossing edges of a triangle are
known, every crossing edge in that triangle is one of them.
See Alexander p. 6 and M76 derivation 93. -/
theorem IsBichromaticPair.eq_or_eq_of_subset_triangle {c : V → Bool} {e f g t : Finset V}
    (he : IsBichromaticPair c e) (hf : IsBichromaticPair c f)
    (hg : IsBichromaticPair c g) (ht : t.card = 3)
    (het : e ⊆ t) (hft : f ⊆ t) (hgt : g ⊆ t) (hne : e ≠ f) : g = e ∨ g = f := by
  by_cases hge : g = e
  · exact Or.inl hge
  · exact Or.inr ((he.existsUnique_other ht het).unique
      ⟨hg, hgt, hge⟩ ⟨hf, hft, hne.symm⟩)

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.CrossingPointSigns
section
/-!
# Sign conventions for geometric crossing points

Strict zero straddling is exactly bichromatic incidence at a
regular level. Reversing the height leaves the geometric point
unchanged. See Alexander 1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The strict straddling condition is unchanged by reversing
the height and the endpoint order. See Alexander p. 6 and M76
derivation 93. -/
theorem straddlesZero_neg_iff (A : E →ᵃ[ℝ] ℝ) (e : Finset E) :
    (-A).StraddlesZero e ↔ A.StraddlesZero e := by
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    refine ⟨v, u, ?_, ?_, he.trans (Set.pair_comm _ _)⟩
    · exact neg_pos.mp hv
    · exact neg_neg_iff_pos.mp hu
  · rintro ⟨u, v, hu, hv, he⟩
    exact ⟨v, u, neg_neg_of_pos hv, neg_pos.mpr hu, he.trans (Set.pair_comm _ _)⟩

/-- The selected crossing equals the explicit line formula
for any strictly ordered pair of endpoints. See Alexander
p. 6 and M76 derivation 93. -/
theorem straddlingPoint_eq_zeroCrossing (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.StraddlesZero e) {u v : E} (hu : A u < 0) (hv : 0 < A v)
    (heq : (e : Set E) = {u, v}) : A.straddlingPoint e he = A.zeroCrossing u v := by
  have hp := A.straddlingPoint_mem e he
  apply A.eq_zeroCrossing_of_mem_affineSpan (ne_of_lt (hu.trans hv))
  · apply convexHull_subset_affineSpan
    rw [← heq]
    exact hp.1
  · exact hp.2

/-- Reversing the height preserves the actual crossing point.
See Alexander p. 6 and M76 derivation 93. -/
theorem straddlingPoint_neg (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.StraddlesZero e) (hne : (-A).StraddlesZero e) :
    (-A).straddlingPoint e hne = A.straddlingPoint e he := by
  apply (StraddlesZero.existsUnique A he).unique
  · have hp := (-A).straddlingPoint_mem e hne
    exact ⟨hp.1, neg_eq_zero.mp hp.2⟩
  · exact A.straddlingPoint_mem e he

variable [DecidableEq E]

/-- Away from zero-valued vertices, geometric straddling is
exactly a two-color crossing edge. See Alexander p. 6 and M76
derivation 93. -/
theorem straddlesZero_iff_bichromatic (A : E →ᵃ[ℝ] ℝ) (e : Finset E)
    (hreg : ∀ u ∈ e, A u ≠ 0) :
    A.StraddlesZero e ↔ e.IsBichromaticPair (fun u => decide (0 < A u)) := by
  classical
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    refine ⟨u, v, by simp [not_lt.mpr hu.le, hv], ?_⟩
    exact Finset.coe_injective (by simpa only [Finset.coe_pair] using he)
  · rintro ⟨u, v, hcolor, rfl⟩
    have hu0 := hreg u (Finset.mem_insert_self _ _)
    have hv0 := hreg v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_cases hu : 0 < A u <;> by_cases hv : 0 < A v
    · exact (hcolor (by simp [hu, hv])).elim
    · refine ⟨v, u, lt_of_le_of_ne (le_of_not_gt hv) hv0, hu, ?_⟩
      simpa only [Finset.coe_pair] using Set.pair_comm u v
    · exact ⟨u, v, lt_of_le_of_ne (le_of_not_gt hu) hu0, hv, Finset.coe_pair⟩
    · exact (hcolor (by simp [hu, hv])).elim

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.TriangleZeroSlice
section
/-!
# Exact segments in regular triangle sections

A nonempty zero section of a triangle avoiding zero vertices is
the segment between its two crossing edges. The assertion does
not require affine independence; the complex intersection law
later supplies distinct geometric endpoints. See Alexander 1924,
p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A zero point in a convex hull of nonzero-height vertices
requires vertices with both strict signs. See Alexander p. 6
and M76 derivation 93. -/
theorem exists_opposite_vertices_of_regular_zero (A : E →ᵃ[ℝ] ℝ) {s : Set E}
    (hreg : ∀ u ∈ s, A u ≠ 0) {x : E} (hx : x ∈ convexHull ℝ s) (hAx : A x = 0) :
    ∃ u ∈ s, ∃ v ∈ s, A u < 0 ∧ 0 < A v := by
  have hneg : ∃ u ∈ s, A u < 0 := by
    by_contra hn
    have hpos : ∀ u ∈ s, 0 < A u := fun u hu =>
      lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨u, hu, h⟩)) (hreg u hu).symm
    have hh : 0 < A x := convexHull_min hpos ((convex_Ioi (0 : ℝ)).affine_preimage A) hx
    exact (hAx ▸ hh).false
  have hpos : ∃ v ∈ s, 0 < A v := by
    by_contra hp
    have hneg : ∀ u ∈ s, A u < 0 := fun u hu =>
      lt_of_le_of_ne (le_of_not_gt (fun h => hp ⟨u, hu, h⟩)) (hreg u hu)
    have hh : A x < 0 := convexHull_min hneg ((convex_Iio (0 : ℝ)).affine_preimage A) hx
    exact (hAx ▸ hh).false
  obtain ⟨u, hu, hAu⟩ := hneg
  obtain ⟨v, hv, hAv⟩ := hpos
  exact ⟨u, hu, v, hv, hAu, hAv⟩

/-- With two negative vertices and one positive vertex, the
triangle section is the segment between their edge crossings.
See Alexander p. 6 and M76 derivation 93. -/
theorem convexHull_insert_pair_inter_zero (A : E →ᵃ[ℝ] ℝ) {u w v : E}
    (hu : A u < 0) (hw : A w < 0) (hv : 0 < A v) :
    convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = 0} =
      segment ℝ (A.zeroCrossing u v) (A.zeroCrossing w v) := by
  classical
  have hs : ∀ z ∈ ({u, w} : Finset E), A z < 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu
    · exact Finset.mem_singleton.mp hz ▸ hw
  simpa only [Finset.coe_pair, Set.image_pair, convexHull_pair] using
    A.convexHull_insert_inter_zero {u, w} hs hv

private theorem exists_edges_of_two_negative (A : E →ᵃ[ℝ] ℝ) {u w v : E}
    (huw : u ≠ w) (hu : A u < 0) (hw : A w < 0) (hv : 0 < A v)
    {t : Finset E} (ht : (t : Set E) = insert v {u, w}) :
    ∃ (e f : Finset E) (he : A.StraddlesZero e) (hf : A.StraddlesZero f),
      e ⊆ t ∧ f ⊆ t ∧ e ≠ f ∧
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} =
          segment ℝ (A.straddlingPoint e he) (A.straddlingPoint f hf) := by
  classical
  have he : A.StraddlesZero {u, v} := ⟨u, v, hu, hv, Finset.coe_pair⟩
  have hf : A.StraddlesZero {w, v} := ⟨w, v, hw, hv, Finset.coe_pair⟩
  refine ⟨{u, v}, {w, v}, he, hf, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ (t : Set E)
    rw [ht]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    · exact Finset.mem_singleton.mp hz ▸ mem_insert v {u, w}
  · intro z hz
    change z ∈ (t : Set E)
    rw [ht]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    · exact Finset.mem_singleton.mp hz ▸ mem_insert v {u, w}
  · intro heq
    have humem : u ∈ ({w, v} : Finset E) := heq ▸ Finset.mem_insert_self u {v}
    rcases Finset.mem_insert.mp humem with heq | heq
    · exact huw heq
    · have huv : u = v := Finset.mem_singleton.mp heq
      exact (huv ▸ hu).not_gt hv
  · rw [A.straddlingPoint_eq_zeroCrossing he hu hv Finset.coe_pair,
      A.straddlingPoint_eq_zeroCrossing hf hw hv Finset.coe_pair, ht]
    exact A.convexHull_insert_pair_inter_zero hu hw hv

/-- Every nonempty regular triangle section is exactly the
segment joining its two distinct crossing-edge labels.
See Alexander p. 6 and M76 derivation 93. -/
theorem exists_straddling_edges_triangle (A : E →ᵃ[ℝ] ℝ) {t : Finset E}
    (ht : t.card = 3) (hreg : ∀ u ∈ t, A u ≠ 0)
    (hslice : (convexHull ℝ (t : Set E) ∩ {x | A x = 0}).Nonempty) :
    ∃ (e f : Finset E) (he : A.StraddlesZero e) (hf : A.StraddlesZero f),
      e ⊆ t ∧ f ⊆ t ∧ e ≠ f ∧
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} =
          segment ℝ (A.straddlingPoint e he) (A.straddlingPoint f hf) := by
  classical
  obtain ⟨x, hx, hAx⟩ := hslice
  obtain ⟨u, hut, v, hvt, hu, hv⟩ := A.exists_opposite_vertices_of_regular_zero hreg hx hAx
  have huv : u ≠ v := fun h => (h ▸ hu).not_gt hv
  have hpair : ({u, v} : Finset E) ⊆ t :=
    Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hvt⟩
  have hd : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair, ht, Finset.card_pair huv]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd
  have hwt : w ∈ t \ {u, v} := hw ▸ Finset.mem_singleton_self w
  have htw : t = insert w {u, v} := by
    rw [← Finset.union_sdiff_of_subset hpair, hw, Finset.union_singleton]
  have huw : u ≠ w := fun h => (Finset.mem_sdiff.mp hwt).2
    (h ▸ Finset.mem_insert_self u {v})
  have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hwt).2
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  rcases lt_or_gt_of_ne (hreg w (Finset.mem_sdiff.mp hwt).1) with hwneg | hwpos
  · apply exists_edges_of_two_negative A huw hu hwneg hv
    rw [htw, Finset.coe_insert, Finset.coe_pair]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · have htn : (t : Set E) = insert u {v, w} := by
      rw [htw, Finset.coe_insert, Finset.coe_pair]
      ext z
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    obtain ⟨e, f, he, hf, het, hft, hef, hslice⟩ := exists_edges_of_two_negative (-A)
      hvw (neg_neg_of_pos hv) (neg_neg_of_pos hwpos) (neg_pos.mpr hu) htn
    have heA := (A.straddlesZero_neg_iff e).mp he
    have hfA := (A.straddlesZero_neg_iff f).mp hf
    refine ⟨e, f, heA, hfA, het, hft, hef, ?_⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero,
      A.straddlingPoint_neg heA he, A.straddlingPoint_neg hfA hf] using hslice

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineEdgeLevel
section
/-!
# Affine level coordinates along the edges of a triangle

Height-normalized rays give affine paths of edge crossings.
The existing zero-section theorem identifies their entire
triangle section. See Alexander 1924, pp. 6--8 and M76
derivation 160.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The edge direction normalized to have linear height one.
Geometric use requires different endpoint heights.
See M76 derivation 160. -/
noncomputable def heightRay (A : E →ᵃ[ℝ] ℝ) (v u : E) : E :=
  (A u - A v)⁻¹ • (u - v)

/-- A normalized edge ray has linear height one whenever the
endpoint heights differ. See M76 derivation 160. -/
theorem linear_heightRay (A : E →ᵃ[ℝ] ℝ) {v u : E} (h : A u ≠ A v) :
    A.linear (A.heightRay v u) = 1 := by
  have hsub : A.linear (u - v) = A u - A v := A.linearMap_vsub u v
  rw [heightRay, map_smul, hsub]
  change (A u - A v)⁻¹ * (A u - A v) = 1
  exact inv_mul_cancel₀ (sub_ne_zero.mpr h)

/-- The total level-point formula on the line through an
ordered pair of vertices. See M76 derivation 160. -/
noncomputable def edgeLevel (A : E →ᵃ[ℝ] ℝ) (v u : E) (c : ℝ) : E :=
  (c - A v) • A.heightRay v u + v

/-- The normalized formula is the usual affine line parameter.
See Alexander p. 6 and M76 derivation 160. -/
theorem edgeLevel_eq_lineMap (A : E →ᵃ[ℝ] ℝ) (v u : E) (c : ℝ) :
    A.edgeLevel v u c = lineMap v u ((c - A v) / (A u - A v)) := by
  simp only [edgeLevel, heightRay, lineMap_apply_module', div_eq_mul_inv, mul_smul]

/-- The edge-level path has exactly the prescribed height.
See M76 derivation 160. -/
theorem apply_edgeLevel (A : E →ᵃ[ℝ] ℝ) {v u : E} (h : A u ≠ A v) (c : ℝ) :
    A (A.edgeLevel v u c) = c := by
  change A ((c - A v) • A.heightRay v u +ᵥ v) = c
  rw [map_vadd, map_smul, linear_heightRay A h]
  change (c - A v) * 1 + A v = c
  ring

/-- A strictly intermediate height gives an actual open-edge
point. See Alexander p. 6 and M76 derivation 160. -/
theorem edgeLevel_mem_openSegment (A : E →ᵃ[ℝ] ℝ) {v u : E} {c : ℝ}
    (hv : A v < c) (hu : c < A u) : A.edgeLevel v u c ∈ openSegment ℝ v u := by
  rw [edgeLevel_eq_lineMap]
  apply lineMap_mem_openSegment
  have hgap : 0 < A u - A v := sub_pos.mpr (hv.trans hu)
  exact ⟨div_pos (sub_pos.mpr hv) hgap, (div_lt_one hgap).mpr (by linarith)⟩

/-- The section below the two upper vertices and above the
common lower vertex is exactly the segment between the
height-normalized rays. See Alexander p. 6 and derivation 160. -/
theorem triangle_section_eq_edgeLevels (A : E →ᵃ[ℝ] ℝ) {v u w : E} {c : ℝ}
    (hv : A v < c) (hu : c < A u) (hw : c < A w) :
    convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = c} =
      segment ℝ (A.edgeLevel v u c) (A.edgeLevel v w c) := by
  let B : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E c - A
  have hBu : B u < 0 := sub_neg.mpr hu
  have hBw : B w < 0 := sub_neg.mpr hw
  have hBv : 0 < B v := sub_pos.mpr hv
  have heq (z : E) (hz : c < A z) : A.edgeLevel v z c = B.zeroCrossing z v := by
    apply B.eq_zeroCrossing_of_mem_affineSpan (ne_of_lt ((sub_neg.mpr hz).trans hBv))
    · rw [edgeLevel_eq_lineMap, Set.pair_comm]
      exact lineMap_mem_affineSpan_pair _ v z
    · change c - A (A.edgeLevel v z c) = 0
      rw [apply_edgeLevel A (ne_of_gt (hv.trans hz)), sub_self]
  rw [heq u hu, heq w hw]
  convert B.convexHull_insert_pair_inter_zero hBu hBw hBv using 2
  ext x
  change A x = c ↔ c - A x = 0
  exact eq_comm.trans sub_eq_zero.symm

/-- Distinct sides of an independent triangle have distinct
height-normalized rays. See M76 derivation 160. -/
theorem heightRay_ne_of_affineIndependent (A : E →ᵃ[ℝ] ℝ) {v u w : E}
    (hi : AffineIndependent ℝ ![v, u, w]) (hu : A u ≠ A v) :
    A.heightRay v u ≠ A.heightRay v w := by
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ ![v, u, w] 0).mp hi
  let i : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
  let j : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  intro h
  have hij := hlin.eq_of_smul_apply_eq_smul_apply
    (A u - A v)⁻¹ (A w - A v)⁻¹ i j (inv_ne_zero (sub_ne_zero.mpr hu)) h
  have : (1 : Fin 3) = 2 := congrArg Subtype.val hij
  exact (by decide : (1 : Fin 3) ≠ 2) this

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.ResidualLevelScaling
section
/-!
# Common radial scaling of residual vertex levels

Constant-height cones and original positive triangles have
exact sections given by the same homothety about the zero
vertex. See Alexander 1924, pp. 6--8 and M76 derivation 215.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A cone over a nonempty constant positive-height base has
exact homothetic levels, including its collapsed apex and
entire top. No independence is needed. See derivation 215. -/
theorem convexHull_insert_level_homothety (A : E →ᵃ[ℝ] ℝ)
    {q : E} (hq : A q = 0) {s : Set E} (hs : s.Nonempty)
    {β c : ℝ} (hβ : 0 < β) (hAs : ∀ x ∈ s, A x = β) (hc : c ∈ Icc 0 β) :
    convexHull ℝ (insert q s) ∩ {x | A x = c} =
      homothety q (c / β) '' convexHull ℝ s := by
  have hbase (y : E) (hy : y ∈ convexHull ℝ s) : A y = β :=
    convexHull_min hAs ((convex_singleton β).affine_preimage A) hy
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    rw [convexHull_insert hs] at hx
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
    have haq : a = q := mem_singleton_iff.mp ha
    subst a
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨t, _, rfl⟩ := hxy
    change A (lineMap q y t) = c at hAx
    have ht : t = c / β := (eq_div_iff hβ.ne').mpr (by
      simpa only [A.apply_lineMap, hq, hbase y hy, lineMap_apply_ring', sub_zero, add_zero]
        using hAx)
    exact ⟨y, hy, by rw [homothety_eq_lineMap, ← ht]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [homothety_eq_lineMap]
    refine ⟨(convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_insert _ _))
      (convexHull_mono (subset_insert q s) hy)
      (lineMap_mem_segment ℝ q y
        ⟨div_nonneg hc.1 hβ.le, (div_le_one hβ).mpr hc.2⟩), ?_⟩
    change A (lineMap q y (c / β)) = c
    rw [A.apply_lineMap, hq, hbase y hy, lineMap_apply_ring', sub_zero, add_zero,
      div_mul_cancel₀ c hβ.ne']

/-- The actual exceptional residual is a cone over its two
top crossings, so all its closed-slab levels use the same
radial scaling about q. See Alexander p. 8 and derivation 215. -/
theorem zeroApex_residual_level_homothety (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hq : A q = 0) (hw : A w = 0) {β c : ℝ} (hβ : 0 < β) (hβv : β < A v)
    (hc : c ∈ Icc 0 β) :
    convexHull ℝ (insert q ({A.edgeLevel w v β, A.edgeLevel q v β} : Set E)) ∩
        {x | A x = c} =
      homothety q (c / β) '' segment ℝ (A.edgeLevel w v β) (A.edgeLevel q v β) := by
  rw [← convexHull_pair]
  apply A.convexHull_insert_level_homothety hq (by simp) hβ _ hc
  intro x hx
  rcases hx with rfl | rfl
  · exact A.apply_edgeLevel (by rw [hw]; exact (hβ.trans hβv).ne') β
  · exact A.apply_edgeLevel (by rw [hq]; exact (hβ.trans hβv).ne') β

/-- Radial scaling about a zero-height vertex carries every
normalized edge-level point to the new level. The other
vertex height may be zero in this algebraic identity.
See M76 derivation 215. -/
theorem homothety_zero_edgeLevel (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : A q = 0)
    {β : ℝ} (hβ : β ≠ 0) (u : E) (c : ℝ) :
    homothety q (c / β) (A.edgeLevel q u β) = A.edgeLevel q u c := by
  rw [homothety_eq_lineMap, lineMap_apply_module', edgeLevel, edgeLevel, hq, sub_zero,
    sub_zero, add_sub_cancel_right, smul_smul, div_mul_cancel₀ c hβ]

/-- An original triangle with both other vertices above the
slab has every positive slab level given by the common radial
scaling of its top segment. See Alexander pp. 6--8 and
M76 derivation 215. -/
theorem positive_triangle_level_homothety (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) {β c : ℝ} (hβ : 0 < β) (hβu : β < A u) (hβv : β < A v)
    (hc : c ∈ Ioc 0 β) :
    convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = c} =
      homothety q (c / β) ''
        (convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = β}) := by
  rw [A.triangle_section_eq_edgeLevels (by rw [hq]; exact hc.1)
      (hc.2.trans_lt hβu) (hc.2.trans_lt hβv),
    A.triangle_section_eq_edgeLevels (by rwa [hq]) hβu hβv, image_segment,
    A.homothety_zero_edgeLevel hq hβ.ne', A.homothety_zero_edgeLevel hq hβ.ne']

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.TrivialSectionPositiveSlab
section
/-!
# Positive slabs of original faces with trivial zero section

A strict crossing cannot be an original vertex. Thus a face
with trivial zero section can enter the positive slab only
through the exceptional vertex, with all its other vertices
above the slab. Triangle levels then share one radial scaling.
See Alexander 1924, pp. 6--8 and M76 derivation 216.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A positive slab point in a face with trivial zero section
forces that face to contain q and every other vertex to lie
above the slab. The face size is unrestricted. See Alexander
pp. 6--8 and M76 derivation 216. -/
theorem vertex_and_positive_others_of_trivial_section_slab_point
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices)
    {β : ℝ} (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsection : convexHull ℝ (s : Set E) ∩ {z | A z = 0} ⊆ {q})
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) (hxA : A x ∈ Ioc 0 β) :
    q ∈ s ∧ ∀ z ∈ s, z ≠ q → β < A z := by
  classical
  have hpositive : ∃ v ∈ s, 0 < A v := by
    by_contra h
    push Not at h
    have hxnonpos : A x ≤ 0 :=
      convexHull_min h ((convex_Iic (0 : ℝ)).affine_preimage A) hxs
    exact hxA.1.not_ge hxnonpos
  obtain ⟨v, hvs, hv⟩ := hpositive
  have hnotneg (z : E) (hzs : z ∈ s) : ¬A z < 0 := by
    intro hz
    let e : Finset E := {z, v}
    have hes : e ⊆ s := by simp [e, Finset.insert_subset_iff, hzs, hvs]
    have he : e ∈ K.faces := K.down_closed hs hes (by simp [e])
    have hAe : A.StraddlesZero e := ⟨z, v, hz, hv, by simp [e]⟩
    have hp := A.straddlingPoint_mem e hAe
    have hpq : A.straddlingPoint e hAe = q :=
      mem_singleton_iff.mp (hsection ⟨convexHull_mono hes hp.1, hp.2⟩)
    exact K.straddlingPoint_ne_vertex A he hAe hqK hpq
  have hother (z : E) (hz : z ∈ s) (hzq : z ≠ q) : β < A z :=
    (hreg z (K.down_closed hs (Finset.singleton_subset_iff.mpr hz)
      (Finset.singleton_nonempty z)) hzq).resolve_left (hnotneg z hz)
  refine ⟨?_, hother⟩
  by_contra hqs
  have hverts : ∀ z ∈ s, β < A z :=
    fun z hz => hother z hz (fun h => hqs (h ▸ hz))
  have hxabove : β < A x :=
    convexHull_min hverts ((convex_Ioi β).affine_preimage A) hxs
  exact hxabove.not_ge hxA.2

/-- Every unselected original triangle has positive slab levels
given by the common radial scaling of its top level. Empty
triangles and triangles below zero are included. See Alexander
pp. 6--8 and M76 derivation 216. -/
theorem trivial_section_triangle_level_homothety
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) {q : E}
    (hqK : q ∈ K.vertices) (hAq : A q = 0) {β c : ℝ} (hβ : 0 < β)
    (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z)
    {s : Finset E} (hs : s ∈ K.faces) (hsc : s.card = 3)
    (hsection : convexHull ℝ (s : Set E) ∩ {z | A z = 0} ⊆ {q})
    (hc : c ∈ Ioc 0 β) :
    convexHull ℝ (s : Set E) ∩ {x | A x = c} =
      AffineMap.homothety q (c / β) ''
        (convexHull ℝ (s : Set E) ∩ {x | A x = β}) := by
  classical
  by_cases hpos : ∃ x ∈ convexHull ℝ (s : Set E), A x ∈ Ioc 0 β
  · obtain ⟨x, hxs, hxA⟩ := hpos
    obtain ⟨hqs, hother⟩ :=
      K.vertex_and_positive_others_of_trivial_section_slab_point A hqK hreg hs hsection hxs hxA
    have hcard : (s.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqs, hsc]
    obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp hcard
    have hu : u ∈ s.erase q := by rw [huv]; simp
    have hv : v ∈ s.erase q := by rw [huv]; simp
    have hset : (s : Set E) = insert q {u, v} := by
      rw [← Finset.insert_erase hqs, huv]
      simp
    rw [hset]
    exact A.positive_triangle_level_homothety hAq hβ
      (hother u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1)
      (hother v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1) hc
  · have hempty (t : ℝ) (ht : t ∈ Ioc 0 β) :
        convexHull ℝ (s : Set E) ∩ {x | A x = t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hpos
      refine ⟨x, hx.1, ?_⟩
      rw [hx.2]
      exact ht
    rw [hempty c hc, hempty β ⟨hβ, le_rfl⟩, image_empty]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.AlexanderBaseExtremeLevels
section
/-!
# The actual original surface cap at an extreme vertex

Below the next original vertex height, all surface levels are
radial images of one fixed top section. Their full sublevel is
the cone from the extreme vertex to that section. See Alexander
1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem mem_vertices_of_face_member (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {v : E} (hv : v ∈ s) : v ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

/-- A unique zero vertex with every other vertex above a
positive gap gives nonnegative height on the entire original
carrier and exactly that vertex as the zero section. See
Alexander pp. 6--7 and M76 derivation 248. -/
theorem extreme_vertex_zero_section (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    (∀ x ∈ K.space, 0 ≤ A x) ∧ K.space ∩ {x | A x = 0} = {q} := by
  have hverts (v : E) (hv : v ∈ K.vertices) : 0 ≤ A v := by
    by_cases hvq : v = q
    · rw [hvq, hAq]
    · exact (hβ.trans (hgap v hv hvq)).le
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact convexHull_min (fun v hv => hverts v (mem_vertices_of_face_member K hs hv))
      ((convex_Ici (0 : ℝ)).affine_preimage A) hxs
  · apply Subset.antisymm
    · rintro x ⟨hx, hAx⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      have hz := s.mem_convexHull_zero_vertices A
        (fun v hv => hverts v (mem_vertices_of_face_member K hs hv)) hxs hAx
      have hsub : (s : Set E) ∩ {v | A v = 0} ⊆ {q} := by
        rintro v ⟨hv, hAv⟩
        change A v = 0 at hAv
        by_contra hvq
        have hvq' : v ≠ q := fun h => hvq h
        have hh := hgap v (mem_vertices_of_face_member K hs hv) hvq'
        linarith
      simpa only [convexHull_singleton] using convexHull_mono hsub hz
    · rintro x rfl
      exact ⟨vertices_subset_space hqK, hAq⟩

/-- Every positive original surface level below the next
vertex height is the same radial scaling of the complete top
section. See Alexander pp. 6--7 and M76 derivation 248. -/
theorem extreme_vertex_level_homothety (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β c : ℝ} (hβ : 0 < β) (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v)
    (hc : c ∈ Ioc 0 β) :
    K.space ∩ {x | A x = c} = AffineMap.homothety q (c / β) ''
      (K.space ∩ {x | A x = β}) := by
  have hzero := (K.extreme_vertex_zero_section A hqK hAq hβ hgap).2
  have htriangle (s : Finset E) (hs : s ∈ K.faces) (hcard : s.card = 3) :
      convexHull ℝ (s : Set E) ∩ {x | A x = c} =
        AffineMap.homothety q (c / β) ''
          (convexHull ℝ (s : Set E) ∩ {x | A x = β}) := by
    apply K.trivial_section_triangle_level_homothety A hqK hAq hβ
      (fun v hv hvq => Or.inr (hgap v hv hvq)) hs hcard _ hc
    rintro x ⟨hx, hAx⟩
    exact hzero.subset ⟨K.convexHull_subset_space hs hx, hAx⟩
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hxt : x ∈ convexHull ℝ (t : Set E) ∩ {x | A x = c} :=
      ⟨convexHull_mono hst hxs, hAx⟩
    rw [htriangle t ht htc] at hxt
    obtain ⟨y, hy, hxy⟩ := hxt
    exact ⟨y, ⟨K.convexHull_subset_space ht hy.1, hy.2⟩, hxy⟩
  · rintro ⟨y, ⟨hy, hAy⟩, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hyt : y ∈ convexHull ℝ (t : Set E) ∩ {x | A x = β} :=
      ⟨convexHull_mono hst hys, hAy⟩
    have hx := (htriangle t ht htc).symm.subset
      (mem_image_of_mem (AffineMap.homothety q (c / β)) hyt)
    exact ⟨K.convexHull_subset_space ht hx.1, hx.2⟩

/-- Purity ensures a nonempty top section above an extreme
vertex and below all other original vertices. See Alexander
pp. 6--7 and M76 derivation 248. -/
theorem extreme_vertex_top_section_nonempty (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    (K.space ∩ {x | A x = β}).Nonempty := by
  classical
  obtain ⟨s, hs, hsc, hqs⟩ := hpure {q} hqK
  have hq : q ∈ s := hqs (Finset.mem_singleton_self q)
  obtain ⟨v, hvs, hvq⟩ : ∃ v ∈ s, v ≠ q := by
    by_contra! h
    have hsub : s ⊆ {q} := fun v hv => Finset.mem_singleton.mpr (h v hv)
    have hcard := Finset.card_le_card hsub
    simp only [hsc, Finset.card_singleton] at hcard
    omega
  have hβv := hgap v (mem_vertices_of_face_member K hs hvs) hvq
  have hvpos : 0 < A v := hβ.trans hβv
  have hr : β / A v ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hβ.le hvpos.le, (div_le_one hvpos).mpr hβv.le⟩
  refine ⟨AffineMap.lineMap q v (β / A v), ?_, ?_⟩
  · apply K.convexHull_subset_space hs
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hq) (subset_convexHull ℝ _ hvs)
      (lineMap_mem_segment ℝ q v hr)
  · change A (AffineMap.lineMap q v (β / A v)) = β
    rw [A.apply_lineMap, hAq, AffineMap.lineMap_apply_ring', sub_zero, add_zero,
      div_mul_cancel₀ β hvpos.ne']

/-- The complete original surface cap at its minimum is the
actual cone from that vertex to one fixed section below the
next vertex height. See Alexander p. 7 and derivation 248. -/
theorem extreme_vertex_sublevel_eq_convexJoin (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    K.space ∩ {x | A x ≤ β} = convexJoin ℝ {q} (K.space ∩ {x | A x = β}) := by
  obtain ⟨hnonneg, hzero⟩ := K.extreme_vertex_zero_section A hqK hAq hβ hgap
  have htop := K.extreme_vertex_top_section_nonempty hpure A hqK hAq hβ hgap
  ext x
  constructor
  · rintro ⟨hx, hxβ⟩
    by_cases hx0 : A x = 0
    · have hxq : x = q := hzero.subset ⟨hx, hx0⟩
      subst x
      obtain ⟨y, hy⟩ := htop
      exact mem_convexJoin.mpr ⟨q, mem_singleton q, y, hy, left_mem_segment ℝ q y⟩
    · have hc : A x ∈ Ioc 0 β := ⟨lt_of_le_of_ne (hnonneg x hx) (Ne.symm hx0), hxβ⟩
      have hxlevel : x ∈ K.space ∩ {y | A y = A x} := ⟨hx, rfl⟩
      rw [K.extreme_vertex_level_homothety hpure A hqK hAq hβ hgap hc] at hxlevel
      obtain ⟨y, hy, hxy⟩ := hxlevel
      refine mem_convexJoin.mpr ⟨q, mem_singleton q, y, hy, ?_⟩
      rw [← hxy, AffineMap.homothety_eq_lineMap]
      exact lineMap_mem_segment ℝ q y ⟨div_nonneg hc.1.le hβ.le, (div_le_one hβ).mpr hc.2⟩
  · intro hx
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
    have haq : a = q := ha
    subst a
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, hr, rfl⟩ := hxy
    by_cases hr0 : r = 0
    · subst r
      rw [AffineMap.lineMap_apply_zero]
      refine ⟨vertices_subset_space hqK, ?_⟩
      change A q ≤ β
      rw [hAq]
      exact hβ.le
    · have hc : r * β ∈ Ioc 0 β := ⟨mul_pos (lt_of_le_of_ne hr.1 (Ne.symm hr0)) hβ,
        by nlinarith [hr.2]⟩
      have hxlevel : AffineMap.lineMap q y r ∈ K.space ∩ {x | A x = r * β} := by
        rw [K.extreme_vertex_level_homothety hpure A hqK hAq hβ hgap hc]
        refine ⟨y, hy, ?_⟩
        rw [mul_div_cancel_right₀ r hβ.ne', AffineMap.homothety_eq_lineMap]
      exact ⟨hxlevel.1, hxlevel.2.trans_le hc.2⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PureTriangleClosedStar
section
/-!
# Covering a closed vertex star by original triangles

In a pure triangle complex, every closed-star face extends
together with the distinguished vertex to an original triangle.
See Alexander 1924, pp. 6--8 and M76 derivation 217.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]

/-- The closed star in a pure triangle complex is exactly
covered by original triangles containing its vertex, including
all their lower-dimensional faces. See M76 derivation 217. -/
theorem mem_closedStar_space_iff_triangle (K : SimplicialComplex 𝕜 E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) (q x : E) :
    x ∈ (K.closedStar q).space ↔
      ∃ s ∈ K.faces, s.card = 3 ∧ q ∈ s ∧ x ∈ convexHull 𝕜 (s : Set E) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure (insert q s) hs.2
    exact ⟨t, ht, htc, hst (Finset.mem_insert_self _ _),
      convexHull_mono ((Finset.subset_insert q s).trans hst) hxs⟩
  · rintro ⟨s, hs, _, hqs, hxs⟩
    exact mem_space_iff.mpr ⟨s, ⟨hs, by simpa only [Finset.insert_eq_of_mem hqs] using hs⟩, hxs⟩

/-- The actual link in a pure triangle complex is the union
of the opposite faces of original triangles through its
vertex. See Alexander pp. 6--8 and M76 derivation 223. -/
theorem mem_link_space_iff_triangle (K : SimplicialComplex 𝕜 E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) (q x : E) :
    x ∈ (K.link q).space ↔
      ∃ s ∈ K.faces, s.card = 3 ∧ q ∈ s ∧
        x ∈ convexHull 𝕜 ((s : Set E) \ {q}) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure (insert q s) hs.2.2
    refine ⟨t, ht, htc, hst (Finset.mem_insert_self _ _), convexHull_mono ?_ hxs⟩
    intro y hy
    exact ⟨hst (Finset.mem_insert_of_mem hy), fun hyq => hs.2.1 (hyq ▸ hy)⟩
  · rintro ⟨s, hs, hsc, hqs, hxs⟩
    have hcard : (s.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqs, hsc]
    have hne : (s.erase q).Nonempty := Finset.card_pos.mp (by omega)
    refine mem_space_iff.mpr ⟨s.erase q, ?_, ?_⟩
    · exact ⟨K.down_closed hs (Finset.erase_subset _ _) hne, Finset.notMem_erase _ _,
        by simpa only [Finset.insert_erase hqs] using hs⟩
    · simpa only [Finset.coe_erase] using hxs

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.AlexanderBaseLinkSection
section
/-!
# Connectedness of the complete first surface section

The original extreme vertex link projects continuously onto
the whole first section. Its connected edge graph therefore
gives connectedness of that section. See Alexander 1924,
pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A connected actual edge graph gives a path-connected
geometric carrier by following its straight edges and then
joining to points within faces. No finite-face assumption is
needed. See Alexander pp. 6--7 and derivation 248. -/
theorem isPathConnected_space_of_connected_edgeGraph (K : SimplicialComplex ℝ E)
    (hK : K.vertexAbstractComplex.edgeGraph.Connected) : IsPathConnected K.space := by
  have hedge (u v : K.vertices) (h : K.vertexAbstractComplex.edgeGraph.Adj u v) :
      JoinedIn K.space (u : E) (v : E) := by
    have he : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      have hface := h.2
      change ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
        at hface
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using hface
    apply JoinedIn.of_segment_subset
    rw [← convexHull_pair]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using K.convexHull_subset_space he
  have hwalk (u v : K.vertices) (p : K.vertexAbstractComplex.edgeGraph.Walk u v) :
      JoinedIn K.space (u : E) (v : E) := by
    induction p with
    | @nil u => exact JoinedIn.refl (vertices_subset_space u.property)
    | @cons u v w h p ih => exact (hedge u v h).trans ih
  obtain ⟨u⟩ := hK.nonempty
  refine ⟨u, vertices_subset_space u.property, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs
  have hv : v ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
  obtain ⟨p⟩ := hK u ⟨v, hv⟩
  refine (hwalk u ⟨v, hv⟩ p).trans (JoinedIn.of_segment_subset ?_)
  exact ((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hvs) hxs).trans (K.convexHull_subset_space hs)

/-- Every point in an extreme vertex's original link lies
strictly above the chosen first-section plane. See Alexander
pp. 6--7 and derivation 248. -/
theorem extreme_vertex_height_link (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} {β : ℝ}
    (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    ∀ y ∈ (K.link q).space, β < A y := by
  intro y hy
  obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
  apply convexHull_min (s := (s : Set E)) _ ((convex_Ioi β).affine_preimage A) hys
  intro v hv
  exact hgap v (K.down_closed hs.1 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)) (fun hvq => hs.2.1 (hvq ▸ hv))

/-- The complete first section is the radial image of the
original vertex link. This identifies the whole section,
including triangles not initially chosen in the star.
See Alexander pp. 6--7 and derivation 248. -/
theorem extreme_vertex_section_eq_image_link (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    K.space ∩ {x | A x = β} =
      (fun y => AffineMap.lineMap q y (β / A y)) '' (K.link q).space := by
  have hheight := K.extreme_vertex_height_link A hgap
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hxt := convexHull_mono hst hxs
    have hqt : q ∈ t := by
      by_contra hqt
      have hhigh : β < A x := by
        apply convexHull_min (s := (t : Set E)) _ ((convex_Ioi β).affine_preimage A) hxt
        intro v hv
        exact hgap v (K.down_closed ht (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)) (fun hvq => hqt (hvq ▸ hv))
      exact (ne_of_gt hhigh) hAx
    have hcard : (t.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqt, htc]
    have hne : (t.erase q).Nonempty := Finset.card_pos.mp (by omega)
    have hteq : (t : Set E) = insert q (t.erase q : Set E) := by
      rw [← Finset.coe_insert, Finset.insert_erase hqt]
    rw [hteq, convexHull_insert (show (t.erase q : Set E).Nonempty from hne)] at hxt
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hxt
    have haq : a = q := ha
    subst a
    have hylink : y ∈ (K.link q).space := mem_space_iff.mpr
      ⟨t.erase q, ⟨K.down_closed ht (Finset.erase_subset _ _) hne,
        Finset.notMem_erase _ _, by simpa only [Finset.insert_erase hqt] using ht⟩, hy⟩
    have hypos : 0 < A y := hβ.trans (hheight y hylink)
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, _, rfl⟩ := hxy
    have hr : r = β / A y := (eq_div_iff hypos.ne').mpr (by
      simpa only [mem_ofPred_eq, A.apply_lineMap, hAq,
        AffineMap.lineMap_apply_ring', sub_zero, add_zero]
        using hAx)
    exact ⟨y, hylink, by dsimp only; rw [← hr]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    have hypos : 0 < A y := hβ.trans (hheight y hy)
    have hr : β / A y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hβ.le hypos.le, (div_le_one hypos).mpr (hheight y hy).le⟩
    refine ⟨K.convexHull_subset_space hs.2.2 ?_, ?_⟩
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_insert_self q s))
        (convexHull_mono (Finset.subset_insert q s) hys)
        (lineMap_mem_segment ℝ q y hr)
    · change A (AffineMap.lineMap q y (β / A y)) = β
      rw [A.apply_lineMap, hAq, AffineMap.lineMap_apply_ring', sub_zero, add_zero,
        div_mul_cancel₀ β hypos.ne']

variable [FiniteDimensional ℝ E]

/-- The complete first regular section is connected because
the original vertex link is connected and radial projection
is continuous above its positive height gap. See Alexander
pp. 6--7 and derivation 248. -/
theorem isConnected_extreme_vertex_section (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (hgap : ∀ v ∈ K.vertices, v ≠ q → β < A v)
    (hlink : (K.link q).vertexAbstractComplex.edgeGraph.Connected) :
    IsConnected (K.space ∩ {x | A x = β}) := by
  rw [K.extreme_vertex_section_eq_image_link hpure A hAq hβ hgap]
  apply ((K.link q).isPathConnected_space_of_connected_edgeGraph hlink).isConnected.image
    (fun y => AffineMap.lineMap q y (β / A y))
  have hA := A.continuous_of_finiteDimensional.continuousOn (s := (K.link q).space)
  have hdiv : ContinuousOn (fun y => β / A y) (K.link q).space :=
    continuousOn_const.div hA (fun y hy =>
      (hβ.trans (K.extreme_vertex_height_link A hgap y hy)).ne')
  have hcont := (hdiv.smul (continuousOn_id.sub (continuousOn_const (c := q)))).add
    (continuousOn_const (c := q))
  apply hcont.congr
  intro y _
  exact AffineMap.lineMap_apply_module' q y (β / A y)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.OriginalEdgeComponentConnected
section
/-!
# Actual vertex-component coordinates and connected carriers

The literal retained vertices identify the component subcomplex with
the induced original graph component. Actual graph walks and face
segments give a path-connected carrier. See Dehn derivation 019 and
Putman, The Classification of Surfaces, Theorem 5.1, pp. 15--16.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- The retained original vertices are exactly those of the actual
edge-graph component. See Dehn derivation 019. -/
def edgeComponentVertexEquiv (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    (K.edgeComponentComplex C).vertices ≃ C where
  toFun p :=
    ⟨⟨p.val, K.edgeComponentComplex_le C p.property⟩,
      (K.edgeComponentComplex_vertex_iff C
        ⟨p.val, K.edgeComponentComplex_le C p.property⟩).mp p.property⟩
  invFun p := ⟨p.val.val, (K.edgeComponentComplex_vertex_iff C p.val).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual induced component graph maps onto the edge graph of
the retained geometric complex, with every original edge present.
See Dehn derivation 019. -/
def edgeComponentGraphHom (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    C.toSimpleGraph →g (K.edgeComponentComplex C).vertexAbstractComplex.edgeGraph where
  toFun := (K.edgeComponentVertexEquiv C).symm
  map_rel' := by
    intro p q hpq
    refine ⟨?_, ?_⟩
    · intro heq
      exact hpq.1 (congrArg Subtype.val ((K.edgeComponentVertexEquiv C).symm.injective heq))
    · change ({(K.edgeComponentVertexEquiv C).symm p,
          (K.edgeComponentVertexEquiv C).symm q} :
          Finset (K.edgeComponentComplex C).vertices).map
        (Function.Embedding.subtype _) ∈ (K.edgeComponentComplex C).faces
      simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      change ({p.val.val, q.val.val} : Finset E) ∈ (K.edgeComponentComplex C).faces
      have hface := hpq.2
      change ({p.val, q.val} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at hface
      simp only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] at hface
      exact K.edgeComponentComplex_coface C
        ((K.edgeComponentComplex_vertex_iff C p.val).mpr p.property) hface
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))

/-- The actual component edge graph is connected and nonempty.
No separate connectedness premise is needed. See Dehn derivation 019. -/
theorem edgeComponentComplex_connected
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    (K.edgeComponentComplex C).vertexAbstractComplex.edgeGraph.Connected :=
  SimpleGraph.Connected.map (K.edgeComponentGraphHom C)
    (K.edgeComponentVertexEquiv C).symm.surjective C.connected_toSimpleGraph

/-- The complete retained carrier is path connected by its original
edge walks and straight face segments. See Dehn derivation 019. -/
theorem edgeComponentComplex_isPathConnected
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    IsPathConnected (K.edgeComponentComplex C).space :=
  (K.edgeComponentComplex C).isPathConnected_space_of_connected_edgeGraph
    (K.edgeComponentComplex_connected C)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.ConnectedSubsetComponent
section
/-!
# The whole connected rim image lies in one complete original component

All original component carriers form a disjoint cover. Their actual
finite face collections make them closed. Thus a connected original
rim image lies in one entire component, without a connectivity
assumption on the full boundary or its open mark.
See Stallings p. 11 and Dehn derivation 024, section 4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- The actual whole component carriers cover exactly the original
complex carrier. Every original simplex is retained in the component
of any one of its vertices. See Dehn 024, section 4. -/
theorem iUnion_edgeComponentComplex_space :
    (⋃ C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent,
      (K.edgeComponentComplex C).space) = K.space := by
  ext x
  constructor
  · rintro hx
    obtain ⟨C, hC⟩ := mem_iUnion.mp hx
    exact space_subset_of_le (K.edgeComponentComplex_le C) hC
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs
    have hv : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
    let C := K.vertexAbstractComplex.edgeGraph.connectedComponentMk ⟨v, hv⟩
    have hvC : v ∈ (K.edgeComponentComplex C).vertices :=
      (K.edgeComponentComplex_vertex_iff C ⟨v, hv⟩).mpr rfl
    have hsC : s ∈ (K.edgeComponentComplex C).faces :=
      K.edgeComponentComplex_coface C hvC hs (Finset.singleton_subset_iff.mpr hvs)
    exact mem_iUnion.mpr ⟨C, (K.edgeComponentComplex C).convexHull_subset_space hsC hxs⟩

/-- Distinct complete original components have disjoint carriers.
A point in two simplex hulls would give a shared original vertex.
See Dehn 024, section 4. -/
theorem pairwise_disjoint_edgeComponentComplex_space :
    Pairwise (fun C D : K.vertexAbstractComplex.edgeGraph.ConnectedComponent =>
      Disjoint (K.edgeComponentComplex C).space (K.edgeComponentComplex D).space) := by
  intro C D hCD
  apply disjoint_left.mpr
  intro x hxC hxD
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxC
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxD
  have hx := K.inter_subset_convexHull hs.1 ht.1 ⟨hxs, hxt⟩
  obtain ⟨v, hvs, hvt⟩ := convexHull_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨a, haC, hav⟩ := hs.2 v hvs
  obtain ⟨b, hbD, hbv⟩ := ht.2 v hvt
  have hab : a = b := Subtype.ext (hav.trans hbv.symm)
  exact disjoint_left.mp
    (K.vertexAbstractComplex.edgeGraph.pairwise_disjoint_supp_connectedComponent hCD)
    haC (hab.symm ▸ hbD)

/-- The entire connected original rim image belongs to one complete
boundary component. Finiteness and closedness are derived from the
original face collection. See Stallings p. 11 and Dehn024, section 4. -/
theorem exists_edgeComponentComplex_of_isConnected
    (hK : K.faces.Finite) {s : Set E} (hs : IsConnected s) (hsK : s ⊆ K.space) :
    ∃ C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent,
      s ⊆ (K.edgeComponentComplex C).space := by
  let : Finite K.vertices := (K.finite_vertices_of_finite_faces hK).to_subtype
  have hclosed (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
      IsClosed (K.edgeComponentComplex C).space :=
    ((K.edgeComponentComplex C).isCompact_space_of_finite
      (hK.subset (fun _ ht => ht.1))).isClosed
  have hcover : s ⊆ ⋃ C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent,
      (K.edgeComponentComplex C).space := by
    rw [K.iUnion_edgeComponentComplex_space]
    exact hsK
  have hpair : Pairwise (fun C D : K.vertexAbstractComplex.edgeGraph.ConnectedComponent =>
      (K.edgeComponentComplex C).space ∩ (K.edgeComponentComplex D).space ⊆ (∅ : Set E)) :=
    fun _ _ h => (disjoint_iff_inter_eq_empty.mp
      (K.pairwise_disjoint_edgeComponentComplex_space h)).subset
  obtain ⟨C, hC⟩ := hs.exists_closure_subset_of_finite_closed_cover
    (fun C => (K.edgeComponentComplex C).space) hclosed hcover hpair (disjoint_empty s)
  exact ⟨C, subset_closure.trans hC⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.OriginalStageMarkedCycle
section
/-!
# The marked cycle in one whole original terminal boundary component

The original stage supplies the finite PL rim and its literal map
back to the marked boundary. The entire rim image lies in one whole
component of the unchanged boundary complex. The actual simple cycle
retains the original subgroup and basepoint path. See Stallings p. 11
and Dehn derivation 024.
-/

set_option autoImplicit false

open Set Metric Geometry
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {G M ι : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The same original source lift constructs an excluded simple
cycle in one whole boundary component. Every marked value is the
literal original projection of the unchanged inverse model.
See Stallings p. 11 and Dehn024, sections 1--4. -/
theorem Stage.exists_original_marked_cycle (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (Fmark : Set M) (hFmark : Fmark ⊆ frontier R) (gamma : C(Q, Fmark))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (F : st.Carrier → G)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hAK : A ≤ K)
    (H : N ≃ₜ K.space) (hHF : ∀ x : N, (H x : G) = F x)
    (hAs : A.space = F '' frontier N) {base : Fmark}
    (p : Path base (gamma squareRimBase))
    (J : Subgroup (FundamentalGroup Fmark base))
    (houtside : p.whiskeredLoopClass (squareRimLoop.map gamma.continuous) ∉ J) :
    ∃ (L : SimplicialComplex ℝ G) (hLA : L.space ⊆ A.space) (mark : C(L.space, Fmark)),
      L.space = ((F ∘ st.sourceMap) ∘ squareRimParameter) '' Icc (0 : ℝ) 1 ∧
      (∀ x : L.space, (mark x : M) = st.projection
        (H.symm ⟨x, SimplicialComplex.space_subset_of_le hAK (hLA x.property)⟩)) ∧
      L.faces.Finite ∧ (∀ s ∈ L.faces, s.card ≤ 2) ∧
      ∃ (B : A.vertexAbstractComplex.edgeGraph.ConnectedComponent),
        L.space ⊆ (A.edgeComponentComplex B).space ∧
        ∃ (v : L.vertices) (c : L.vertexAbstractComplex.edgeGraph.Walk v v)
          (q : Path base (mark ⟨v, L.vertices_subset_space v.property⟩)),
          c.IsCycle ∧ q.whiskeredLoopClass
            ((L.geometricWalkPath c).map mark.continuous) ∉ J := by
  classical
  obtain ⟨hPL, hA, j, hj⟩ := st.exists_original_marked_rim_model
    hSD hN hDN hNR Fmark hFmark gamma hpair F hFPL K A H hHF hAs
  obtain ⟨L, himage, mark, hspace, hmark, hL, hdim, v, c, q, hc, hout⟩ :=
    exists_marked_square_image_cycle hPL gamma j hj p J houtside
  have hLA : L.space ⊆ A.space := himage.trans hA
  have hconnected : IsConnected L.space := by
    rw [hspace]
    exact (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).image _
      (finitePL_squareRim_composition hPL).1.continuousOn
  obtain ⟨B, hB⟩ := A.exists_edgeComponentComplex_of_isConnected
    (hK.subset hAK) hconnected hLA
  refine ⟨L, hLA, mark, hspace, ?_, hL, hdim, B, hB, v, c, q, hc, hout⟩
  intro x
  obtain ⟨y, hy, hyx⟩ := himage x.property
  have hyS : y ∈ S.space := hSD.symm.subset (sphere_subset_closedBall hy)
  have hyN : st.sourceMap y ∈ N := hDN (mem_image_of_mem st.sourceMap hyS)
  have heq : (⟨(x : G), himage x.property⟩ : (F ∘ st.sourceMap) '' Q) =
      ⟨F (st.sourceMap y), mem_image_of_mem (F ∘ st.sourceMap) hy⟩ :=
    Subtype.ext hyx.symm
  have hback : H.symm
      ⟨(x : G), SimplicialComplex.space_subset_of_le hAK (hLA x.property)⟩ =
        ⟨st.sourceMap y, hyN⟩ := by
    apply H.injective
    rw [H.apply_symm_apply]
    apply Subtype.ext
    rw [hHF]
    exact hyx.symm
  rw [hmark x, heq, hj ⟨y, hy⟩, hback]
  exact ((st.source_eq y hyS).trans (hpair ⟨y, hy⟩)).symm

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.SimplicialCocycleCover
section
/-!
# The actual double cover of a finite edge cocycle

The open stars and literal transition permutations construct a fiber
bundle with its actual topology. Its projection is a Hausdorff double
cover. Connectedness for non-coboundary cocycles is a separate theorem.
See Hatcher, Algebraic Topology, pp. 68--70, and M76 Dehn derivation 005.
-/

set_option autoImplicit false

open Set Topology

namespace FiberBundleCore

/-- A bundle built over a Hausdorff base with Hausdorff fiber has
Hausdorff total space. Same-base points are separated in one actual
trivialization; different-base points are separated by projection.
See Dehn derivation 005. -/
theorem t2SpaceTotal {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [T2Space B] [T2Space F] (Z : FiberBundleCore ι B F) : T2Space Z.TotalSpace := by
  constructor
  intro x y hxy
  by_cases hbase : Z.proj x = Z.proj y
  · let T := Z.localTriv (Z.indexAt (Z.proj x))
    have hx : x ∈ T.source := Z.mem_baseSet_at (Z.proj x)
    have hy : y ∈ T.source := by
      change Z.proj y ∈ Z.baseSet (Z.indexAt (Z.proj x))
      rw [← hbase]
      exact Z.mem_baseSet_at (Z.proj x)
    have hne : T x ≠ T y := fun h => hxy (T.toOpenPartialHomeomorph.injOn hx hy h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨T.source ∩ T ⁻¹' U, T.source ∩ T ⁻¹' V,
      T.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage T.open_source hU,
      T.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage T.open_source hV,
      ⟨hx, hxU⟩, ⟨hy, hyV⟩, ?_⟩
    exact disjoint_left.mpr fun _ hzU hzV => disjoint_left.mp hUV hzU.2 hzV.2
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hbase
    exact ⟨Z.proj ⁻¹' U, Z.proj ⁻¹' V,
      hU.preimage Z.continuous_proj, hV.preimage Z.continuous_proj,
      hxU, hyV, hUV.preimage Z.proj⟩

end FiberBundleCore

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- A literal degree-one mod-two edge cocycle on an actual finite
complex. The equation includes repeated vertices and is required only
on original common faces. See Dehn derivation 005. -/
structure ModTwoEdgeCocycle (A : PreAbstractSimplicialComplex ι) where
  value : ι → ι → ZMod 2
  diagonal : ∀ i, value i i = 0
  compose : ∀ s ∈ A.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
    value i j + value j k = value i k

namespace ModTwoEdgeCocycle

variable {A : PreAbstractSimplicialComplex ι}

/-- A vertex potential on every actual edge, with no constraint on
unused off-edge values. See Dehn derivation 005. -/
def IsCoboundary (c : A.ModTwoEdgeCocycle) : Prop :=
  ∃ a : ι → ZMod 2, ∀ s ∈ A.faces, ∀ i ∈ s, ∀ j ∈ s,
    c.value i j = a i + a j

/-- The actual open-star bundle core with two-point transition
permutations. Its topology is the topology constructed by Mathlib's
bundle core, on the original finite barycentric base.
See Hatcher pp. 68--70 and Dehn derivation 005. -/
noncomputable def bundle (c : A.ModTwoEdgeCocycle) :
    FiberBundleCore ι A.barycentricSpace (ZMod 2) where
  baseSet := A.openVertexStar
  isOpen_baseSet := A.isOpen_openVertexStar
  indexAt q := Classical.choose (A.exists_mem_openVertexStar q)
  mem_baseSet_at q := Classical.choose_spec (A.exists_mem_openVertexStar q)
  coordChange i j _ b := b + c.value i j
  coordChange_self i _ _ b := by rw [c.diagonal i, add_zero]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology : Continuous (fun b : ZMod 2 => b + c.value i j)).comp
      continuous_snd).continuousOn
  coordChange_comp i j k q hq b := by
    obtain ⟨s, hs, hvertices⟩ := A.exists_face_containing_openStars q
    have hc := c.compose s hs i (hvertices i hq.1.1) j (hvertices j hq.1.2)
      k (hvertices k hq.2)
    exact (add_assoc b (c.value i j) (c.value j k)).trans (congrArg (b + ·) hc)

/-- The constructed cocycle projection is an actual covering map.
See Hatcher pp. 68--70 and Dehn derivation 005. -/
theorem isCoveringMap (c : A.ModTwoEdgeCocycle) : IsCoveringMap c.bundle.proj :=
  FiberBundle.isCoveringMap (F := ZMod 2) (E := c.bundle.Fiber)

/-- The complete constructed total space is Hausdorff.
See Dehn derivation 005. -/
instance totalSpaceT2 (c : A.ModTwoEdgeCocycle) : T2Space c.bundle.TotalSpace :=
  c.bundle.t2SpaceTotal

/-- Every entire fiber of the constructed cover has literal set
cardinality two. See Dehn derivation 005. -/
theorem fiber_ncard (c : A.ModTwoEdgeCocycle) (q : A.barycentricSpace) :
    (c.bundle.proj ⁻¹' {q}).ncard = 2 := by
  let H := (c.bundle.localTrivAt q).preimageSingletonHomeomorph
    (c.bundle.mem_baseSet_at q)
  change Nat.card (c.bundle.proj ⁻¹' {q}) = 2
  rw [Nat.card_congr H.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- The original transition formula holds on the full overlap of two
stars for every sheet value. See Dehn derivation 005. -/
theorem trivialization_change (c : A.ModTwoEdgeCocycle) {i j : ι}
    {q : A.barycentricSpace} (hi : q ∈ A.openVertexStar i)
    (hj : q ∈ A.openVertexStar j) (b : ZMod 2) :
    c.bundle.localTriv j ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, b)) =
      (q, b + c.value i j) := by
  obtain ⟨s, hs, hvertices⟩ := A.exists_face_containing_openStars q
  have hc := c.compose s hs i (hvertices i hi)
    (c.bundle.indexAt q) (hvertices _ (c.bundle.mem_baseSet_at q)) j (hvertices j hj)
  change (q, (b + c.value i (c.bundle.indexAt q)) + c.value (c.bundle.indexAt q) j) =
    (q, b + c.value i j)
  rw [add_assoc, hc]

end ModTwoEdgeCocycle

end PreAbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ModTwoCochainIncidence
section
/-!
# Actual finite edge and triangle incidence maps

The coordinate spaces use exactly the original two- and three-vertex
faces. Each triangle boundary has its three original edges, and each
vertex occurs twice in two successive incidence maps. See Hatcher,
Algebraic Topology, pp. 104--107 and 189, and Dehn derivation 007.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

/-- The actual two-element original faces. See Hatcher p. 105 and
Dehn derivation 007. -/
abbrev Edge := {s : Finset ι // s ∈ A.faces ∧ s.card = 2}

/-- The actual three-element original faces. See Hatcher p. 105 and
Dehn derivation 007. -/
abbrev Triangle := {s : Finset ι // s ∈ A.faces ∧ s.card = 3}

open Classical in
/-- A pair in a common original face is itself an original face.
Repeated labels are allowed here. See Dehn derivation 007. -/
theorem pair_mem_faces {s : Finset ι} (hs : s ∈ A.faces)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : {i, j} ∈ A.faces :=
  (A.isRelLowerSet_faces hs).2 (by simpa only [Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using And.intro hi hj) (Finset.insert_nonempty i {j})

open Classical in
/-- The exact original edge determined by two distinct vertices.
See Hatcher p. 105 and Dehn derivation 007. -/
noncomputable def pairEdge (i j : ι) (hface : {i, j} ∈ A.faces) (hne : i ≠ j) : Edge A :=
  ⟨{i, j}, hface, Finset.card_pair hne⟩

/-- Sum the vertex values at the two ends of each actual edge.
See Hatcher pp. 105 and 189 and Dehn derivation 007. -/
noncomputable def vertexCoboundary : (ι → ZMod 2) →ₗ[ZMod 2] (Edge A → ZMod 2) :=
  LinearMap.pi fun e => ∑ i ∈ e.val, LinearMap.proj i

/-- The original vertex-incidence formula, with its actual edge.
See Dehn derivation 007. -/
theorem vertexCoboundary_apply (a : ι → ZMod 2) (e : Edge A) :
    vertexCoboundary A a e = ∑ i ∈ e.val, a i := by
  simp [vertexCoboundary]

open Classical in
/-- The full two-end formula on every actual edge.
See Hatcher p. 105 and Dehn derivation 007. -/
theorem vertexCoboundary_pair (a : ι → ZMod 2) (i j : ι)
    (hface : {i, j} ∈ A.faces) (hne : i ≠ j) :
    vertexCoboundary A a (pairEdge A i j hface hne) = a i + a j := by
  rw [vertexCoboundary_apply]
  simp [pairEdge, hne]

variable [Fintype ι]

open Classical in
/-- All and only the original edges of a given triangle.
See Hatcher p. 105 and Dehn derivation 007. -/
noncomputable def triangleEdges (t : Triangle A) : Finset (Edge A) :=
  Finset.univ.filter (fun e => e.val ⊆ t.val)

/-- Sum the values at all three original edges of each triangle.
See Hatcher pp. 105 and 189 and Dehn derivation 007. -/
noncomputable def edgeCoboundary : (Edge A → ZMod 2) →ₗ[ZMod 2] (Triangle A → ZMod 2) :=
  LinearMap.pi fun t => ∑ e ∈ triangleEdges A t, LinearMap.proj e

/-- The actual triangle-incidence sum.
See Hatcher p. 105 and Dehn derivation 007. -/
theorem edgeCoboundary_apply (z : Edge A → ZMod 2) (t : Triangle A) :
    edgeCoboundary A z t = ∑ e ∈ triangleEdges A t, z e := by
  simp [edgeCoboundary]

omit [Fintype ι] in
open Classical in
private theorem pair_subset_triple_cases {s : Finset ι} {i j k : ι}
    (hcard : s.card = 2) (hsub : s ⊆ {i, j, k}) :
    s = {i, j} ∨ s = {j, k} ∨ s = {i, k} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ ({i, j, k} : Finset ι) := hsub (by rw [hs]; simp)
  have hb : b ∈ ({i, j, k} : Finset ι) := hsub (by rw [hs]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl
  · rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl hs
    · exact Or.inr (Or.inr hs)
  · rcases hb with rfl | rfl | rfl
    · exact Or.inl (hs.trans (Finset.pair_comm _ _))
    · exact (hab rfl).elim
    · exact Or.inr (Or.inl hs)
  · rcases hb with rfl | rfl | rfl
    · exact Or.inr (Or.inr (hs.trans (Finset.pair_comm _ _)))
    · exact Or.inr (Or.inl (hs.trans (Finset.pair_comm _ _)))
    · exact (hab rfl).elim

open Classical in
/-- The full triangle incidence consists of precisely its three
distinct original edges. See Hatcher p. 105 and Dehn derivation 007. -/
theorem triangleEdges_eq_three (t : Triangle A) {i j k : ι}
    (ht : t.val = {i, j, k}) (eij ejk eik : Edge A)
    (hij : eij.val = {i, j}) (hjk : ejk.val = {j, k}) (hik : eik.val = {i, k}) :
    triangleEdges A t = {eij, ejk, eik} := by
  ext e
  simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    rw [ht] at he
    rcases pair_subset_triple_cases e.property.2 he with h | h | h
    · exact Or.inl (Subtype.ext (h.trans hij.symm))
    · exact Or.inr (Or.inl (Subtype.ext (h.trans hjk.symm)))
    · exact Or.inr (Or.inr (Subtype.ext (h.trans hik.symm)))
  · rintro (rfl | rfl | rfl)
    · rw [hij, ht]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · rw [hjk, ht]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · rw [hik, ht]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp

open Classical in
/-- The triangle-incidence sum has its three literal edge values.
The distinctness assumptions concern the actual vertex labels.
See Hatcher p. 105 and Dehn derivation 007. -/
theorem edgeCoboundary_triangle (z : Edge A → ZMod 2) (t : Triangle A) {i j k : ι}
    (ht : t.val = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (eij ejk eik : Edge A)
    (heij : eij.val = {i, j}) (hejk : ejk.val = {j, k}) (heik : eik.val = {i, k}) :
    edgeCoboundary A z t = z eij + z ejk + z eik := by
  have h01 : eij ≠ ejk := by
    intro h
    have hmem := congrArg (fun e : Edge A => i ∈ e.val) h
    simp [heij, hejk, hij, hik] at hmem
  have h02 : eij ≠ eik := by
    intro h
    have hmem := congrArg (fun e : Edge A => j ∈ e.val) h
    simp [heij, heik, hij.symm, hjk] at hmem
  have h12 : ejk ≠ eik := by
    intro h
    have hmem := congrArg (fun e : Edge A => j ∈ e.val) h
    simp [hejk, heik, hij.symm, hjk] at hmem
  rw [edgeCoboundary_apply, triangleEdges_eq_three A t ht eij ejk eik heij hejk heik]
  have he0 : eij ∉ ({ejk, eik} : Finset (Edge A)) := by simp [h01, h02]
  have he1 : ejk ∉ ({eik} : Finset (Edge A)) := by simp [h12]
  rw [Finset.sum_insert he0, Finset.sum_insert he1, Finset.sum_singleton, add_assoc]

/-- The two original incidence maps compose to zero over ZMod 2.
Each triangle contributes each vertex twice, with no omitted face.
See Hatcher Lemma 2.1, p. 105, and Dehn derivation 007. -/
theorem edgeCoboundary_vertexCoboundary (a : ι → ZMod 2) :
    edgeCoboundary A (vertexCoboundary A a) = 0 := by
  classical
  funext t
  obtain ⟨i, j, k, hij, hik, hjk, ht⟩ := Finset.card_eq_three.mp t.property.2
  have hi : i ∈ t.val := by rw [ht]; simp
  have hj : j ∈ t.val := by rw [ht]; simp
  have hk : k ∈ t.val := by rw [ht]; simp
  let eij := pairEdge A i j (pair_mem_faces A t.property.1 hi hj) hij
  let ejk := pairEdge A j k (pair_mem_faces A t.property.1 hj hk) hjk
  let eik := pairEdge A i k (pair_mem_faces A t.property.1 hi hk) hik
  rw [edgeCoboundary_triangle A _ t ht hij hik hjk eij ejk eik rfl rfl rfl,
    vertexCoboundary_pair, vertexCoboundary_pair, vertexCoboundary_pair]
  change (a i + a j) + (a j + a k) + (a i + a k) = 0
  calc
    _ = (a i + a i) + (a j + a j) + (a k + a k) := by ac_rfl
    _ = 0 := by simp only [CharTwo.add_self_eq_zero]

end PreAbstractSimplicialComplex.ModTwoCochains
end
