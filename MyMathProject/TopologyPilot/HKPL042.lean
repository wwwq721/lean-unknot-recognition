-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL034
import MyMathProject.TopologyPilot.HKPL036
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL040
import MyMathProject.TopologyPilot.HKPL041

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryProtectedLinks
section
set_option maxHeartbeats 1200000
/-!
# Actual old protected links from the retained history

The original marked assembly is constructed once. A finite exceptional
target set isolates the selected operation, so every protected zero
point is an old ordinary double point. Complete inverse windows identify
the same double relation independently of the ordering of their sheets.
The centered old axis has two initial affine inverse segments, giving
the whole zero section of the actual protected vertex link. The two
ambient half-boxes give both strict signs on that same old link.
This is the old-link application in Dehn039 and signed-tube Step A.5.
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

set_option maxHeartbeats 1600000 in
-- Keep the actual initial history, operation and inverse-axis calculation in one proof.
/-- The original disk constructs a fixed protected refinement whose
every interior protected zero vertex has exactly two whole link zeros
and both strict height signs. The same refinement and sign margin
precede every motion size. The moved ambient crossed chart remains
separate. See Dehn039 section4. -/
theorem Step.exists_original_protected_link_sections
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
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (initial.map '' D ∩ w.left.source) ↔
                (c (Q y)).2 = 0) ∧
            J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
            0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
            P.space = (w.right.trans Q) ''
              (initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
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
                (∀ x, new.map x = G 1 (initial.map x)) ∧ new.rim = initial.rim ∧
                HEq new.basepath initial.basepath ∧
                (∀ x : Rim, new.map x = initial.map x) ∧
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
  have axis_count (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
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
  have surface_signs (K : SimplicialComplex ℝ V3) (ell : V3 →L[ℝ] ℝ)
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
  obtain ⟨initial, eta, Ks, As, hpath, _, _, _, _, _,
    n, order, Pseq, boundary, Qseq, Bseq, Jseq, Useq, states, motions,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    Z, G, first, E, _, _, _, _, _, _, _, _, _, hE, _, hcross⟩ :=
    step.exists_original_old_crossing_assembly he hF hopen old
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' E
  have hbad : bad.Finite := hE.image _
  refine ⟨initial, eta, hpath, ?_⟩
  intro a b hab haint hpair U hU haU
  let W := U \ (bad \ {lower a})
  have hW : IsOpen W := hU.sdiff (hbad.subset sdiff_subset).isClosed
  have haW : lower a ∈ W := ⟨haU, fun h => h.2 rfl⟩
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQW, hQw, hQPL, hbranches, hplane,
    hJ, _hcv, hJQ, hzeroJ, hρ, hball, _hP, _hP₀, hPs, hP₀s,
    _hbB, _hzeroP, _hq, hqi, hqint, hR₀, hR₀J, hKR, hKs, hqK,
    hK₀K, hK₀s, hL, hLs, hlinks, hwhole, hδ, hmargin, hmotions⟩ :=
    step.exists_original_protected_branch_operation he hF initial a b hab haint hpair hW haW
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
    have hsigns := surface_signs Kshift height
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
    have hzeroCount := axis_count Kshift hKshift hzeroKshift height.toLinearMap
      H hzeroH hHcenter hHinv (fun z hz => and_congr (hparts z hz).1 (hparts z hz).2)
    have hsurface := surface_signs Kshift height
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
    hQw, hQPL, hbranches, hplane, hJ, hJQ, hzeroJ, hρ, hball, hPs, hP₀s, hR₀, hR₀J,
    hKR, hKs, hqK, hqi.mono hKs.subset, hK₀K, hK₀s, hqint, hwhole,
    old_chart, happroach, hcount, hlinks,
    hL, hLs, hδ, hmargin, hmotions⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryInteriorOldGerms
section
set_option maxHeartbeats 1200000
/-!
# Original interior crossing germs inside a boundary repair window

The unique original exceptional value in the window lies on its boundary
plane. Every interior zero-height point therefore uses the actual old
crossing chart from the same face history. Its two branches are matched
with the original repair window on a common neighborhood.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 1600000 in
theorem OriginalGeneralPositionData.boundary_interior_old_chart
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (a : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
    (J K : SimplicialComplex ℝ V3)
    (hJQ : J.space ⊆ Q.target)
    (hQPL : ∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hKs : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space)
    (hplane : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 =>
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (v : V3) (hvK : v ∈ K.space) (hvJ : v ∈ interior J.space)
    (hvpositive : 0 < (c v).1.1) (hvzero : (c v).2 = 0) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      (0 : V3) ∈ T.source ∧ T 0 = 0 ∧ LocallyPiecewiseAffineOn T.symm T.target ∧
      (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔ (T z).1.1 = 0) ∧
      ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0 := by
  classical
  let initial := data.initial
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' data.exceptional
  have hv0 : v ≠ 0 := by
    intro heq
    simp [heq] at hvpositive
  let y := Q.symm v
  have hyQ : y ∈ Q.source := Q.map_target (hJQ (interior_subset hvJ))
  have hQy : Q y = v := Q.right_inv (hJQ (interior_subset hvJ))
  obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (hKs.subset hvK).1
  have hyr : p xr = y := by
    have hxrQ : w.right xr ∈ Q.source := hxr.2
    rw [congrFun w.right_eq xr] at hxrQ
    apply Q.injOn hxrQ hyQ
    change Q (w.right xr) = v at hrv
    rw [congrFun w.right_eq xr] at hrv
    exact hrv.trans hQy.symm
  have hleft : y ∈ p '' (initial.map '' D ∩ w.left.source) :=
    (hplane y hyQ).mpr (by rw [hQy]; exact ⟨hvpositive.le, hvzero⟩)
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
  have hnotE : ((al : V2), (ar : V2)) ∉ data.exceptional := by
    intro hmem
    have hybad : y ∈ bad := ⟨((al : V2), (ar : V2)), hmem, hlower⟩
    have hycenter : y = lower a := hbad y hyQ hybad
    exact hv0 (hQy.symm.trans ((congrArg Q hycenter).trans hQzero))
  obtain ⟨a', b', w', c', T, horder, ha', hb', hyT, _hTinside, hTzero,
    hTPL, _hTbranches, _hTwhole, hTleft, hTright⟩ :=
    data.crossings al ar hlar (hlower.trans hupper.symm) hnotE Q.source Q.open_source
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
  let V₀ := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
    (w.right.target ∩ w.right.symm ⁻¹' right.source)
  have hV₀ : IsOpen V₀ := (w.left.symm.isOpen_inter_preimage left.open_source).inter
    (w.right.symm.isOpen_inter_preimage right.open_source)
  have hyV₀ : y ∈ V₀ := by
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
  let V := V₀ ∩ (Q.source ∩ Q ⁻¹' {x | 0 < (c x).1.1})
  have hpositiveOpen : IsOpen {x : V3 | 0 < (c x).1.1} :=
    isOpen_lt continuous_const (c.continuous.fst.fst)
  have hV : IsOpen V := hV₀.inter (Q.isOpen_inter_preimage hpositiveOpen)
  have hyV : y ∈ V := ⟨hyV₀, hyQ, by
    change 0 < (c (Q y)).1.1
    rw [hQy]
    exact hvpositive⟩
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
      rw [hKs]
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
    have hxpositive : 0 < (c x).1.1 := by
      have hh := hy'V.2.2
      change 0 < (c (Q y')).1.1 at hh
      rwa [hQy'] at hh
    have hzeroimage : (c x).2 = 0 ↔
        y' ∈ p '' (initial.map '' D ∩ w.left.source) := by
      simpa only [hQy', and_iff_right hxpositive.le] using (hplane y' hy'Q).symm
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
    · rw [hback, hrightimage, same_image w.right right w.right_eq hreq y' hy'V.1.2,
        hrightplane y' hy'T, hHval]
    · rw [hheightback, hzeroimage, same_image w.left left w.left_eq hleq y' hy'V.1.1,
        hleftplane y' hy'T, hHval]
  refine ⟨H, hzeroH, hHcenter, hHinv, ?_, fun z hz => (hparts z hz).2⟩
  intro z hz
  change z ∈ shift '' K.space ↔ (H z).1.1 = 0
  rw [← hKshifts]
  exact (hparts z hz).1

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryInteriorLinkSections
section
set_option maxHeartbeats 1200000
/-!
# Link sections inside boundary repair windows

The canonical old crossing germ gives two zero-height link points and both
height signs at every interior zero vertex on the positive side of a boundary
repair window. The charts and link sections are derived from the original
face history.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 800000 in
theorem OriginalGeneralPositionData.boundary_interior_signed_approach
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (a : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
    (J K : SimplicialComplex ℝ V3)
    (hJQ : J.space ⊆ Q.target)
    (hQPL : ∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hKs : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space)
    (hplane : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (v : V3) (hvK : v ∈ K.space) (hvJ : v ∈ interior J.space)
    (hvpositive : 0 < (c v).1.1) (hvzero : (c v).2 = 0) :
    v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
    v ∈ closure (K.space ∩ {z | (c z).2 < 0}) := by
  classical
  obtain ⟨H, hzeroH, hHcenter, _hHinv, hsheet, hflat⟩ :=
    data.boundary_interior_old_chart step a w c Q J K hJQ hQPL hQzero hKs
      hplane hbad v hvK hvJ hvpositive hvzero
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
    H hzeroH hHcenter hflat (fun z hz ↦ by rw [hKshifts]; exact hsheet z hz)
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
  exact ⟨pull (fun x ↦ 0 < x) hsigns.1, pull (fun x ↦ x < 0) hsigns.2⟩

set_option maxHeartbeats 800000 in
theorem OriginalGeneralPositionData.boundary_interior_link_sections
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (a : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
    (J K : SimplicialComplex ℝ V3)
    (hJQ : J.space ⊆ Q.target)
    (hQPL : ∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hKs : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space)
    (hplane : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (hK : K.faces.Finite)
    (v : V3) (hvK : v ∈ K.vertices) (hvJ : v ∈ interior J.space)
    (hvpositive : 0 < (c v).1.1) (hvzero : (c v).2 = 0) :
    ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
    (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
    ∃ z ∈ (K.link v).space, (c z).2 < 0 := by
  classical
  obtain ⟨H, hzeroH, hHcenter, hHinv, hsheet, hflat⟩ :=
    data.boundary_interior_old_chart step a w c Q J K hJQ hQPL hQzero hKs
      hplane hbad v (K.vertices_subset_space hvK) hvJ hvpositive hvzero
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
    H hzeroH hHcenter hHinv (fun z hz ↦ and_congr (hparts z hz).1 (hparts z hz).2)
  have hsurface := signed_approach_of_crossing_chart Kshift height
    (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
    H hzeroH hHcenter (fun z hz ↦ (hparts z hz).2) (fun z hz ↦ (hparts z hz).1)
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

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ClippedDiskParameter
section
set_option maxHeartbeats 1200000
/-!
# Source neighborhoods of an actual chart-clipped disk

The literal chart image and its inverse parameter contain a relative
source neighborhood at every point over the clipping region interior.
Interior disk points are interior parameter-image points; boundary disk
points remain in the closure of that interior.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

theorem clipped_disk_parameter_interior
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : V2 → X) (hf : ContinuousOn f D2)
    (T : OpenPartialHomeomorph X Y) (B J : Set Y) (q : Y → V2)
    (hB : B = T '' (f '' D2 ∩ T.source) ∩ J)
    (hqD : MapsTo q B D2)
    (hright : ∀ z ∈ B, f (q z) ∈ T.source ∧ T (f (q z)) = z)
    (hleft : ∀ x ∈ D2, f x ∈ T.source → T (f x) ∈ J → q (T (f x)) = x)
    (z : Y) (hz : z ∈ B) (hzJ : z ∈ interior J) :
    q z ∈ closure (interior (q '' B)) ∧
      (q z ∈ ball (0 : V2) 1 → q z ∈ interior (q '' B)) := by
  let V := T.source ∩ T ⁻¹' interior J
  have hV : IsOpen V := T.isOpen_inter_preimage isOpen_interior
  have hpre : IsOpen ((fun x : D2 => f x) ⁻¹' V) := hV.preimage hf.domRestrict
  obtain ⟨O, hO, hOpre⟩ := isOpen_induced_iff.mp hpre
  have hpoint : q z ∈ O := by
    have hxV : (⟨q z, hqD hz⟩ : D2) ∈ (fun x : D2 => f x) ⁻¹' V := by
      change f (q z) ∈ V
      refine ⟨(hright z hz).1, ?_⟩
      change T (f (q z)) ∈ interior J
      rw [(hright z hz).2]
      exact hzJ
    exact hOpre.symm.subset hxV
  have hcover : D2 ∩ O ⊆ q '' B := by
    intro x hx
    have hxV : f x ∈ V := hOpre.subset
      (show (⟨x, hx.1⟩ : D2) ∈ Subtype.val ⁻¹' O from hx.2)
    have hcoord : T (f x) ∈ B := hB.symm.subset
      ⟨mem_image_of_mem T ⟨mem_image_of_mem f hx.1, hxV.1⟩, interior_subset hxV.2⟩
    exact ⟨T (f x), hcoord, hleft x hx.1 hxV.1 (interior_subset hxV.2)⟩
  have hlocal : interior D2 ∩ O ⊆ interior (q '' B) :=
    interior_maximal (fun _ hx => hcover ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter hO)
  constructor
  · apply closure_mono hlocal
    apply hO.closure_inter
    refine ⟨?_, hpoint⟩
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
    exact hqD hz
  · intro hball
    apply hlocal
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨hball, hpoint⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.PlanarParameterLink
section
set_option maxHeartbeats 1200000
/-!
# Polygonal links from a planar disk parameter

An interior point of the actual parameter image has a planar disk star.
Pulling its polygonal boundary back along the finite PL inverse gives
exactly the entire source vertex link.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn


theorem exists_link_polygon_of_pair_parameter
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

theorem exists_link_polygon_of_planar_parameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E → (Fin 2 → ℝ)} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    {v : E} (hv : v ∈ K.vertices) (hint : q v ∈ interior (q '' K.space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = (K.link v).space := by
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hcq : K.AffineOnFaces (c ∘ q) := by
    intro face hface
    obtain ⟨a, ha⟩ := hq face hface
    exact ⟨c.toContinuousLinearMap.toContinuousAffineMap.comp a,
      fun x hx => congrArg c (ha hx)⟩
  have hci : InjOn (c ∘ q) K.space := c.injective.comp_injOn hi
  apply exists_link_polygon_of_pair_parameter K hK hcq hci hv
  have h := c.toHomeomorph.image_interior (q '' K.space)
  change c '' interior (q '' K.space) = interior (c '' (q '' K.space)) at h
  have hm := mem_image_of_mem c hint
  rw [h] at hm
  simpa only [image_image, Function.comp_def] using hm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryProtectedCrossings
section
set_option maxHeartbeats 1200000
/-!
# Actual moved protected crossings in the original stage

The original operation supplies its own old signed link and canonical
endpoint complexes. Their literal link images place the moved polygon
on the ambient link. The checked crossed-star map is restricted inside
both actual star neighborhoods before identifying the whole branch.
All original chart domains and the full upper preimage are retained.
This is the protected-vertex application in Dehn039 and signed-tube A.5.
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
/-- Construct original lower crossed charts at every protected interior
zero vertex of the actual repaired branch. Both whole moved sheets and
the entire upper preimage are identified in every requested neighborhood.
This constructs the protected application, not a finite schedule or tube.
See Dehn039 section4 and signed-tube Step A.5. -/
theorem Step.exists_original_protected_crossed_charts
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
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (initial.map '' D ∩ w.left.source) ↔
                (c (Q y)).2 = 0) ∧
            J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
            0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
            P.space = (w.right.trans Q) ''
              (initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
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
  obtain ⟨initial, eta, hpath, hop⟩ :=
    step.exists_original_protected_link_sections he hF hopen old
  refine ⟨initial, eta, hpath, ?_⟩
  intro a b hab haint hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, _hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hPs, hP₀s, hR₀, _hR₀J, hKR, hKs,
    _hqK, _hqi, hK₀K, hK₀s, _hqint, hwhole, holdcharts, happroach, hsections, hlinks,
    _hL, _hLs, _hδ, _hmargin, hmotions⟩ := hop a b hab haint hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, _hbranches, hplane,
    hJ, hJQ, hzeroJ, hρ, hball, hPs, hP₀s, hR₀, _hR₀J, hKR, hKs,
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

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.MovedVertexCrossing
section
set_option maxHeartbeats 1200000
/-!
# Whole crossing charts at moved zero-height vertices

The actual affine motion may move a zero-height vertex within the zero
plane. Its transported link, the old two zero points and preserved strict
vertex signs still construct a complete crossed-star chart at its image.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

set_option maxHeartbeats 1600000 in
theorem exists_moved_zero_vertex_crossing
    (K Knew Kamb : SimplicialComplex ℝ V3)
    (hK : K.faces.Finite) (hKamb : Kamb.faces.Finite) (hKN : Knew ≤ Kamb)
    (H : V3 → V3) (hH : K.AffineOnFaces H) (hHi : Function.Injective H)
    (v : V3) (hwN : H v ∈ Knew.vertices) (hwint : H v ∈ interior Kamb.space)
    (hlinknew : (Knew.link (H v)).space = H '' (K.link v).space)
    (c : V3 ≃L[ℝ] C3) (hwzero : (c (H v)).2 = 0)
    {n : ℕ} (oldP : Polygon V3 (n + 3))
    (holdP : oldP.HasSimplicialEdges) (holdPi : Function.Injective oldP)
    (holdPs : oldP.boundary ℝ = (K.link v).space)
    (hzeros : ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2)
    (hpos : ∃ x ∈ (K.link v).space, 0 < (c x).2)
    (hneg : ∃ x ∈ (K.link v).space, (c x).2 < 0)
    (hsigns : ∀ x ∈ K.vertices, (c x).2 ≠ 0 →
      (0 < (c (H x)).2 ↔ 0 < (c x).2) ∧ ((c (H x)).2 < 0 ↔ (c x).2 < 0))
    (O : Set V3) (hO : IsOpen O) (hwO : H v ∈ O) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      H v ∈ T.source ∧ T.source ⊆ O ∧ T (H v) = 0 ∧
      LocallyPiecewiseAffineOn T T.source ∧
      (∀ x ∈ T.source, (c x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ Knew.space ↔ (T x).2 = 0 := by
  classical
  have hKnew : Knew.faces.Finite := hKamb.subset hKN
  have hwA : H v ∈ Kamb.vertices := hKN hwN
  let E : V3 ≃ᴬ[ℝ] C3 :=
    c.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ C3 (-c (H v)))
  have hEv : E (H v) = 0 := by
    change -c (H v) + c (H v) = 0
    exact neg_add_cancel _
  have hEheight (x : V3) : (E x).2 = (c x).2 := by
    change -(c (H v)).2 + (c x).2 = (c x).2
    rw [hwzero, neg_zero, zero_add]
  let A : V3 →ᵃ[ℝ] ℝ := ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toLinearMap).toAffineMap
  let B : C3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  let f₁ : V3 → C3 := E ∘ H
  have hf₁ : (K.link v).AffineOnFaces f₁ := by
    intro face hface
    obtain ⟨a, ha⟩ := hH face hface.1
    exact ⟨E.toContinuousAffineMap.comp a, fun x hx => congrArg E (ha hx)⟩
  have hfi : Function.Injective f₁ := E.injective.comp hHi
  have hpositive (x : V3) (hx : x ∈ (K.link v).vertices) (hp : 0 < A x) :
      0 < B (f₁ x) := by
    change 0 < (E (H x)).2
    rw [hEheight]
    exact ((hsigns x hx.1 hp.ne').1).mpr hp
  have hnegative (x : V3) (hx : x ∈ (K.link v).vertices) (hn : A x < 0) :
      B (f₁ x) < 0 := by
    change (E (H x)).2 < 0
    rw [hEheight]
    exact ((hsigns x hx.1 hn.ne).2).mpr hn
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
    exact heq.symm.subset ⟨H v, hwA, hEv⟩
  have hzeroB : (0 : C3) ∈ Branch.vertices := by
    have heq : Branch.vertices = E '' Knew.vertices :=
      hEN.embeddedImage_vertices E.injective.injOn
    exact heq.symm.subset ⟨H v, hwN, hEv⟩
  have hintA : (0 : C3) ∈ interior Ambient.space := by
    rw [hAmbientS]
    change (0 : C3) ∈ interior (E.toHomeomorph '' Kamb.space)
    rw [← E.toHomeomorph.image_interior]
    exact ⟨H v, hwint, hEv⟩
  have hPlink : Pnew.boundary ℝ = (Branch.link 0).space := by
    have h := hEN.embeddedImage_link_space E.injective.injOn hwN
    change (Branch.link (E (H v))).space = E '' (Knew.link (H v)).space at h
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
  let V := O
  have hV : IsOpen V := hO
  have hvV : H v ∈ V := hwO
  let O' := ball (0 : C3) d ∩ E '' V
  have hO' : IsOpen O' := isOpen_ball.inter (E.toHomeomorph.isOpenMap _ hV)
  let localChart := E.toHomeomorph.toOpenPartialHomeomorph.trans (χ.restrOpen O' hO')
  have hvLocal : H v ∈ localChart.source := by
    refine ⟨mem_univ _, ?_, ?_, mem_image_of_mem E hvV⟩
    · change E (H v) ∈ χ.source
      rw [hEv]
      exact hχzero
    · change E (H v) ∈ ball 0 d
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
  refine ⟨localChart, hvLocal, fun x hx => (hlocal x hx).1, ?_, hLocalPL, ?_, ?_⟩
  · change χ (E (H v)) = 0
    rw [hEv, hχcenter]
  · exact fun x hx => (hlocal x hx).2.1
  · exact fun x hx => (hlocal x hx).2.2

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryInteriorMovedVertices
section
set_option maxHeartbeats 1200000
/-!
# Interior zero vertices of an actual boundary branch motion

Positive region height excludes the selected boundary exceptional value.
The old whole crossing then supplies the two-point link section and both
signs, which persist under the actual motion even when the vertex moves.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 800000 in
theorem OriginalGeneralPositionData.boundary_moved_vertex_crossing
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (a : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
    (J C₀ B : SimplicialComplex ℝ V3) (q : V3 → V2) (ε : ℝ)
    (H : PLCarrierMotion J.space C₀.space ε)
    (history : BoundaryMotionHistory data.initial.map (w.right.trans Q) c J C₀ B q ε H)
    (hJQ : J.space ⊆ Q.target)
    (hQPL : ∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hplane : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (p : V3) (hpB : p ∈ B.vertices) (hpJ : p ∈ interior J.space)
    (hpR : 0 < (c p).1.1) (hpzero : (c p).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      LocallyPiecewiseAffineOn T T.source ∧
      (∀ x ∈ T.source, (c x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ B.space ↔ (T x).2 = 0 := by
  classical
  let K := history.sheet
  have hK : K.faces.Finite := history.ambient_finite.subset history.sheet_subcomplex
  have hHK : K.AffineOnFaces (H.map 1) :=
    fun face hface => history.motion_affine face (history.sheet_subcomplex hface)
  have hBimage : B = hHK.embeddedImage (H.map 1).injective.injOn := by
    ext1
    exact history.endpoint_faces.trans (hHK.embeddedImage_faces _).symm
  have hBvertices : B.vertices = H.map 1 '' K.vertices := by
    rw [hBimage]
    exact hHK.embeddedImage_vertices _
  obtain ⟨v, hvK, rfl⟩ := hBvertices.subset hpB
  have hvJ : v ∈ interior J.space := by
    have hi := ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨x, hx, hxeq⟩ := hi.symm.subset hpJ
    exact (H.map 1).injective hxeq ▸ hx
  have hvR : 0 < (c v).1.1 := (history.region_height 1 v) ▸ hpR
  have hvzero : (c v).2 = 0 := by
    have hs : ({v} : Finset V3) ∈ K.faces := hvK
    exact history.zero_faces {v} hs (by simpa using hpzero) v (by simp)
  have hvspace : v ∈ K.space := K.vertices_subset_space hvK
  have hparamBall : history.parameter v ∈ ball (0 : V2) 1 := by
    have hn : history.parameter v ∉ sphere (0 : V2) 1 :=
      fun h => hvR.ne' ((history.parameter_rim v hvspace).mpr h)
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp (history.parameter_inside hvspace))
      (fun heq => hn (mem_sphere.mpr heq)))
  have hparamInt : history.parameter v ∈ interior (history.parameter '' K.space) :=
    (clipped_disk_parameter_interior data.initial.map
      (continuousOn_iff_continuous_domRestrict.mpr data.initial.embedding.continuous)
      (w.right.trans Q) K.space J.space history.parameter history.sheet_space
      history.parameter_inside history.parameter_right history.parameter_left v hvspace hvJ).2
      hparamBall
  obtain ⟨n, P, hPi, hP, hPs⟩ := exists_link_polygon_of_planar_parameter K hK
    history.parameter_affine history.parameter_injective hvK hparamInt
  obtain ⟨hzeros, hpos, hneg⟩ := data.boundary_interior_link_sections step a w c Q J K
    hJQ hQPL hQzero history.sheet_space hplane hbad hK v hvK hvJ hvR hvzero
  let A := history.motion_affine.embeddedImage (H.map 1).injective.injOn
  have hA : A.faces.Finite := history.motion_affine.embeddedImage_finite
    (H.map 1).injective.injOn history.ambient_finite
  have hAs : A.space = J.space := by
    rw [history.motion_affine.embeddedImage_space, history.ambient_subdivision.space_eq]
    exact H.carrier 1
  have hBA : B ≤ A := by
    intro face hface
    obtain ⟨g, hg, rfl⟩ := history.endpoint_faces.subset hface
    exact (history.motion_affine.embeddedImage_faces _).symm.subset
      ⟨g, history.sheet_subcomplex hg, rfl⟩
  have hlink : (B.link (H.map 1 v)).space = H.map 1 '' (K.link v).space := by
    rw [hBimage]
    exact hHK.embeddedImage_link_space (H.map 1).injective.injOn hvK
  exact exists_moved_zero_vertex_crossing K B A hK hA hBA (H.map 1) hHK
    (H.map 1).injective v hpB (hAs.symm ▸ hpJ) hlink c hpzero P hP hPi hPs
    hzeros hpos hneg
    (fun x hx hn => history.strict_signs x (history.sheet_subcomplex hx) hn 1)
    O hO hpO

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.MovedEdgeCrossing
section
set_option maxHeartbeats 1200000
/-!
# Whole crossings at moved zero-height edges

The actual planar carrier determines two exhaustive cofaces. Signed old
accumulation forces their third vertices onto opposite sides. A face-affine
injection preserving these signs transports the cofaces even when the common
edge moves within the zero plane. The explicit two-ray shear gives a chart
for the whole new carrier in any prescribed open neighborhood.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

set_option maxHeartbeats 1600000 in
/-- Two exhaustive cofaces with opposite third-vertex signs cross the entire
zero plane along their common edge. -/
theorem exists_zero_edge_crossing_of_signed_cofaces
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (edge : Finset V3) (heK : edge ∈ K.faces) (he2 : edge.card = 2)
    (ell : V3 →L[ℝ] ℝ) (hezero : ∀ x ∈ edge, ell x = 0)
    (a₁ b₁ : Finset V3) (u v : V3) (ha₁ : a₁ ∈ K.faces) (hb₁ : b₁ ∈ K.faces)
    (hau : insert u edge = a₁) (hbv : insert v edge = b₁)
    (hu : ell u < 0) (hv : 0 < ell v)
    (hexhaust : ∀ face ∈ K.faces, edge ⊆ face → face ⊆ a₁ ∨ face ⊆ b₁)
    (z : V3) (hzedge : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (O : Set V3) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      z ∈ T.source ∧ T.source ⊆ O ∧ T z = 0 ∧
      LocallyPiecewiseAffineOn T T.source ∧
      (∀ x ∈ T.source, x ∈ K.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = ell x := by
  classical
  obtain ⟨V, hV, hzV, hgerm⟩ :=
    K.exists_open_two_coface_carrier_germ hK heK ha₁ hb₁ hexhaust hzedge
  have hz0 : ell z = 0 := by
    apply convexHull_min hezero
      ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
      (intrinsicInterior_subset hzedge)
  have huedge : u ∉ edge := fun h ↦ hu.ne (hezero u h)
  have ha3 : a₁.card = 3 := by
    rw [← hau, Finset.card_insert_of_notMem huedge, he2]
  have hzHull : z ∈ convexHull ℝ (a₁ : Set V3) :=
    convexHull_mono (by rw [← hau]; exact Finset.subset_insert _ _)
      (intrinsicInterior_subset hzedge)
  let plane := affineSpan ℝ (a₁ : Set V3)
  have hzplane : z ∈ plane := convexHull_subset_affineSpan (s :=
    (a₁ : Set V3)) hzHull
  have huplane : u ∈ plane := subset_affineSpan ℝ _
    (hau ▸ Finset.mem_insert_self _ _)
  have hA : ∃ x ∈ plane, ∃ y ∈ plane, ell x ≠ ell y := by
    refine ⟨u, huplane, z, hzplane, ?_⟩
    intro heq
    apply (ne_of_lt hu)
    exact heq.trans hz0
  obtain ⟨F, hFzero, hFell', hFplane⟩ := plane.exists_centered_height_plane_coordinates
    (by simp) (K.finrank_faceDirection_of_card ha₁ ha3) ell.toLinearMap.toAffineMap
    hA hzplane
  have hFell (x : C3) : ell (F x) = x.1.1 := by
    have h := hFell' x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hz0, zero_add] using h
  let swap : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x ↦ ((x.1.1, x.2), x.1.2)
      invFun := fun x ↦ ((x.1.1, x.2), x.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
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
      rw [← hau]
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
  have hparameters : (A r₀).2 ≠ (A s₀).2 := fun h ↦
    hrs (A.injective (hAr.trans ((congrArg (fun d : ℝ ↦ ((0 : ℝ × ℝ), d)) h).trans hAs.symm)))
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
  let u' := (A (u)).1
  let v' := (A (v)).1
  let hgt := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hu' : hgt u' < 0 := by change (A (u)).1.1 < 0; rw [hAell]; exact hu
  have hv' : 0 < hgt v' := by change 0 < (A (v)).1.1; rw [hAell]; exact hv
  have hu'0 : u' ≠ 0 := fun h ↦ hu'.ne (by rw [h, map_zero])
  have hv'0 : v' ≠ 0 := fun h ↦ hv'.ne' (by rw [h, map_zero])
  obtain ⟨Nu, hNu, h0Nu, htriU⟩ := exists_open_vertical_triangle_germ hu'0 hr₁ hs₁
    (A (u)).2
  obtain ⟨Nv, hNv, h0Nv, htriV⟩ := exists_open_vertical_triangle_germ hv'0 hr₁ hs₁
    (A (v)).2
  have hcoord (d : V3) (face : Finset V3)
      (hface : insert d edge = face) :
      A '' convexHull ℝ (face : Set V3) =
        convexHull ℝ ({(0, (A r₁).2), (0, (A s₁).2), A d} : Set C3) := by
    change A.toAffineEquiv.toAffineMap '' convexHull ℝ (face : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face : Set V3)) = _
    rw [← hface, hepair']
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
    { toFun := fun x ↦ ((x.1.2 - axis.2 * x.1.1, x.2), x.1.1)
      invFun := fun x ↦ ((x.2, x.1.1 + axis.2 * x.2), x.1.2)
      left_inv := by
        intro x
        ext
        all_goals dsimp
        all_goals ring
      right_inv := by
        intro x
        ext
        all_goals dsimp
        all_goals ring
      map_add' := by
        intro x y
        ext
        all_goals dsimp
        all_goals ring
      map_smul' := by
        intro r x
        ext
        all_goals dsimp
        all_goals ring }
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
  let Tsource := O ∩ (V ∩ A ⁻¹' (Nu ∩ Nv))
  have hTsource : IsOpen Tsource :=
    hO.inter (hV.inter ((hNu.inter hNv).preimage A.continuous))
  have hzTsource : z ∈ Tsource :=
    ⟨hzO, hzV, by change A z ∈ Nu ∩ Nv; rw [hAzero]; exact ⟨h0Nu, h0Nv⟩⟩
  let T := Fglobal.toOpenPartialHomeomorphOfImageEq Tsource hTsource
    (Fglobal '' Tsource) rfl
  refine ⟨T, hzTsource, fun _ hx ↦ hx.1, hglobal0,
    hglobalPL.mono T.open_source (subset_univ _), ?_, fun x _ ↦ hglobalHeight x⟩
  intro x hx
  change x ∈ K.space ↔ (Fglobal x).1.1 = 0
  rw [hgerm x hx.2.1, hglobal]
  have htriangle (face : Finset V3) :
      A x ∈ A '' convexHull ℝ (face : Set V3) ↔
        x ∈ convexHull ℝ (face : Set V3) := A.injective.mem_set_image
  rw [Set.mem_union, ← htriangle a₁, ← htriangle b₁,
    hcoord u a₁ hau, hcoord v b₁ hbv]
  have hucoord : A u = (u', (A u).2) := rfl
  have hvcoord : A v = (v', (A v).2) := rfl
  rw [hucoord, hvcoord, htriU _ hx.2.2.1, htriV _ hx.2.2.2]
  exact hwholeRay (A x).1

set_option maxHeartbeats 800000 in
/-- The actual planar parameter and signed accumulation determine both
exhaustive cofaces and their opposite third-vertex signs. -/
theorem exists_signed_zero_edge_cofaces
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (q : V3 → ℝ × ℝ) (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (edge : Finset V3) (heK : edge ∈ K.faces) (he2 : edge.card = 2)
    (ell : V3 →L[ℝ] ℝ) (hezero : ∀ x ∈ edge, ell x = 0)
    (z : V3) (hzedge : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hint : q z ∈ interior (q '' K.space))
    (hpositive : z ∈ closure (K.space ∩ {x | 0 < ell x}))
    (hnegative : z ∈ closure (K.space ∩ {x | ell x < 0})) :
    ∃ u v : V3, insert u edge ∈ K.faces ∧ insert v edge ∈ K.faces ∧
      ell u < 0 ∧ 0 < ell v ∧
      ∀ face ∈ K.faces, edge ⊆ face →
        face ⊆ insert u edge ∨ face ⊆ insert v edge := by
  classical
  let Kq := hq.embeddedImage hi
  have hKq : Kq.faces.Finite := hq.embeddedImage_finite hi hK
  have heq : edge.image q ∈ Kq.faces :=
    (hq.image_mem_embeddedImage_iff hi (K.subset_space heK)).mpr heK
  have heqcard : (edge.image q).card = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Finset.card_image_iff.mpr (hi.mono (K.subset_space heK)), he2]
    simp [Module.finrank_prod]
  have hzq : q z ∈ convexHull ℝ (edge.image q : Set (ℝ × ℝ)) := by
    rw [Finset.coe_image, ← hq.image_convexHull heK]
    exact mem_image_of_mem q (intrinsicInterior_subset hzedge)
  have hzqint : q z ∈ interior Kq.space := by
    rw [hq.embeddedImage_space hi]
    exact hint
  have hcount := Kq.faceLink_ncard_eq_two_of_hull_meets_interior hKq heq heqcard
    ⟨q z, hzq, hzqint⟩
  rw [hq.ncard_embeddedImage_faceLink hi heK,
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
      simpa [Module.finrank_prod] using hq.face_card_le_of_injOn hi hf
    have hlo := Finset.card_le_card hef
    by_cases htwo : face.card = 2
    · have he : edge = face := Finset.eq_of_subset_of_card_le hef (by omega)
      exact Or.inl (he ▸ ha₀.2.2)
    · have hmem : face ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ edge ⊆ f} :=
        ⟨hf, by omega, hef⟩
      rw [hset] at hmem
      exact hmem.elim (fun h ↦ Or.inl (h ▸ Finset.Subset.rfl))
        (fun h ↦ Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨V, hV, hzV, hgerm⟩ := K.exists_open_two_coface_carrier_germ hK
    heK ha₀.1 hb₀.1 hexhaust hzedge
  obtain ⟨u₀, _hu₀, hua⟩ := Finset.exists_eq_insert_iff.mpr ⟨ha₀.2.2, by omega⟩
  obtain ⟨v₀, _hv₀, hvb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hb₀.2.2, by omega⟩
  have signed (L : V3 →L[ℝ] ℝ) (heL : ∀ x ∈ edge, L x = 0)
      (hcl : z ∈ closure (K.space ∩ {x | 0 < L x})) :
      0 < L u₀ ∨ 0 < L v₀ := by
    by_contra hn
    have hu : L u₀ ≤ 0 := not_lt.mp (fun h ↦ hn (Or.inl h))
    have hv : L v₀ ≤ 0 := not_lt.mp (fun h ↦ hn (Or.inr h))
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
      change -(ell x) = 0
      rw [hezero x hx, neg_zero]
    have hnegcl : z ∈ closure (K.space ∩ {x | (-ell) x > 0}) := by
      simpa only [neg_apply, neg_pos] using hnegative
    have h := signed (-ell) hzeroNeg hnegcl
    simpa only [neg_apply, neg_pos] using h
  rcases hneg with hu | hv
  · refine ⟨u₀, v₀, hua.symm ▸ ha₀.1, hvb.symm ▸ hb₀.1, hu,
      hpos.resolve_left hu.not_gt, ?_⟩
    intro face hf hef
    simpa only [hua, hvb] using hexhaust face hf hef
  · refine ⟨v₀, u₀, hvb.symm ▸ hb₀.1, hua.symm ▸ ha₀.1, hv,
      hpos.resolve_right hv.not_gt, ?_⟩
    intro face hf hef
    simpa only [hua, hvb] using (hexhaust face hf hef).symm


set_option maxHeartbeats 800000 in
open Classical in
/-- A zero edge may move within the zero plane. Preserving the strict signs
of old vertices suffices for the whole image carrier to remain a crossing
at every intrinsic-interior point of the image edge. -/
theorem exists_moved_zero_edge_crossing
    (K N : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (H : V3 → V3) (hH : K.AffineOnFaces H) (hHi : Function.Injective H)
    (hN : N = hH.embeddedImage hHi.injOn)
    (q : V3 → ℝ × ℝ) (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (edge : Finset V3) (heK : edge ∈ K.faces) (he2 : edge.card = 2)
    (ell : V3 →L[ℝ] ℝ) (hezero : ∀ x ∈ edge, ell x = 0)
    (henew : ∀ x ∈ edge, ell (H x) = 0)
    (z : V3) (hzedge : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hint : q z ∈ interior (q '' K.space))
    (hpositive : z ∈ closure (K.space ∩ {x | 0 < ell x}))
    (hnegative : z ∈ closure (K.space ∩ {x | ell x < 0}))
    (hsigns : ∀ x ∈ K.vertices, ell x ≠ 0 →
      (0 < ell (H x) ↔ 0 < ell x) ∧ (ell (H x) < 0 ↔ ell x < 0))
    (p : V3)
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (edge.image H : Set V3)))
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      LocallyPiecewiseAffineOn T T.source ∧
      (∀ x ∈ T.source, x ∈ N.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = ell x := by
  classical
  subst N
  let N := hH.embeddedImage hHi.injOn
  obtain ⟨u, v, huK, hvK, hu, hv, hexhaust⟩ :=
    exists_signed_zero_edge_cofaces K hK q hq hi edge heK he2 ell hezero z
      hzedge hint hpositive hnegative
  have hNfinite : N.faces.Finite := hH.embeddedImage_finite hHi.injOn hK
  have heN : edge.image H ∈ N.faces :=
    (hH.image_mem_embeddedImage_iff hHi.injOn (K.subset_space heK)).mpr heK
  have heN2 : (edge.image H).card = 2 := by
    rw [Finset.card_image_iff.mpr hHi.injOn, he2]
  have haN : insert (H u) (edge.image H) ∈ N.faces := by
    simpa only [Finset.image_insert] using
      (hH.image_mem_embeddedImage_iff hHi.injOn (K.subset_space huK)).mpr huK
  have hbN : insert (H v) (edge.image H) ∈ N.faces := by
    simpa only [Finset.image_insert] using
      (hH.image_mem_embeddedImage_iff hHi.injOn (K.subset_space hvK)).mpr hvK
  have huN : ell (H u) < 0 :=
    ((hsigns u (K.face_subset_vertices huK (Finset.mem_insert_self _ _)) hu.ne).2).mpr hu
  have hvN : 0 < ell (H v) :=
    ((hsigns v (K.face_subset_vertices hvK (Finset.mem_insert_self _ _)) hv.ne').1).mpr hv
  have hnewzero : ∀ x ∈ edge.image H, ell x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact henew y hy
  have hnewcofaces (face : Finset V3) (hf : face ∈ N.faces)
      (hef : edge.image H ⊆ face) :
      face ⊆ insert (H u) (edge.image H) ∨ face ⊆ insert (H v) (edge.image H) := by
    obtain ⟨oldFace, holdFace, heold, _hcard, rfl⟩ :=
      hH.pullback_embeddedImage_coface hHi.injOn heK hf hef rfl
    rcases hexhaust oldFace holdFace heold with h | h
    · exact Or.inl (by
        simpa only [Finset.image_insert] using Finset.image_subset_image h)
    · exact Or.inr (by
        simpa only [Finset.image_insert] using Finset.image_subset_image h)
  exact exists_zero_edge_crossing_of_signed_cofaces N hNfinite (edge.image H) heN heN2
    ell hnewzero (insert (H u) (edge.image H)) (insert (H v) (edge.image H))
    (H u) (H v) haN hbN rfl rfl huN hvN hnewcofaces p hp O hO hpO


end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryInteriorMovedEdges
section
set_option maxHeartbeats 1200000
/-!
# Interior zero edges of an actual boundary branch motion

The retained motion history identifies the complete image sheet. Positive
region height supplies an interior point of its original planar parameter,
and the canonical old germ supplies both height signs. The moved-edge
construction then gives a whole crossing throughout the image edge.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 800000 in
theorem OriginalGeneralPositionData.boundary_moved_edge_crossing
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (a : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
    (J C₀ B : SimplicialComplex ℝ V3) (q : V3 → V2) (ε : ℝ)
    (H : PLCarrierMotion J.space C₀.space ε)
    (history : BoundaryMotionHistory data.initial.map (w.right.trans Q) c J C₀ B q ε H)
    (hJQ : J.space ⊆ Q.target)
    (hQPL : ∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hplane : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (edge : Finset V3) (heK : edge ∈ history.sheet.faces) (he2 : edge.card = 2)
    (hezero : ∀ x ∈ edge, (c x).2 = 0)
    (henew : ∀ x ∈ edge, (c (H.map 1 x)).2 = 0)
    (p : V3)
    (hp : p ∈ H.map 1 '' intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hpJ : p ∈ interior J.space) (hpR : 0 < (c p).1.1)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      LocallyPiecewiseAffineOn T T.source ∧
      (∀ x ∈ T.source, x ∈ B.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = (c x).2 := by
  classical
  let K := history.sheet
  have hK : K.faces.Finite := history.ambient_finite.subset history.sheet_subcomplex
  have hHK : K.AffineOnFaces (H.map 1) :=
    fun face hface ↦ history.motion_affine face (history.sheet_subcomplex hface)
  have hBimage : B = hHK.embeddedImage (H.map 1).injective.injOn := by
    ext1
    exact history.endpoint_faces.trans (hHK.embeddedImage_faces _).symm
  have hB : B.faces.Finite := by
    rw [hBimage]
    exact hHK.embeddedImage_finite (H.map 1).injective.injOn hK
  obtain ⟨z, hzedge, rfl⟩ := hp
  have hzJ : z ∈ interior J.space := by
    have hi := ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨x, hx, hxeq⟩ := hi.symm.subset hpJ
    exact (H.map 1).injective hxeq ▸ hx
  have hzR : 0 < (c z).1.1 := (history.region_height 1 z) ▸ hpR
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hzeroHull : convexHull ℝ (edge : Set V3) ⊆ {x | ell x = 0} :=
    convexHull_min hezero ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
  have hzzero : (c z).2 = 0 := hzeroHull (intrinsicInterior_subset hzedge)
  have hzspace : z ∈ K.space := K.convexHull_subset_space heK (intrinsicInterior_subset hzedge)
  have hparamBall : history.parameter z ∈ ball (0 : V2) 1 := by
    have hn : history.parameter z ∉ sphere (0 : V2) 1 :=
      fun h ↦ hzR.ne' ((history.parameter_rim z hzspace).mpr h)
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp (history.parameter_inside hzspace))
      (fun heq ↦ hn (mem_sphere.mpr heq)))
  have hparamInt : history.parameter z ∈ interior (history.parameter '' K.space) :=
    (clipped_disk_parameter_interior data.initial.map
      (continuousOn_iff_continuous_domRestrict.mpr data.initial.embedding.continuous)
      (w.right.trans Q) K.space J.space history.parameter history.sheet_space
      history.parameter_inside history.parameter_right history.parameter_left z hzspace hzJ).2
      hparamBall
  let coord := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let param := coord ∘ history.parameter
  have hparam : K.AffineOnFaces param := by
    intro face hface
    obtain ⟨A, hA⟩ := history.parameter_affine face hface
    exact ⟨coord.toContinuousLinearMap.toContinuousAffineMap.comp A,
      fun x hx ↦ congrArg coord (hA hx)⟩
  have hparami : InjOn param K.space :=
    coord.injective.comp_injOn history.parameter_injective
  have hparamInterior : param z ∈ interior (param '' K.space) := by
    have h := coord.toHomeomorph.image_interior (history.parameter '' K.space)
    change coord '' interior (history.parameter '' K.space) =
      interior (coord '' (history.parameter '' K.space)) at h
    have hm := mem_image_of_mem coord hparamInt
    rw [h] at hm
    simpa only [param, image_image, Function.comp_def] using hm
  obtain ⟨hpositive, hnegative⟩ :=
    data.boundary_interior_signed_approach step a w c Q J K hJQ hQPL hQzero
      history.sheet_space hplane hbad z hzspace hzJ hzR hzzero
  have heB : edge.image (H.map 1) ∈ B.faces := by
    rw [hBimage]
    exact (hHK.image_mem_embeddedImage_iff (H.map 1).injective.injOn
      (K.subset_space heK)).mpr heK
  have hpHull : H.map 1 z ∈ convexHull ℝ (edge.image (H.map 1) : Set V3) := by
    rw [Finset.coe_image, ← hHK.image_convexHull heK]
    exact mem_image_of_mem (H.map 1) (intrinsicInterior_subset hzedge)
  have hpInterior : H.map 1 z ∈
      intrinsicInterior ℝ (convexHull ℝ (edge.image (H.map 1) : Set V3)) := by
    obtain ⟨face, hface, hpface⟩ := B.exists_face_intrinsicInterior_of_finite hB
      (B.convexHull_subset_space heB hpHull)
    have hsub := B.subset_of_mem_intrinsicInterior_face hface heB hpface hpHull
    obtain ⟨oldFace, holdFace, rfl⟩ := history.endpoint_faces.subset hface
    have hzold : z ∈ convexHull ℝ (oldFace : Set V3) := by
      have hm := intrinsicInterior_subset hpface
      rw [Finset.coe_image, ← hHK.image_convexHull holdFace] at hm
      exact (H.map 1).injective.mem_set_image.mp hm
    have holdsub := K.subset_of_mem_intrinsicInterior_face heK holdFace hzedge hzold
    have heq := Finset.Subset.antisymm hsub (Finset.image_subset_image holdsub)
    exact heq ▸ hpface
  exact exists_moved_zero_edge_crossing K B hK (H.map 1) hHK (H.map 1).injective
    hBimage param hparam hparami edge heK he2 ell hezero henew z hzedge hparamInterior
    hpositive hnegative
    (fun x hx hn ↦ history.strict_signs x (history.sheet_subcomplex hx) hn 1)
    (H.map 1 z) hpInterior O hO hpO

end Geometry.OriginalPLTower
end
