-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL022
import MyMathProject.TopologyPilot.HKPL048
import MyMathProject.TopologyPilot.HKPL056
import MyMathProject.TopologyPilot.HKPL057

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PairedTubeMap
section
set_option maxHeartbeats 1200000
/-!
# Assemble the actual whole paired-circle tube

The constructed vertex blocks share their original edge diamonds. Cyclic
gluing computes the closing reflection and retains the complete sheet and
axis preimages, including the final joint.
-/

set_option autoImplicit false
open Set Metric Geometry Geometry.SimplicialComplex Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- Glue the actual cyclic block data, with its computed closing frame and
literal full derived-neighborhood image. -/
theorem PairedCircleBlockData.exists_cyclic_map
    (D : OrdinaryIntervalMarkedModel old i) [Fintype D.complex.faces]
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = (D.marks (.inr 2)).vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ (D.marks (.inr 2)).faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (C : PairedCircleBlockData D p) :
    ∃ (frame : Fin (n + 3) → Fin 2 → Bool) (closing : Fin 2 → Bool)
      (sigma : C3 → D.sample → ℝ × V3),
      frame 0 = (fun _ ↦ true) ∧
      closing = signedCycleClosingFrame (C.left 0) (C.right (Fin.last (n + 2)))
        (frame 0) (frame (Fin.last (n + 2))) ∧
      FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space ∧
      (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔
          (x : C3).1 ∈ signedTubeSheet k) ∧
      (∀ x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
        (D.marks (.inr 2)).space ∧
      ∀ x y : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            signedTubeReflection closing (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            signedTubeReflection closing (y : C3).1 = (x : C3).1) := by
  classical
  let t : Fin (n + 4) → ℝ := fun j ↦ j.val
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hsucc (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have hprev (j : Fin (n + 2)) : (finRotate (n + 3)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).mpr (hsucc j).symm
  have hlast : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  have hfirst : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr hlast.symm
  let B := fun j ↦ (D.complex.barycentricDualBlock {p j}).space
  let J := fun j : Fin (n + 2) ↦
    (D.complex.barycentricDualBlock {p j.castSucc, p (finRotate (n + 3) j.castSucc)}).space
  let Jclose := (D.complex.barycentricDualBlock
    {p (Fin.last (n + 2)), p (finRotate (n + 3) (Fin.last (n + 2)))}).space
  obtain ⟨hcontact, hclose, _, _, hfar, _, _, hcover⟩ :=
    D.complex.full_cyclic_dual_contacts_linear (D.marks (.inr 2))
      (D.marks_full (.inr 2)).1 (D.marks_full (.inr 2)).2.2 p hpi hpv hpf
  have hmaps (j : Fin (n + 3)) :
      ∃ map : ↥(signedTubeDiamond ×ˢ Icc (t j.castSucc) (t j.succ)) ≃ₜ B j,
        map.IsFinitePL ∧ ∀ x,
          (map x : D.sample → ℝ × V3) = C.map j
            ⟨((x : C3).1, (x : C3).2 - (j.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨map, hm, hv⟩ :=
      exists_translated_unit_diamond_block (C.map j) (C.mapPL j) (j.val : ℝ)
    have hsource : signedTubeDiamond ×ˢ Icc (j.val : ℝ) (j.val + 1) =
        signedTubeDiamond ×ˢ Icc (t j.castSucc) (t j.succ) := by simp [t]
    let map' := (Homeomorph.setCongr hsource.symm).trans (map.trans (Homeomorph.setCongr rfl))
    refine ⟨map', hm.setCongr hsource rfl, ?_⟩
    intro x
    exact hv ⟨x, hsource.symm ▸ x.property⟩
  choose maps hmapsPL hmapsVal using hmaps
  have hupper (j : Fin (n + 2)) (x : signedTubeDiamond) :
      (maps j.castSucc ⟨(x, t j.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc (signedTubeDiamondReflection (C.right j.castSucc) x) := by
    rw [hmapsVal]
    convert C.upper j.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have hlower (j : Fin (n + 2)) (x : signedTubeDiamond) :
      (maps j.succ ⟨(x, t j.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc (signedTubeDiamondReflection (C.left j.succ) x) := by
    rw [hmapsVal]
    have h := C.lower j.succ x
    rw [hprev] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have hfirst' (x : signedTubeDiamond) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by
          change (0 : ℕ) < 1; omega)).le⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2)) (signedTubeDiamondReflection (C.left 0) x) := by
    rw [hmapsVal]
    have h := C.lower 0 x
    rw [hfirst] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_self] using h
  have hlast' (x : signedTubeDiamond) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2))
          (signedTubeDiamondReflection (C.right (Fin.last (n + 2))) x) := by
    rw [hmapsVal]
    convert C.upper (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨frame, closing, sigma, hf0, hc, hPL, hval, himage, hfib⟩ :=
    exists_signed_cyclic_tube_of_incident_frames t ht B J
      (fun j ↦ C.joint j.castSucc) (fun j ↦ C.jointPL j.castSucc) maps hmapsPL
      (fun j ↦ C.right j.castSucc) (fun j ↦ C.left j.succ)
      (C.left 0) (C.right (Fin.last (n + 2))) (fun _ ↦ true)
      (by intro j; simpa only [J, B, hsucc] using hcontact j)
      hupper hlower Jclose (C.joint (Fin.last (n + 2)))
      (by simpa only [Jclose, B, hlast] using hclose) hfirst' hlast' hfar
  have htime : t 0 = 0 ∧ t (Fin.last (n + 3)) = (n : ℝ) + 3 := by
    simp [t]
  have hpiece (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))) :
      ∃ j : Fin (n + 3), (x : C3).2 ∈ Icc (t j.castSucc) (t j.succ) := by
    apply ht.monotone.exists_mem_consecutive_Icc
    simpa only [htime.1, htime.2] using x.property.2
  have hsheet (k : Fin 2) (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))) :
      sigma x ∈ (D.marks (.inr k.castSucc)).space ↔ (x : C3).1 ∈ signedTubeSheet k := by
    obtain ⟨j, hj⟩ := hpiece x
    let y : ↥(signedTubeDiamond ×ˢ Icc (t j.castSucc) (t j.succ)) := ⟨x, x.property.1, hj⟩
    rw [hval j y, hmapsVal]
    exact (C.sheets j k _).symm.trans (signedTubeReflection_mem_sheet (frame j) k _)
  have haxis (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))) :
      sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0) := by
    obtain ⟨j, hj⟩ := hpiece x
    let y : ↥(signedTubeDiamond ×ˢ Icc (t j.castSucc) (t j.succ)) := ⟨x, x.property.1, hj⟩
    rw [hval j y, hmapsVal, ← C.axis]
    change signedTubeReflection (frame j) (x : C3).1 = (0, 0) ↔ _
    simpa only [signedTubeReflection_zero] using
      (signedTubeReflection (frame j)).injective.eq_iff
        (a := (x : C3).1) (b := (0, 0))
  have himage' : sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) =
      (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space := by
    apply Eq.trans _ hcover
    simpa only [htime.1, htime.2] using himage
  refine ⟨frame, closing, sigma, hf0, hc, ?_, himage', hsheet, haxis, ?_, ?_⟩
  · simpa only [htime.1, htime.2] using hPL
  · let _ : Fintype (D.marks (.inr 2)).faces := (D.marks_full (.inr 2)).2.1.fintype
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (haxis ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), ht⟩).mpr rfl
    · intro hz
      have hzN := D.complex.space_subset_barycentricNeighborhood
        (D.marks_full (.inr 2)).1 hz
      obtain ⟨x, hx, rfl⟩ := himage'.symm.subset hzN
      have hx0 := (haxis ⟨x, hx⟩).mp hz
      exact ⟨x.2, hx.2, congrArg sigma (Prod.ext hx0.symm rfl)⟩
  · rw [htime.1, htime.2] at hfib
    exact hfib

/-- Construct the complete model tube directly from the original polygon
component. The computed reflection is retained for the planar sign theorem. -/
theorem OrdinaryIntervalMarkedModel.exists_signed_circle_tube
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (n : ℕ) (closing : Fin 2 → Bool) (sigma : C3 → D.sample → ℝ × V3),
      FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space ∧
      MapsTo sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) D.complex.space ∧
      (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔
          (x : C3).1 ∈ signedTubeSheet k) ∧
      (∀ x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
        (D.marks (.inr 2)).space ∧
      ∀ x y : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            signedTubeReflection closing (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            signedTubeReflection closing (y : C3).1 = (x : C3).1) := by
  classical
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨n, p, hpi, hpv, hpf, ⟨C⟩⟩ := D.exists_circle_block_data hcore P hP hPi hPs
  obtain ⟨_, closing, sigma, _, _, hPL, himage, hsheet, haxis, haxisImage, hfib⟩ :=
    C.exists_cyclic_map D p hpi hpv hpf
  refine ⟨n, closing, sigma, hPL, himage, ?_, hsheet, haxis, haxisImage, hfib⟩
  intro x hx
  have hN := himage.subset (mem_image_of_mem sigma hx)
  have hsub := space_subset_of_le (D.complex.barycentricNeighborhood_le (D.marks (.inr 2))) hN
  exact D.complex.barycentricSubdivision_isSubdivision.space_eq ▸ hsub

/-- The actual finite PL partner transports the selected polygon to a literal
simple polygon on the whole mate component. -/
theorem OrdinaryDoubleCurveModel.exists_paired_circle_polygons
    (old : OrdinaryDoubleCurveModel e f R) {i : old.Index}
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (nP : Fin 2 → ℕ) (Pj : ∀ j, Polygon V2 (nP j + 3)),
      (∀ j, (Pj j).HasSimplicialEdges) ∧ (∀ j, Function.Injective (Pj j)) ∧
      ∀ j, (Pj j).boundary ℝ = old.pieces (if j = 0 then i else old.mate i) := by
  classical
  obtain ⟨g, hg, hgval⟩ := old.partnerPL
  have hsub : P.boundary ℝ ⊆ doubleLocusOn f (closedBall (0 : V2) 1) :=
    hPs ▸ old.piece_subset_double i
  have hinj : InjOn g (P.boundary ℝ) := by
    intro x hx y hy hxy
    have hp : old.partner ⟨x, hsub hx⟩ = old.partner ⟨y, hsub hy⟩ := by
      apply Subtype.ext
      simpa only [hgval] using hxy
    exact congrArg Subtype.val (old.partner.injective hp)
  obtain ⟨k, Q, hQi, hQ, hQs⟩ := P.exists_polygon_finitePL_image hP hPi hg hsub hinj
  let d := old.partner.restrictSubsets (old.piece_subset_double i)
    (old.piece_subset_double (old.mate i)) (old.partner_component_iff i)
  have hval (x : old.pieces i) : g x = (d x : V2) :=
    (hgval ⟨x, old.piece_subset_double i x.property⟩).symm
  have himage : g '' old.pieces i = old.pieces (old.mate i) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hval ⟨y, hy⟩]
      exact (d ⟨y, hy⟩).property
    · intro hx
      refine ⟨d.symm ⟨x, hx⟩, (d.symm ⟨x, hx⟩).property, ?_⟩
      rw [hval, d.apply_symm_apply]
  have hQpiece : Q.boundary ℝ = old.pieces (old.mate i) := by
    rw [hQs, hPs, himage]
  let nP : Fin 2 → ℕ := ![m, k]
  let Pj : ∀ j, Polygon V2 (nP j + 3) := Fin.cases P (Fin.cases Q (fun j ↦ j.elim0))
  refine ⟨nP, Pj, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hP
    · exact hQ
  · intro j
    fin_cases j
    · exact hPi
    · exact hQi
  · intro j
    fin_cases j
    · exact hPs
    · exact hQpiece

/-- The actual paired source polygons force identity monodromy for the
constructed whole tube. All model images and preimages remain exact. -/
theorem OrdinaryIntervalMarkedModel.exists_identity_circle_tube
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (n : ℕ) (sigma : C3 → D.sample → ℝ × V3),
      FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space ∧
      MapsTo sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) D.complex.space ∧
      (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔
          (x : C3).1 ∈ signedTubeSheet k) ∧
      (∀ x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
        (D.marks (.inr 2)).space ∧
      ∀ x ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3),
        ∀ y ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3),
          sigma x = sigma y ↔ x.1 = y.1 ∧
            (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = n + 3) ∨ (x.2 = n + 3 ∧ y.2 = 0)) := by
  classical
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨n, closing, sigma, hPL, himage, hK, hsheet, haxis, haxisImage, hfib⟩ :=
    D.exists_signed_circle_tube hcore P hP hPi hPs
  obtain ⟨nP, Pj, hPj, hPji, hPjs⟩ := old.exists_paired_circle_polygons P hP hPi hPs
  obtain ⟨_, hclosing, _⟩ := D.exists_paired_source_strips (by positivity : (0 : ℝ) < n + 3)
    sigma closing hPL hfib nP Pj hPj hPji hPjs hsheet haxis
  refine ⟨n, sigma, hPL, himage, hK, hsheet, haxis, haxisImage, ?_⟩
  intro x hx y hy
  rw [hfib ⟨x, hx⟩ ⟨y, hy⟩]
  simp only [Subtype.ext_iff, Prod.ext_iff, signedTubeReflection_apply,
    hclosing, ↓reduceIte, one_mul]
  constructor
  · rintro (h | h | h)
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨h.2.2, Or.inr (Or.inl ⟨h.1, h.2.1⟩)⟩
    · exact ⟨⟨h.2.2.1.symm, h.2.2.2.symm⟩, Or.inr (Or.inr ⟨h.2.1, h.1⟩)⟩
  · rintro ⟨hxy, ht | ht | ht⟩
    · exact Or.inl ⟨hxy, ht⟩
    · exact Or.inr (Or.inl ⟨ht.1, ht.2, hxy⟩)
    · exact Or.inr (Or.inr ⟨ht.2, ht.1, hxy.1.symm, hxy.2.symm⟩)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.OriginalPairedSourceAnnuli
section
set_option maxHeartbeats 1200000
/-!
# Source annuli constructed from the original paired circle

The original polygon component and its retained common marked model
construct the whole cyclic tube and both planar source annuli. All
closing signs are discharged by the original planar source geometry.
-/

set_option autoImplicit false
open Set Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
local notation "D2" => Metric.closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

theorem OrdinaryIntervalMarkedModel.exists_original_paired_source_annuli
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (N : ℕ) (sigma : C3 → D.sample → ℝ × V3) (tau : C3 → X)
      (A : Fin 2 → Set V2) (c : ∀ j, squareAnnulus L d ≃ₜ A j),
      FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3)) ∧
      sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3)) =
        (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space ∧
      MapsTo sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3)) D.complex.space ∧
      (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔ (x : C3).1 ∈ signedTubeSheet k) ∧
      (∀ x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (∀ x ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3),
        ∀ y ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3),
        sigma x = sigma y ↔ x.1 = y.1 ∧
          (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = N + 3) ∨ (x.2 = N + 3 ∧ y.2 = 0))) ∧
      tau = (fun z => (D.inverse (sigma (periodicTubeCoordinates L d 0 (N + 3) z)) : X)) ∧
      PolyhedralPLInCharts e tau (_root_.Dehn.identityTube L d) ∧
      MapsTo tau (_root_.Dehn.identityTube L d) (interior R) ∧
      (∀ z ∈ _root_.Dehn.identityTube L d, ∀ w ∈ _root_.Dehn.identityTube L d,
        tau z = tau w ↔ z.1 = w.1 ∧
          (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∧
      tau '' _root_.Dehn.identityTube L d =
        (fun z => (D.inverse z : X)) ''
          (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space ∧
      (∀ j : Fin 2, ∀ z ∈ _root_.Dehn.identityTube L d,
        tau z ∈ f '' (D.source j.castSucc).space ↔
          z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
      (∀ j : Fin 2, ∀ z ∈ _root_.Dehn.identityTube L d,
        tau z ∈ f '' (D.clips j.castSucc).space ↔
          z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
      (∀ j, (c j).IsFinitePL ∧ (c j).symm.IsFinitePL) ∧
      (∀ j, A j ⊆ (D.clips j.castSucc).space) ∧ Disjoint (A 0) (A 1) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f (c j ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩) =
        tau (sourceTubeDiagonal j u, s)) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        D.graph (f (c j ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩)) =
        sigma (periodicTubeCoordinates L d 0 (N + 3) (sourceTubeDiagonal j u, s))) ∧
      (∀ j (p : squareAnnulus L d),
        (c j p : V2) ∈ old.pieces (if j = 0 then i else old.mate i) ↔ depth L p = 0) ∧
      (∀ j, (fun p : squareAnnulus L d => (c j p : V2)) '' {p | depth L p = 0} =
        old.pieces (if j = 0 then i else old.mate i)) ∧
      D2 ∩ f ⁻¹' (tau '' _root_.Dehn.identityTube L d) = A 0 ∪ A 1 := by
  classical
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨N, closing, sigma, hPL, himage, hK, hsheet, haxis, haxisImage, hfib⟩ :=
    D.exists_signed_circle_tube hcore P hP hPi hPs
  obtain ⟨n, Q, hQ, hQi, hQs⟩ := old.exists_paired_circle_polygons P hP hPi hPs
  obtain ⟨A, c, hclosing, hc, hA, hdis, hvalue, hgraph, hmiddle, hmiddleImage, hpre⟩ :=
    D.exists_paired_source_annuli (by positivity : (0 : ℝ) < N + 3) hd hwidth
      sigma closing hPL hK hfib n Q hQ hQi hQs hsheet haxis haxisImage
  have hfib' : ∀ x ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3),
      ∀ y ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (N + 3),
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = N + 3) ∨ (x.2 = N + 3 ∧ y.2 = 0)) := by
    intro x hx y hy
    rw [hfib ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [Subtype.ext_iff, Prod.ext_iff, signedTubeReflection_apply,
      hclosing, ↓reduceIte, one_mul, Prod.eta]
    simp [and_or_left, and_assoc, and_comm, and_left_comm, eq_comm]
  have hL : 0 < L := by linarith
  have hN : (0 : ℝ) < N + 3 := by positivity
  let sigma' := sigma ∘ periodicTubeCoordinates L d 0 (N + 3)
  let tau : C3 → X := (fun z => (D.inverse z : X)) ∘ sigma'
  have hsigma' : FinitePiecewiseAffineOn sigma' (_root_.Dehn.identityTube L d) :=
    hPL.comp (periodicTubeCoordinates_finitePL hL hd 0 (N + 3))
      (periodicTubeCoordinates_mapsTo hL hd hN)
  have hsigmaK : MapsTo sigma' (_root_.Dehn.identityTube L d) D.complex.space :=
    fun z hz => hK (periodicTubeCoordinates_mapsTo hL hd hN hz)
  have htauPL : PolyhedralPLInCharts e tau (_root_.Dehn.identityTube L d) := by
    obtain ⟨J, hJ, hJs, hJa⟩ := hsigma'
    have hh := D.inverse_PL.comp_finitePiecewiseAffineOn J hJ
      (show FinitePiecewiseAffineOn sigma' J.space from ⟨J, hJ, rfl, hJa⟩)
      (by simpa only [hJs] using hsigmaK)
    simpa only [hJs] using hh
  have htauFib : ∀ z ∈ _root_.Dehn.identityTube L d, ∀ w ∈ _root_.Dehn.identityTube L d,
      tau z = tau w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
    intro z hz w hw
    have heq : tau z = tau w ↔ sigma' z = sigma' w := by
      constructor
      · intro h
        exact (D.graph_inverse _ (hsigmaK hz)).symm.trans
          ((congrArg D.graph h).trans (D.graph_inverse _ (hsigmaK hw)))
      · exact congrArg (fun q => (D.inverse q : X))
    exact heq.trans (normalized_identity_tube_fibers hL hd hN sigma hfib' z hz w hw)
  have htauImage : tau '' _root_.Dehn.identityTube L d =
      (fun z => (D.inverse z : X)) ''
        (D.complex.barycentricNeighborhood (D.marks (.inr 2))).space := by
    change ((fun z => (D.inverse z : X)) ∘
      (sigma ∘ periodicTubeCoordinates L d 0 (N + 3))) '' _ = _
    rw [image_comp, image_comp, periodicTubeCoordinates_image hL hd hN, himage]
  have htauSheet (j : Fin 2) (z : C3) (hz : z ∈ _root_.Dehn.identityTube L d) :
      tau z ∈ f '' (D.source j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    exact (D.mem_mark_image (D.marks_image j.castSucc) (sigma' z) (hsigmaK hz)).symm.trans
      ((hsheet j ⟨_, periodicTubeCoordinates_mapsTo hL hd hN hz⟩).trans
        (periodicTubeCoordinates_sheet hL hd hN j z hz))
  have htauClip (j : Fin 2) (z : C3) (hz : z ∈ _root_.Dehn.identityTube L d) :
      tau z ∈ f '' (D.clips j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    apply Iff.trans _ (htauSheet j z hz)
    constructor
    · rintro ⟨x, hx, hval⟩
      exact ⟨x, ((D.clips_data j.castSucc).2.1.subset hx).1, hval⟩
    · rintro ⟨x, hx, hval⟩
      refine ⟨x, (D.clips_data j.castSucc).2.1.symm.subset ⟨hx, ?_⟩, hval⟩
      change f x ∈ D.core
      exact hval.symm ▸ (D.inverse (sigma' z)).property
  refine ⟨N, sigma, tau, A, c, hPL, himage, hK, hsheet, haxis, hfib', rfl, htauPL,
    (fun z _ => hcore (D.inverse (sigma' z)).property), htauFib, htauImage,
    htauSheet, htauClip, hc, hA, hdis, hvalue, hgraph, ?_, ?_, hpre⟩
  · intro j p
    exact (hQs j) ▸ hmiddle j p
  · intro j
    exact (hmiddleImage j).trans (hQs j)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.WholeComponents
section
set_option maxHeartbeats 1200000
/-!
# Whole old components outside the actual paired collars

The original branch geometry isolates exactly the selected component in
each source clip. Every other old double component therefore avoids the
whole annuli and their seams, and connectedness determines its side of
each canonical collar. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry Topology PLAnnularStrip

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The whole actual branch clip contains precisely its selected double
component; no other old double point can lie in the model core. -/
theorem OrdinaryIntervalMarkedModel.clip_inter_double_locus
    (D : OrdinaryIntervalMarkedModel old i) (j : Fin 2) :
    (D.clips j.castSucc).space ∩ doubleLocusOn f D2 =
      old.pieces (if j = 0 then i else old.mate i) := by
  have hinj (k : Fin 2) : InjOn f (D.source k.castSucc).space := by
    have he : IsEmbedding (fun x : (D.source k.castSucc).space ↦ f x) := by
      fin_cases k
      · exact D.left_embedding
      · exact D.right_embedding
    intro x hx y hy hxy
    exact congrArg Subtype.val (he.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  ext x
  constructor
  · rintro ⟨hxclip, hxdouble⟩
    have hxsource := ((D.clips_data j.castSucc).2.1.subset hxclip).1
    have hxcore := ((D.clips_data j.castSucc).2.1.subset hxclip).2
    let y := old.partner ⟨x, hxdouble⟩
    have hfy : f y = f x := old.partner_value ⟨x, hxdouble⟩
    have hycore : f y ∈ D.core := hfy ▸ hxcore
    have hysource := D.full_preimage y y.property.1 (D.core_subset hycore)
    have hyother : (y : V2) ∈ (D.source j.rev.castSucc).space := by
      fin_cases j
      · rcases hysource with hy0 | hy1
        · exact False.elim (old.partner_free ⟨x, hxdouble⟩
            (hinj 0 hy0 hxsource hfy))
        · exact hy1
      · rcases hysource with hy0 | hy1
        · exact hy0
        · exact False.elim (old.partner_free ⟨x, hxdouble⟩
            (hinj 1 hy1 hxsource hfy))
    have himages : f x ∈ f '' (D.source 0).space ∩ f '' (D.source 1).space := by
      fin_cases j
      · exact ⟨⟨x, hxsource, rfl⟩, ⟨y, hyother, hfy⟩⟩
      · exact ⟨⟨y, hyother, hfy⟩, ⟨x, hxsource, rfl⟩⟩
    have hphysical := D.intersection.subset ⟨D.core_subset hxcore, himages⟩
    have hpieces := (old.piece_image_preimage i x hxdouble.1).mp hphysical
    fin_cases j
    · rcases hpieces with hi | hm
      · exact hi
      · exact False.elim (disjoint_left.mp D.disjoint hxsource (D.right_contains hm))
    · rcases hpieces with hi | hm
      · exact False.elim (disjoint_left.mp D.disjoint (D.left_contains hi) hxsource)
      · exact hm
  · intro hx
    have hxdouble := old.piece_subset_double (if j = 0 then i else old.mate i) hx
    have hxsource : x ∈ (D.source j.castSucc).space := by
      fin_cases j
      · exact D.left_contains hx
      · exact D.right_contains hx
    have hphysical : f x ∈ f '' old.pieces i := by
      fin_cases j
      · exact mem_image_of_mem f hx
      · exact (old.piece_image_mate i).subset (mem_image_of_mem f hx)
    exact ⟨(D.clips_data j.castSucc).2.1.symm.subset
      ⟨hxsource, show f x ∈ D.core from interior_subset (D.core_neighborhood hphysical)⟩,
      hxdouble⟩

/-- Every actual collar inside its branch clip and containing its full middle
circle meets the old double locus in precisely that whole middle circle. -/
theorem OrdinaryIntervalMarkedModel.annuli_inter_double_locus
    (D : OrdinaryIntervalMarkedModel old i) (A : Fin 2 → Set V2)
    (hA : ∀ j, A j ⊆ (D.clips j.castSucc).space)
    (hselected : ∀ j, old.pieces (if j = 0 then i else old.mate i) ⊆ A j) :
    (∀ j, A j ∩ doubleLocusOn f D2 = old.pieces (if j = 0 then i else old.mate i)) ∧
      ∀ k, k ≠ i → k ≠ old.mate i → ∀ j, Disjoint (old.pieces k) (A j) := by
  have hinter (j : Fin 2) : A j ∩ doubleLocusOn f D2 =
      old.pieces (if j = 0 then i else old.mate i) := by
    apply Subset.antisymm
    · rintro x ⟨hx, hd⟩
      exact (D.clip_inter_double_locus j).subset ⟨hA j hx, hd⟩
    · intro x hx
      exact ⟨hselected j hx, old.piece_subset_double _ hx⟩
  refine ⟨hinter, ?_⟩
  intro k hki hkm j
  apply disjoint_left.mpr
  intro x hx hxA
  have hxs := (hinter j).subset ⟨hxA, old.piece_subset_double k hx⟩
  fin_cases j
  · exact disjoint_left.mp (old.disjoint hki) hx hxs
  · exact disjoint_left.mp (old.disjoint hkm) hx hxs

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.ComponentRetention
section
set_option maxHeartbeats 1200000
/-!
# Component locations for actual paired polygon collars

Avoidance of the whole closed collar forces a connected component into
its inner disk or outside its outer disk. Disjoint collars therefore have
strictly separated nested cores or disjoint outer disks.
-/

set_option autoImplicit false
open Set Metric Geometry Topology PLAnnularStrip

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- A connected set avoiding an entire closed collar is wholly inside the
inner region or wholly outside the outer closed region. -/
theorem connected_sides_of_disjoint_closed_collar
    {E : Type*} [TopologicalSpace E] {U A B : Set E}
    (hU : IsPreconnected U) (hA : IsClosed A) (hAB : A ⊆ B)
    (havoid : Disjoint U (B \ interior A)) :
    U ⊆ interior A ∨ U ⊆ Bᶜ := by
  have hfront : frontier A ⊆ B \ interior A := by
    intro x hx
    exact ⟨hAB (hA.closure_eq ▸ hx.1), hx.2⟩
  rcases component_sides_of_disjoint_frontier hU hA (havoid.mono_right hfront)
      with hi | ho
  · exact Or.inl hi
  · exact Or.inr (fun x hx hxB ↦ disjoint_left.mp havoid hx
      ⟨hxB, fun hxint ↦ ho hx (interior_subset hxint)⟩)

private theorem polygon_region_facts {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P) :
    interior (closure P.inside) = P.inside ∧
      frontier (closure P.inside) = P.boundary ℝ := by
  obtain ⟨_, hi, hf, _⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hPi (convex_univ : Convex ℝ (univ : Set V2))
      (subset_univ _)
  exact ⟨hi, hf⟩

/-- Both full polygon seams lie in their actual closed collar. -/
theorem polygon_collar_boundary_subsets {m n : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hIi : Function.Injective I)
    (hnest : closure I.inside ⊆ P.inside) :
    P.boundary ℝ ⊆ closure P.inside \ I.inside ∧
      I.boundary ℝ ⊆ closure P.inside \ I.inside := by
  obtain ⟨hiP, hfP⟩ := polygon_region_facts P hP hPi
  obtain ⟨hiI, hfI⟩ := polygon_region_facts I hI hIi
  constructor
  · intro x hx
    have hxf : x ∈ frontier (closure P.inside) := hfP.symm ▸ hx
    refine ⟨by simpa using hxf.1, ?_⟩
    intro hxI
    exact hxf.2 (hiP.symm ▸ hnest (subset_closure hxI))
  · intro x hx
    have hxf : x ∈ frontier (closure I.inside) := hfI.symm ▸ hx
    have hxI : x ∈ closure I.inside := by simpa using hxf.1
    exact ⟨subset_closure (hnest hxI), fun hxi ↦ hxf.2 (hiI.symm ▸ hxi)⟩

/-- An unaffected connected component is entirely inside the inner polygon,
or entirely outside the outer closed polygon disk. -/
theorem polygon_collar_component_sides {m n : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hI : I.HasSimplicialEdges) (hIi : Function.Injective I)
    (hnest : closure I.inside ⊆ P.inside)
    {U : Set V2} (hU : IsPreconnected U)
    (havoid : Disjoint U (closure P.inside \ I.inside)) :
    U ⊆ I.inside ∨ U ⊆ (closure P.inside)ᶜ := by
  have hi := (polygon_region_facts I hI hIi).1
  have h := connected_sides_of_disjoint_closed_collar hU isClosed_closure
    (hnest.trans subset_closure) (by simpa only [hi] using havoid)
  simpa only [hi] using h

/-- Strict boundary containment transports the whole closed polygon disk in
the original two-coordinate source plane. -/
theorem polygon_closed_inside_subset_of_boundary_inside {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hQi : Function.Injective Q)
    (hboundary : Q.boundary ℝ ⊆ P.inside) : closure Q.inside ⊆ P.inside := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P' := P.affineImage a.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q' := Q.affineImage a.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.affineImage_of_leftInvOn hP hPi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hq := Q.affineImage_of_leftInvOn hQ hQi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hb : Q'.boundary ℝ ⊆ P'.inside := by
    rw [Polygon.affineImage_boundary, Polygon.inside_linearImage]
    exact image_mono hboundary
  have h := P'.closure_inside_subset_inside_of_boundary_subset_inside Q'
    hp.2.1 hp.1 hq.2.1 hq.1 hb
  change closure (Q.affineImage _).inside ⊆ (P.affineImage _).inside at h
  rw [Q.closure_inside_linearImage a, P.inside_linearImage a] at h
  intro x hx
  exact a.injective.mem_set_image.mp (h (mem_image_of_mem a hx))

private theorem polygon_closed_regions_cases {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hQi : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) :
    closure Q.inside ⊆ P.inside ∨ closure P.inside ⊆ Q.inside ∨
      Disjoint (closure P.inside) (closure Q.inside) := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P' := P.affineImage a.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q' := Q.affineImage a.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.affineImage_of_leftInvOn hP hPi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hq := Q.affineImage_of_leftInvOn hQ hQi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hd : Disjoint (P'.boundary ℝ) (Q'.boundary ℝ) := by
    rw [Polygon.affineImage_boundary, Polygon.affineImage_boundary]
    exact hdis.image a.injective.injOn (subset_univ _) (subset_univ _)
  have h := P'.closed_inside_nested_or_disjoint Q' hp.2.1 hp.1 hq.2.1 hq.1 hd
  change closure (P.affineImage _).inside ⊆ (Q.affineImage _).inside ∨
    closure (Q.affineImage _).inside ⊆ (P.affineImage _).inside ∨ _ at h
  rw [P.closure_inside_linearImage a, Q.closure_inside_linearImage a,
    P.inside_linearImage a, Q.inside_linearImage a] at h
  rcases h with h | h | h
  · exact Or.inr (Or.inl (fun x hx ↦ a.injective.mem_set_image.mp (h (mem_image_of_mem a hx))))
  · exact Or.inl (fun x hx ↦ a.injective.mem_set_image.mp (h (mem_image_of_mem a hx)))
  · exact Or.inr (Or.inr (disjoint_left.mpr (fun x hx hy ↦
      disjoint_left.mp h (mem_image_of_mem a hx) (mem_image_of_mem a hy))))

private theorem polygon_boundary_connected {m : ℕ} (P : Polygon V2 (m + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P) :
    IsConnected (P.boundary ℝ) := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P' := P.affineImage a.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.affineImage_of_leftInvOn hP hPi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have h := (P'.isConnected_boundary hp.2.1 hp.1).image a.symm a.symm.continuous.continuousOn
  simpa only [P', Polygon.affineImage_boundary, image_image, ContinuousLinearEquiv.coe_toLinearEquiv,
    AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, a.symm_apply_apply,
    image_id'] using h

/-- Disjoint full polygon collars have separated nested cores or disjoint
outer disks. The nesting is strengthened to the other collar's inner disk. -/
theorem disjoint_polygon_collars_source_cases {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.HasSimplicialEdges) (hP₀i : Function.Injective P₀)
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hP₁ : P₁.HasSimplicialEdges) (hP₁i : Function.Injective P₁)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hdis : Disjoint (closure P₀.inside \ I₀.inside) (closure P₁.inside \ I₁.inside)) :
    closure P₁.inside ⊆ I₀.inside ∨ closure P₀.inside ⊆ I₁.inside ∨
      Disjoint (closure P₀.inside) (closure P₁.inside) := by
  have hb₀ := (polygon_collar_boundary_subsets P₀ I₀ hP₀ hP₀i hI₀ hI₀i hn₀).1
  have hb₁ := (polygon_collar_boundary_subsets P₁ I₁ hP₁ hP₁i hI₁ hI₁i hn₁).1
  have hside₁ := polygon_collar_component_sides P₀ I₀ hI₀ hI₀i hn₀
    (polygon_boundary_connected P₁ hP₁ hP₁i).isPreconnected (hdis.symm.mono_left hb₁)
  have hside₀ := polygon_collar_component_sides P₁ I₁ hI₁ hI₁i hn₁
    (polygon_boundary_connected P₀ hP₀ hP₀i).isPreconnected (hdis.mono_left hb₀)
  rcases polygon_closed_regions_cases P₀ P₁ hP₀ hP₀i hP₁ hP₁i (hdis.mono hb₀ hb₁)
      with hn | hn | hd
  · rcases hside₁ with hi | ho
    · exact Or.inl (polygon_closed_inside_subset_of_boundary_inside I₀ P₁ hI₀ hI₀i hP₁ hP₁i hi)
    · exact False.elim (ho (P₁.vertex_mem_boundary 0)
        (subset_closure (hn (hb₁ (P₁.vertex_mem_boundary 0)).1)))
  · rcases hside₀ with hi | ho
    · exact Or.inr (Or.inl
        (polygon_closed_inside_subset_of_boundary_inside I₁ P₀ hI₁ hI₁i hP₀ hP₀i hi))
    · exact False.elim (ho (P₀.vertex_mem_boundary 0)
        (subset_closure (hn (hb₀ (P₀.vertex_mem_boundary 0)).1)))
  · exact Or.inr (Or.inr hd)

/-- Every actual zero-depth point is strictly between both polygon seams. -/
theorem square_annulus_middle_between_polygons {m n : ℕ} {L d : ℝ}
    (hd : 0 < d) {A : Set V2} (c : squareAnnulus L d ≃ₜ A)
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hIi : Function.Injective I)
    (hcarrier : A = closure P.inside \ I.inside) (reverse : Bool)
    (hout : ∀ p, (c p : V2) ∈ P.boundary ℝ ↔ depth L p = if reverse then d else -d)
    (hin : ∀ p, (c p : V2) ∈ I.boundary ℝ ↔ depth L p = if reverse then -d else d)
    (p : squareAnnulus L d) (hp : depth L p = 0) :
    (c p : V2) ∈ P.inside \ closure I.inside := by
  obtain ⟨hiP, hfP⟩ := polygon_region_facts P hP hPi
  obtain ⟨hiI, hfI⟩ := polygon_region_facts I hI hIi
  have hc := hcarrier.subset (c p).property
  have hnotP : (c p : V2) ∉ P.boundary ℝ := by
    intro h
    have h' := (hout p).mp h
    cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' <;> linarith
  have hnotI : (c p : V2) ∉ I.boundary ℝ := by
    intro h
    have h' := (hin p).mp h
    cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' <;> linarith
  constructor
  · by_contra h
    exact hnotP (hfP ▸ ⟨subset_closure hc.1, fun hx ↦ h (hiP ▸ hx)⟩)
  · intro hx
    exact hnotI (hfI ▸ ⟨subset_closure hx, fun hx ↦ hc.2 (hiI ▸ hx)⟩)

/-- Whole-component alternatives for the nested surgery source. -/
theorem nested_collar_component_location {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    {U : Set V2} (hU : IsPreconnected U) (hUD : U ⊆ D2)
    (havoid₀ : Disjoint U (closure P₀.inside \ I₀.inside))
    (havoid₁ : Disjoint U (closure P₁.inside \ I₁.inside)) :
    U ⊆ I₁.inside ∨ U ⊆ D2 \ closure P₀.inside ∨
      U ⊆ I₀.inside \ closure P₁.inside := by
  rcases polygon_collar_component_sides P₁ I₁ hI₁ hI₁i hn₁ hU havoid₁ with hi | ho₁
  · exact Or.inl hi
  rcases polygon_collar_component_sides P₀ I₀ hI₀ hI₀i hn₀ hU havoid₀ with hi₀ | ho₀
  · exact Or.inr (Or.inr (fun x hx ↦ ⟨hi₀ hx, ho₁ hx⟩))
  · exact Or.inr (Or.inl (fun x hx ↦ ⟨hUD hx, ho₀ hx⟩))

/-- Avoiding both collars makes a connected old component wholly retained or
wholly removed by the nested construction. -/
theorem nested_collar_component_retained_or_disjoint {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    {U : Set V2} (hU : IsPreconnected U) (hUD : U ⊆ D2)
    (havoid₀ : Disjoint U (closure P₀.inside \ I₀.inside))
    (havoid₁ : Disjoint U (closure P₁.inside \ I₁.inside)) :
    U ⊆ closure I₁.inside ∪ (D2 \ P₀.inside) ∨
      Disjoint U (closure I₁.inside ∪ (D2 \ P₀.inside)) := by
  rcases nested_collar_component_location P₀ I₀ P₁ I₁ hI₀ hI₀i hI₁ hI₁i hn₀ hn₁
      hU hUD havoid₀ havoid₁ with hi | ho | hm
  · exact Or.inl (fun x hx ↦ Or.inl (subset_closure (hi hx)))
  · exact Or.inl (fun x hx ↦ Or.inr ⟨(ho hx).1,
      fun hxp ↦ (ho hx).2 (subset_closure hxp)⟩)
  · apply Or.inr
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with hi | ho
    · exact (hm hx).2 (subset_closure (hn₁ hi))
    · exact ho.2 (hn₀ (subset_closure (hm hx).1))

/-- In the disjoint case every unaffected whole component lies in one retained
inner disk or in the common exterior. -/
theorem disjoint_collar_component_retained_piece {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    {U : Set V2} (hU : IsPreconnected U) (hUD : U ⊆ D2)
    (havoid₀ : Disjoint U (closure P₀.inside \ I₀.inside))
    (havoid₁ : Disjoint U (closure P₁.inside \ I₁.inside)) :
    U ⊆ I₀.inside ∨ U ⊆ I₁.inside ∨ U ⊆ D2 \ (closure P₀.inside ∪ closure P₁.inside) := by
  rcases polygon_collar_component_sides P₀ I₀ hI₀ hI₀i hn₀ hU havoid₀ with hi | ho₀
  · exact Or.inl hi
  rcases polygon_collar_component_sides P₁ I₁ hI₁ hI₁i hn₁ hU havoid₁ with hi | ho₁
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (fun x hx ↦ ⟨hUD hx, fun h ↦ h.elim (ho₀ hx) (ho₁ hx)⟩))

/-- Retained old points avoiding the actual two seams avoid the entire closed
replacement band, including both of its boundary components. -/
theorem nested_retained_avoids_closed_band {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hQi : Function.Injective Q)
    {G : Set V2} (hseams : Disjoint G (P.boundary ℝ ∪ Q.boundary ℝ)) :
    Disjoint ((closure Q.inside ∪ (D2 \ P.inside)) ∩ G)
      (closure P.inside \ Q.inside) := by
  obtain ⟨hiP, hfP⟩ := polygon_region_facts P hP hPi
  obtain ⟨hiQ, hfQ⟩ := polygon_region_facts Q hQ hQi
  apply disjoint_left.mpr
  rintro x ⟨hk, hg⟩ ⟨hPcl, hQnot⟩
  apply disjoint_left.mp hseams hg
  rcases hk with hQcl | ho
  · exact Or.inr (hfQ ▸ ⟨subset_closure hQcl, fun h ↦ hQnot (hiQ ▸ h)⟩)
  · exact Or.inl (hfP ▸ ⟨subset_closure hPcl, fun h ↦ ho.2 (hiP ▸ h)⟩)

/-- In the disjoint case the retained source meets the old collars only at
their seams, so retained old double points avoid both whole collars. -/
theorem disjoint_retained_avoids_closed_collars {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.HasSimplicialEdges) (hP₀i : Function.Injective P₀)
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hP₁ : P₁.HasSimplicialEdges) (hP₁i : Function.Injective P₁)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hdis : Disjoint (closure P₀.inside) (closure P₁.inside))
    {G : Set V2} (hseams₀ : Disjoint G (P₀.boundary ℝ ∪ I₀.boundary ℝ))
    (hseams₁ : Disjoint G (P₁.boundary ℝ ∪ I₁.boundary ℝ)) :
    Disjoint (((closure I₀.inside ∪ closure I₁.inside) ∪
      (D2 \ (P₀.inside ∪ P₁.inside))) ∩ G)
      ((closure P₀.inside \ I₀.inside) ∪ (closure P₁.inside \ I₁.inside)) := by
  have h₀ := nested_retained_avoids_closed_band P₀ I₀ hP₀ hP₀i hI₀ hI₀i hseams₀
  have h₁ := nested_retained_avoids_closed_band P₁ I₁ hP₁ hP₁i hI₁ hI₁i hseams₁
  apply disjoint_left.mpr
  rintro x ⟨hk, hg⟩ (hc₀ | hc₁)
  · rcases hk with (hi₀ | hi₁) | ho
    · exact disjoint_left.mp h₀ ⟨Or.inl hi₀, hg⟩ hc₀
    · exact disjoint_left.mp hdis hc₀.1 (subset_closure (hn₁ hi₁))
    · exact disjoint_left.mp h₀ ⟨Or.inr ⟨ho.1, fun h ↦ ho.2 (Or.inl h)⟩, hg⟩ hc₀
  · rcases hk with (hi₀ | hi₁) | ho
    · exact disjoint_left.mp hdis (subset_closure (hn₀ hi₀)) hc₁.1
    · exact disjoint_left.mp h₁ ⟨Or.inl hi₁, hg⟩ hc₁
    · exact disjoint_left.mp h₁ ⟨Or.inr ⟨ho.1, fun h ↦ ho.2 (Or.inr h)⟩, hg⟩ hc₁

end Dehn

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- On the same actual annulus and canonical collar used by surgery, the
selected component is strictly between the seams and every other component
avoids the whole collar. All old double points avoid both seam polygons. -/
theorem OrdinaryIntervalMarkedModel.actual_collar_component_geometry
    (D : OrdinaryIntervalMarkedModel old i) (j : Fin 2)
    {A : Set V2} {L d : ℝ} (hd : 0 < d) (c : squareAnnulus L d ≃ₜ A)
    (hA : A ⊆ (D.clips j.castSucc).space)
    (hmiddle : (fun p : squareAnnulus L d ↦ (c p : V2)) '' {p | depth L p = 0} =
      old.pieces (if j = 0 then i else old.mate i))
    {m n : ℕ} (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hPi : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hIi : Function.Injective I)
    (hnest : closure I.inside ⊆ P.inside)
    (hcarrier : A = closure P.inside \ I.inside) (reverse : Bool)
    (hout : ∀ p, (c p : V2) ∈ P.boundary ℝ ↔ depth L p = if reverse then d else -d)
    (hin : ∀ p, (c p : V2) ∈ I.boundary ℝ ↔ depth L p = if reverse then -d else d) :
    old.pieces (if j = 0 then i else old.mate i) ⊆ P.inside \ closure I.inside ∧
      Disjoint (doubleLocusOn f D2) (P.boundary ℝ ∪ I.boundary ℝ) ∧
      ∀ k, k ≠ (if j = 0 then i else old.mate i) →
        Disjoint (old.pieces k) (closure P.inside \ I.inside) := by
  have hstrict : old.pieces (if j = 0 then i else old.mate i) ⊆
      P.inside \ closure I.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hmiddle.symm.subset hx
    exact _root_.Dehn.square_annulus_middle_between_polygons hd c P I hP hPi hI hIi
      hcarrier reverse hout hin p hp
  have htrace (x : V2) (hx : x ∈ A) (hd : x ∈ doubleLocusOn f D2) :
      x ∈ old.pieces (if j = 0 then i else old.mate i) :=
    (D.clip_inter_double_locus j).subset ⟨hA hx, hd⟩
  have hb := _root_.Dehn.polygon_collar_boundary_subsets P I hP hPi hI hIi hnest
  refine ⟨hstrict, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hxb
    have hxA : x ∈ A := hcarrier.symm.subset (hxb.elim (fun h => hb.1 h) (fun h => hb.2 h))
    obtain ⟨p, hp, hpx⟩ := hmiddle.symm.subset (htrace x hxA hx)
    change (c p : V2) = x at hpx
    change depth L (p : (ℝ × ℝ)) = 0 at hp
    rcases hxb with hxP | hxI
    · have hxp : (c p : V2) ∈ P.boundary ℝ := by rw [hpx]; exact hxP
      have h := (hout p).mp hxp
      cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> linarith [hp]
    · have hxi : (c p : V2) ∈ I.boundary ℝ := by rw [hpx]; exact hxI
      have h := (hin p).mp hxi
      cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> linarith [hp]
  · intro k hk
    apply disjoint_left.mpr
    intro x hx hxC
    exact disjoint_left.mp (old.disjoint hk) hx
      (htrace x (hcarrier.symm.subset hxC) (old.piece_subset_double k hx))

/-- Whole actual components in the nested retained source, with both selected
components removed and no retained old double point on the closed band. The
geometric premises are the conclusions for the same two actual collars. -/
theorem OrdinaryDoubleCurveModel.nested_collar_retention
    (old : OrdinaryDoubleCurveModel e f R) (a b : old.Index)
    {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.HasSimplicialEdges) (hP₀i : Function.Injective P₀)
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hnested : closure P₁.inside ⊆ I₀.inside)
    (hselected₀ : old.pieces a ⊆ P₀.inside \ closure I₀.inside)
    (hselected₁ : old.pieces b ⊆ P₁.inside \ closure I₁.inside)
    (havoid₀ : ∀ k, k ≠ a → Disjoint (old.pieces k) (closure P₀.inside \ I₀.inside))
    (havoid₁ : ∀ k, k ≠ b → Disjoint (old.pieces k) (closure P₁.inside \ I₁.inside))
    (hseam₀ : Disjoint (doubleLocusOn f D2) (P₀.boundary ℝ ∪ I₀.boundary ℝ))
    (hseam₁ : Disjoint (doubleLocusOn f D2) (P₁.boundary ℝ ∪ I₁.boundary ℝ)) :
    let K := closure I₁.inside ∪ (D2 \ P₀.inside)
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      Disjoint (old.pieces a ∪ old.pieces b) K ∧
      ¬ old.pieces a ⊆ K ∧ ¬ old.pieces b ⊆ K ∧
      Disjoint (K ∩ doubleLocusOn f D2) (closure P₀.inside \ I₁.inside) := by
  let K := closure I₁.inside ∪ (D2 \ P₀.inside)
  have ha : Disjoint (old.pieces a) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with hi | ho
    · exact (hselected₀ hx).2 (subset_closure (hnested (subset_closure (hn₁ hi))))
    · exact ho.2 (hselected₀ hx).1
  have hb : Disjoint (old.pieces b) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with hi | ho
    · exact (hselected₁ hx).2 hi
    · exact ho.2 (hn₀ (subset_closure (hnested (subset_closure (hselected₁ hx).1))))
  refine ⟨?_, disjoint_union_left.mpr ⟨ha, hb⟩, ?_, ?_, ?_⟩
  · intro k
    by_cases hka : k = a
    · exact Or.inr (hka ▸ ha)
    by_cases hkb : k = b
    · exact Or.inr (hkb ▸ hb)
    exact _root_.Dehn.nested_collar_component_retained_or_disjoint
      P₀ I₀ P₁ I₁ hI₀ hI₀i hI₁ hI₁i hn₀ hn₁ (old.connected k).isPreconnected
      (fun x hx ↦ (old.piece_subset_double k hx).1) (havoid₀ k hka) (havoid₁ k hkb)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected a).nonempty
    exact disjoint_left.mp ha hx (h hx)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected b).nonempty
    exact disjoint_left.mp hb hx (h hx)
  · apply _root_.Dehn.nested_retained_avoids_closed_band P₀ I₁ hP₀ hP₀i hI₁ hI₁i
    exact disjoint_union_right.mpr
      ⟨hseam₀.mono_right subset_union_left, hseam₁.mono_right subset_union_right⟩

/-- Whole actual components in the disjoint retained source. Every unselected
component survives whole; both selected components and all collar seams are
excluded from the retained double locus. -/
theorem OrdinaryDoubleCurveModel.disjoint_collar_retention
    (old : OrdinaryDoubleCurveModel e f R) (a b : old.Index)
    {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.HasSimplicialEdges) (hP₀i : Function.Injective P₀)
    (hI₀ : I₀.HasSimplicialEdges) (hI₀i : Function.Injective I₀)
    (hP₁ : P₁.HasSimplicialEdges) (hP₁i : Function.Injective P₁)
    (hI₁ : I₁.HasSimplicialEdges) (hI₁i : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hdis : Disjoint (closure P₀.inside) (closure P₁.inside))
    (hselected₀ : old.pieces a ⊆ P₀.inside \ closure I₀.inside)
    (hselected₁ : old.pieces b ⊆ P₁.inside \ closure I₁.inside)
    (havoid₀ : ∀ k, k ≠ a → Disjoint (old.pieces k) (closure P₀.inside \ I₀.inside))
    (havoid₁ : ∀ k, k ≠ b → Disjoint (old.pieces k) (closure P₁.inside \ I₁.inside))
    (hseam₀ : Disjoint (doubleLocusOn f D2) (P₀.boundary ℝ ∪ I₀.boundary ℝ))
    (hseam₁ : Disjoint (doubleLocusOn f D2) (P₁.boundary ℝ ∪ I₁.boundary ℝ)) :
    let K := (closure I₀.inside ∪ closure I₁.inside) ∪ (D2 \ (P₀.inside ∪ P₁.inside))
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      (∀ k, k ≠ a → k ≠ b → old.pieces k ⊆ K) ∧
      Disjoint (old.pieces a ∪ old.pieces b) K ∧
      ¬ old.pieces a ⊆ K ∧ ¬ old.pieces b ⊆ K ∧
      Disjoint (K ∩ doubleLocusOn f D2)
        ((closure P₀.inside \ I₀.inside) ∪ (closure P₁.inside \ I₁.inside)) := by
  let K := (closure I₀.inside ∪ closure I₁.inside) ∪ (D2 \ (P₀.inside ∪ P₁.inside))
  have ha : Disjoint (old.pieces a) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with (hi₀ | hi₁) | ho
    · exact (hselected₀ hx).2 hi₀
    · exact disjoint_left.mp hdis (subset_closure (hselected₀ hx).1)
        (subset_closure (hn₁ hi₁))
    · exact ho.2 (Or.inl (hselected₀ hx).1)
  have hb : Disjoint (old.pieces b) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with (hi₀ | hi₁) | ho
    · exact disjoint_left.mp hdis (subset_closure (hn₀ hi₀))
        (subset_closure (hselected₁ hx).1)
    · exact (hselected₁ hx).2 hi₁
    · exact ho.2 (Or.inr (hselected₁ hx).1)
  have hret (k) (hka : k ≠ a) (hkb : k ≠ b) : old.pieces k ⊆ K := by
    rcases _root_.Dehn.disjoint_collar_component_retained_piece
        P₀ I₀ P₁ I₁ hI₀ hI₀i hI₁ hI₁i hn₀ hn₁ (old.connected k).isPreconnected
        (fun x hx ↦ (old.piece_subset_double k hx).1) (havoid₀ k hka) (havoid₁ k hkb)
        with hi₀ | hi₁ | ho
    · exact fun x hx ↦ Or.inl (Or.inl (subset_closure (hi₀ hx)))
    · exact fun x hx ↦ Or.inl (Or.inr (subset_closure (hi₁ hx)))
    · exact fun x hx ↦ Or.inr ⟨(ho hx).1, fun h ↦ (ho hx).2
        (h.elim (fun h ↦ Or.inl (subset_closure h)) (fun h ↦ Or.inr (subset_closure h)))⟩
  refine ⟨?_, hret, disjoint_union_left.mpr ⟨ha, hb⟩, ?_, ?_, ?_⟩
  · intro k
    by_cases hka : k = a
    · exact Or.inr (hka ▸ ha)
    by_cases hkb : k = b
    · exact Or.inr (hkb ▸ hb)
    exact Or.inl (hret k hka hkb)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected a).nonempty
    exact disjoint_left.mp ha hx (h hx)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected b).nonempty
    exact disjoint_left.mp hb hx (h hx)
  · exact _root_.Dehn.disjoint_retained_avoids_closed_collars P₀ I₀ P₁ I₁
      hP₀ hP₀i hI₀ hI₀i hP₁ hP₁i hI₁ hI₁i hn₀ hn₁ hdis hseam₀ hseam₁

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.OriginalCollars
section
set_option maxHeartbeats 1200000
/-!
# Canonical oriented collars from the original paired double circle

The original marked model constructs the physical tube and both source
annuli. Planar region recognition and actual depth reflections then give
oriented polygon collars with literal diagonal values and full preimages.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The constructed source collars and physical tube for one original
paired circle, retaining the exact old source and component identities. -/
structure PairedCircleCollars (D : OrdinaryIntervalMarkedModel old i) (L d : ℝ) where
  length_pos : 0 < L
  tube : C3 → X
  source : Fin 2 → Set V2
  collar : ∀ j, _root_.Dehn.OrientedPolygonCollar L d (source j)
  tube_PL : PolyhedralPLInCharts e tube (_root_.Dehn.identityTube L d)
  tube_interior : MapsTo tube (_root_.Dehn.identityTube L d) (interior R)
  tube_fibers : ∀ z ∈ _root_.Dehn.identityTube L d,
    ∀ w ∈ _root_.Dehn.identityTube L d,
      tube z = tube w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))
  source_clip : ∀ j, source j ⊆ (D.clips j.castSucc).space
  source_interior : ∀ j, source j ⊆ ball 0 1
  source_disjoint : Disjoint (source 0) (source 1)
  full_preimage : D2 ∩ f ⁻¹' (tube '' _root_.Dehn.identityTube L d) = source 0 ∪ source 1
  middle : ∀ j p, ((collar j).chart p : V2) ∈
    old.pieces (if j = 0 then i else old.mate i) ↔ depth L p = 0
  middle_image : ∀ j, (fun p ↦ ((collar j).chart p : V2)) '' {p | depth L p = 0} =
    old.pieces (if j = 0 then i else old.mate i)
  double_intersection : ∀ j, source j ∩ doubleLocusOn f D2 =
    old.pieces (if j = 0 then i else old.mate i)
  period_value : ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L))
    (u : Icc (-d) d) (p : squareAnnulus L d),
      (p : P2) = annulusMap L length_pos ((s : AddCircle (4 * L)), u) →
      f ((collar j).chart p) = tube (sourceTubeDiagonal j u, s)

/-- Construct every collar and tube coordinate from the original paired
polygon and marked model, with no supplied source region or annulus. -/
theorem OrdinaryIntervalMarkedModel.nonempty_paired_circle_collars
    (D : OrdinaryIntervalMarkedModel old i) (hcore : D.core ⊆ interior R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) :
    Nonempty (PairedCircleCollars D L d) := by
  classical
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨N, sigma, tau, A, c, hsigma, hsigmaImage, hsigmaK, hsheet, haxis,
    hsigmaFib, htau, htauPL, htauInterior, htauFib, htauImage, htauSheet, htauClip,
    hc, hA, hdis, hvalue, hgraph, hmiddle, hmiddleImage, hpre⟩ :=
    D.exists_original_paired_source_annuli hcore P hP hPi hPs hd hwidth
  obtain ⟨B, tau', hPL, him, hfib, hcenter, hval⟩ :=
    _root_.Dehn.exists_paired_oriented_polygon_collars
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) e hd hwidth A c
      (fun j ↦ (hc j).1) f tau htauPL htauFib hvalue
  have hAI (j : Fin 2) : A j ⊆ ball 0 1 := by
    intro x hx
    have hxclip := hA j hx
    have hxs := ((D.clips_data j.castSucc).2.1.subset hxclip).1
    have hxf := ((D.clips_data j.castSucc).2.1.subset hxclip).2
    have hxD := D.source_subset j.castSucc hxs
    have hxnot : x ∉ Q2 := by
      intro hxQ
      exact disjoint_left.mp disjoint_interior_frontier (hcore hxf)
        ((hfront x hxD).mpr hxQ)
    rw [mem_ball, dist_zero_right]
    have hle : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hxD
    exact lt_of_le_of_ne hle (fun heq ↦ hxnot (by simpa [mem_sphere, dist_zero_right] using heq))
  have hm (j : Fin 2) (p : squareAnnulus L d) :
      ((B j).chart p : V2) ∈ old.pieces (if j = 0 then i else old.mate i) ↔
        depth L p = 0 := by
    have hh := hmiddle j ((c j).symm ((B j).chart p))
    rw [(c j).apply_symm_apply] at hh
    exact hh.trans (hcenter j p)
  have hmi (j : Fin 2) : (fun p ↦ ((B j).chart p : V2)) '' {p | depth L p = 0} =
      old.pieces (if j = 0 then i else old.mate i) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hm j p).mpr hp
    · intro hx
      have hxA : x ∈ A j := by
        obtain ⟨p, _, hp⟩ := (hmiddleImage j).symm.subset hx
        exact hp ▸ (c j p).property
      let p := (B j).chart.symm ⟨x, hxA⟩
      refine ⟨p, (hm j p).mp ?_, ?_⟩
      · simpa only [p, (B j).chart.apply_symm_apply] using hx
      · exact congrArg Subtype.val ((B j).chart.apply_symm_apply _)
  have hsel (j : Fin 2) : old.pieces (if j = 0 then i else old.mate i) ⊆ A j := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := (hmi j).symm.subset hx
    exact ((B j).chart p).property
  refine ⟨⟨by linarith, tau', A, B, hPL, ?_, hfib, hA, hAI, hdis, ?_, hm, hmi,
    (D.annuli_inter_double_locus A hA hsel).1, ?_⟩⟩
  · intro z hz
    obtain ⟨w, hw, heq⟩ := him.subset (mem_image_of_mem tau' hz)
    exact heq ▸ htauInterior hw
  · rw [him]
    exact hpre
  · intro j s hs u p hp
    have heq : p = ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
        _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩ := Subtype.ext hp
    rw [heq]
    exact hval j s hs u

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.CollarGeometry
section
set_option maxHeartbeats 1200000
/-!
# Literal source-region accessors for the constructed paired collars
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip

namespace Dehn.OrientedPolygonCollar

local notation "V2" => (Fin 2 → ℝ)

variable {L d : ℝ} {A : Set V2}

noncomputable def regionChart (B : OrientedPolygonCollar L d A) :
    squareAnnulus L d ≃ₜ ↥(closure B.outer.inside \ B.inner.inside) :=
  B.chart.trans (Homeomorph.setCongr B.carrier)

theorem regionChart_PL (B : OrientedPolygonCollar L d A) : B.regionChart.IsFinitePL := by
  obtain ⟨f, hf, hcf⟩ := B.chart_PL
  exact ⟨f, hf, hcf⟩

theorem boundary_subset_source (B : OrientedPolygonCollar L d A) :
    B.outer.boundary ℝ ⊆ A ∧ B.inner.boundary ℝ ⊆ A := by
  have h := polygon_collar_boundary_subsets B.outer B.inner B.outer_simplicial
    B.outer_injective B.inner_simplicial B.inner_injective B.nested
  exact ⟨h.1.trans B.carrier.symm.subset, h.2.trans B.carrier.symm.subset⟩

end Dehn.OrientedPolygonCollar

namespace PoincareMT.M76.Dehn.PairedCircleCollars

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
  {D : OrdinaryIntervalMarkedModel old i} {L d : ℝ}

theorem boundaries_interior (G : PairedCircleCollars D L d) (j : Fin 2) :
    (G.collar j).outer.boundary ℝ ⊆ ball 0 1 ∧
      (G.collar j).inner.boundary ℝ ⊆ ball 0 1 :=
  ⟨(G.collar j).boundary_subset_source.1.trans (G.source_interior j),
    (G.collar j).boundary_subset_source.2.trans (G.source_interior j)⟩

theorem source_cases (G : PairedCircleCollars D L d) :
    closure (G.collar 1).outer.inside ⊆ (G.collar 0).inner.inside ∨
      closure (G.collar 0).outer.inside ⊆ (G.collar 1).inner.inside ∨
      Disjoint (closure (G.collar 0).outer.inside) (closure (G.collar 1).outer.inside) := by
  apply _root_.Dehn.disjoint_polygon_collars_source_cases
    (G.collar 0).outer (G.collar 0).inner (G.collar 1).outer (G.collar 1).inner
    (G.collar 0).outer_simplicial (G.collar 0).outer_injective
    (G.collar 0).inner_simplicial (G.collar 0).inner_injective
    (G.collar 1).outer_simplicial (G.collar 1).outer_injective
    (G.collar 1).inner_simplicial (G.collar 1).inner_injective
    (G.collar 0).nested (G.collar 1).nested
  rw [← (G.collar 0).carrier, ← (G.collar 1).carrier]
  exact G.source_disjoint

end PoincareMT.M76.Dehn.PairedCircleCollars
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.NestedSourceDisk
section
set_option maxHeartbeats 1200000
/-!
# Source disk for the nested identity-monodromy circle attachment

The retained outside of the outer polygon stays pointwise fixed.
Extend the prescribed boundary correspondence from the inner polygon
to the outer polygon across their actual canonical PL disks. This
places the retained inner disk into the excised outer disk, providing
a concrete square realization of the attachment. The open annular
region between the two source circles is discarded; neither retained
source piece is duplicated. See Dehn022, section 10, and Hatcher 2014,
section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- Actual source realization of the nested circle attachment. The
outside copy is the literal identity on `D \ P.inside`; the inner
copy is an injective finite PL map whose only contacts with that
outside copy are precisely the prescribed whole-boundary identifications.
The resulting full disk and full rim are the original square and rim. -/
theorem exists_nested_circle_source_disk {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1)
    (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hnest : closure Q.inside ⊆ P.inside)
    (eb : Q.boundary ℝ ≃ₜ P.boundary ℝ) (heb : eb.IsFinitePL) :
    ∃ (H : closure Q.inside ≃ₜ closure P.inside) (j : V2 → V2),
      H.IsFinitePL ∧ FinitePiecewiseAffineOn j (closure Q.inside) ∧
      (∀ x : closure Q.inside, j x = (H x : V2)) ∧
      Topology.IsEmbedding (fun x : closure Q.inside => j x) ∧
      j '' closure Q.inside = closure P.inside ∧
      (∀ x : Q.boundary ℝ, j x = (eb x : V2)) ∧
      (∀ x ∈ closure Q.inside, ∀ y ∈ D \ P.inside,
        j x = y ↔ ∃ hx : x ∈ Q.boundary ℝ, (eb ⟨x, hx⟩ : V2) = y) ∧
      j '' closure Q.inside ∪ (D \ P.inside) = D ∧
      j '' closure Q.inside ∩ (D \ P.inside) = P.boundary ℝ ∧
      IsFinitePLBallPair V2 (j '' closure Q.inside ∪ (D \ P.inside)) R ∧
      R ⊆ D \ P.inside ∧
      Disjoint (j '' closure Q.inside) R ∧
      Disjoint (closure Q.inside) (D \ P.inside) ∧
      D \ ((closure Q.inside) ∪ (D \ P.inside)) = P.inside \ closure Q.inside := by
  obtain ⟨hdP, hiP, hfP, hsP⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  obtain ⟨hdQ, _, _, _⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
  obtain ⟨H, hH, hHb, hHmem⟩ := hdQ.exists_extension hdP eb heb
  obtain ⟨j, hj, hHj⟩ := hH
  have himage : j '' closure Q.inside = closure P.inside := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hHj ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hHj, H.apply_symm_apply]
  have hboundary (x : Q.boundary ℝ) : j x = (eb x : V2) := by
    have h := congrArg Subtype.val (hHb x)
    rwa [hHj] at h
  have hPclosed : closure P.inside ⊆ D := hsP.trans ball_subset_closedBall
  have hcover : j '' closure Q.inside ∪ (D \ P.inside) = D := by
    rw [himage]
    apply Subset.antisymm (union_subset hPclosed sdiff_subset)
    intro x hx
    by_cases hxi : x ∈ P.inside
    · exact Or.inl (subset_closure hxi)
    · exact Or.inr ⟨hx, hxi⟩
  have hcontact : j '' closure Q.inside ∩ (D \ P.inside) = P.boundary ℝ := by
    rw [himage, ← hfP, frontier, isClosed_closure.closure_eq, hiP]
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hx.2.2⟩
    · exact fun hx => ⟨hx.1, hPclosed hx.1, hx.2⟩
  have hrim : R ⊆ D \ P.inside := by
    intro x hx
    refine ⟨sphere_subset_closedBall hx, ?_⟩
    intro hxi
    have hxball := hsP (subset_closure hxi)
    exact (ne_of_lt hxball) hx
  refine ⟨H, j, ⟨j, hj, hHj⟩, hj, fun x => (hHj x).symm, ?_, himage,
    hboundary, ?_, hcover, hcontact, ?_, hrim, ?_, ?_, ?_⟩
  · have hfun : (fun x : closure Q.inside => j x) =
        fun x : closure Q.inside => (H x : V2) := funext fun x => (hHj x).symm
    rw [hfun]
    exact Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  · intro x hx y hy
    constructor
    · intro hxy
      have hjb : j x ∈ P.boundary ℝ := hcontact ▸
        (show j x ∈ j '' closure Q.inside ∩ (D \ P.inside) from
          ⟨mem_image_of_mem j hx, hxy.symm ▸ hy⟩)
      have hxb : x ∈ Q.boundary ℝ := (hHmem ⟨x, hx⟩).mpr (by rwa [hHj])
      exact ⟨hxb, (hboundary ⟨x, hxb⟩).symm.trans hxy⟩
    · rintro ⟨hxb, hxy⟩
      exact (hboundary ⟨x, hxb⟩).trans hxy
  · rw [hcover]
    exact isFinitePLBallPair_unit_cube
  · rw [himage]
    exact Set.disjoint_left.mpr fun x hx hy => (ne_of_lt (hsP hx)) hy
  · exact Set.disjoint_left.mpr fun x hx hy => hy.2 (hnest hx)
  · ext x
    constructor
    · rintro ⟨hx, hnot⟩
      have hxi : x ∈ P.inside := by
        by_contra h
        exact hnot (Or.inr ⟨hx, h⟩)
      exact ⟨hxi, fun h => hnot (Or.inl h)⟩
    · rintro ⟨hxi, hxQ⟩
      refine ⟨hPclosed (subset_closure hxi), ?_⟩
      rintro (hx | hx)
      · exact hxQ hx
      · exact hx.2 hxi

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexIntrinsicInterior
section
set_option maxHeartbeats 1200000
/-!
# Convexity in the actual intrinsic affine span

Translation identifies an affine span with its direction
space. Its relative interior is the affine image of the
ordinary interior of a convex set. See Cairns 1940,
pp. 801--802 and M76 derivation 286ad.
-/

set_option autoImplicit false

open Set

/-- Intrinsic interior preserves convexity, without an
ambient full-dimensional or nonempty-set hypothesis.
See Cairns pp. 801--802 and M76 derivation 286ad. -/
protected theorem Convex.intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : Convex ℝ (intrinsicInterior ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [intrinsicInterior_empty]
    exact convex_empty
  let P := affineSpan ℝ S
  let pP : P := ⟨p, subset_affineSpan ℝ S hp⟩
  let : Nonempty P := ⟨pP⟩
  let e : P.direction ≃ᵃⁱ[ℝ] P := AffineIsometryEquiv.vaddConst ℝ pP
  let a : P.direction →ᵃⁱ[ℝ] E := P.subtypeₐᵢ.comp e.toAffineIsometry
  let B : Set P := Subtype.val ⁻¹' S
  let C : Set P.direction := a ⁻¹' S
  have hC : Convex ℝ C := hS.affine_preimage a.toAffineMap
  have himage : a '' interior C = intrinsicInterior ℝ S := by
    change (Subtype.val ∘ e.toHomeomorph) '' interior (e.toHomeomorph ⁻¹' B) =
      Subtype.val '' interior B
    rw [← e.toHomeomorph.preimage_interior]
    calc
      (Subtype.val ∘ e.toHomeomorph) '' (e.toHomeomorph ⁻¹' interior B) =
          Subtype.val '' (e.toHomeomorph '' (e.toHomeomorph ⁻¹' interior B)) := by
        rw [image_image]
        rfl
      _ = Subtype.val '' interior B := by
        rw [e.toHomeomorph.surjective.image_preimage]
  rw [← himage]
  exact hC.interior.affine_image a.toAffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralFrontierRegion
section
set_option maxHeartbeats 1200000
/-!
# Triangulating the actual region bounded by a finite polyhedron

Align its frontier with an ambient triangulation. Intrinsic face
interiors cannot cross that subcomplex, so the faces wholly inside the
region cover its interior. Regular closedness gives the complete
region. See Hudson 1969, pp.12--19 and M76 derivation351.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A regular closed region whose frontier is an actual subcomplex
is the carrier of a subcomplex of the same finite ambient complex.
The original frontier subcomplex is retained. See derivation351. -/
theorem exists_subcomplex_of_frontier
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hJK : J ≤ K) {S : Set E} (hS : IsClosed S)
    (hreg : closure (interior S) = S) (hSK : S ⊆ K.space)
    (hfront : J.space = frontier S) :
    ∃ L : SimplicialComplex ℝ E, L ≤ K ∧ J ≤ L ∧ L.space = S := by
  classical
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ S}
      indep := fun hs => K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hLK : L ≤ K := fun _ hs => hs.1
  have hLS : L.space ⊆ S := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  have hJL : J ≤ L := by
    intro s hs
    refine ⟨hJK hs, ?_⟩
    intro x hx
    exact hS.frontier_subset (hfront ▸ J.convexHull_subset_space hs hx)
  have hfi : frontier (interior S) = frontier S := by
    simp only [frontier, interior_interior, hreg, hS.closure_eq]
  have hinside : interior S ⊆ L.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := K.exists_face_intrinsicInterior_of_finite hK
      (hSK (interior_subset hx))
    have hdis : Disjoint (frontier (interior S))
        (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) := by
      rw [hfi]
      apply disjoint_left.mpr
      intro y hy hyi
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp (hfront.symm ▸ hy)
      have hst := K.subset_of_mem_intrinsicInterior_face hs (hJK ht) hyi hyt
      have hxfront : x ∈ frontier S := hfront ▸
        J.convexHull_subset_space ht (convexHull_mono hst (intrinsicInterior_subset hxs))
      exact hxfront.2 hx
    have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ interior S :=
      (convex_convexHull ℝ (s : Set E)).intrinsicInterior.isPreconnected
        |>.m76_subset_of_disjoint_frontier isOpen_interior hdis ⟨x, hxs, hx⟩
    have hface : convexHull ℝ (s : Set E) ⊆ S :=
      (convex_convexHull ℝ (s : Set E)).subset_closure_intrinsicInterior.trans
        (closure_minimal (hrel.trans interior_subset) hS)
    exact mem_space_iff.mpr ⟨s, ⟨hs, hface⟩, intrinsicInterior_subset hxs⟩
  have hclosed : IsClosed L.space := (L.isCompact_space_of_finite (hK.subset hLK)).isClosed
  refine ⟨L, hLK, hJL, hLS.antisymm ?_⟩
  rw [← hreg]
  exact closure_minimal hinside hclosed

/-- A compact regular closed region with a finite polyhedral frontier
has a finite triangulation of the whole original region and an exact
frontier subcomplex. See Hudson pp.12--19 and derivation351. -/
theorem exists_finite_triangulation_of_polyhedral_frontier
    {S : Set E} (hS : IsCompact S) (hreg : closure (interior S) = S)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hfront : J.space = frontier S) :
    ∃ K L : SimplicialComplex ℝ E, K.faces.Finite ∧ L ≤ K ∧
      K.space = S ∧ L.space = frontier S := by
  obtain ⟨T, hT, hST, _⟩ :=
    exists_finite_neighborhood_subset_normed hS isOpen_univ (subset_univ S)
  have hJT : J.space ⊆ T.space := by
    rw [hfront]
    exact hS.isClosed.frontier_subset.trans (hST.trans interior_subset)
  obtain ⟨R, L, hR, hRT, hLR, hLJ⟩ :=
    T.exists_subdivision_with_polyhedron_subcomplex J hT hJ hJT
  obtain ⟨K, hKR, hLK, hKS⟩ := R.exists_subcomplex_of_frontier L hR hLR
    hS.isClosed hreg
    ((hST.trans interior_subset).trans hRT.space_eq.symm.subset)
    (hLJ.trans hfront)
  exact ⟨K, L, hR.subset hKR, hLK, hKS, hLJ.trans hfront⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceComplement
section
set_option maxHeartbeats 1200000
/-!
# Finite triangulations of the retained circle complements

The complement retained in circle attachment is the literal closed
square with one or two canonical polygon interiors removed. Its
triangulation is derived from the original polygon boundaries and the
square rim. See Dehn022, section 10, and Hatcher 2014, section 3.1,
printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Dehn

private theorem closed_hole_complement {E : Type*} [TopologicalSpace E]
    {S A : Set E} (hS : IsClosed S) (hA : IsClosed A)
    (hSreg : closure (interior S) = S) (hAreg : closure (interior A) = A)
    (hAS : A ⊆ interior S) :
    closure (interior (S \ interior A)) = S \ interior A ∧
      frontier (S \ interior A) = frontier S ∪ frontier A := by
  have hi : interior (S \ interior A) = interior S \ A := by
    simp only [sdiff_eq, interior_inter, interior_compl, hAreg]
  have hclosed : IsClosed (S \ interior A) := hS.sdiff isOpen_interior
  have hreg : closure (interior (S \ interior A)) = S \ interior A := by
    apply Subset.antisymm (closure_minimal interior_subset hclosed)
    intro x hx
    rw [hi]
    by_cases hxS : x ∈ interior S
    · have hxcl : x ∈ closure (Aᶜ) := by
        rw [closure_compl]
        exact hx.2
      have h := isOpen_interior.closure_inter (s := Aᶜ) ⟨hxcl, hxS⟩
      simpa only [inter_comm, Set.sdiff_eq] using h
    · have hxA : x ∉ A := fun h => hxS (hAS h)
      exact hA.isOpen_compl.closure_inter ⟨hSreg.symm ▸ hx.1, hxA⟩
  refine ⟨hreg, ?_⟩
  rw [frontier, hclosed.closure_eq, hi, frontier, hS.closure_eq, frontier, hA.closure_eq]
  ext x
  constructor
  · rintro ⟨⟨hxS, hxAi⟩, hxnot⟩
    by_cases hxSi : x ∈ interior S
    · exact Or.inr ⟨by by_contra hxA; exact hxnot ⟨hxSi, hxA⟩, hxAi⟩
    · exact Or.inl ⟨hxS, hxSi⟩
  · rintro (⟨hxS, hxSi⟩ | ⟨hxA, hxAi⟩)
    · exact ⟨⟨hxS, fun h => hxSi (hAS (interior_subset h))⟩, fun h => hxSi h.1⟩
    · exact ⟨⟨interior_subset (hAS hxA), hxAi⟩, fun h => h.2 hxA⟩

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- The actual exterior of an interior simple polygon has a finite
triangulation, with exactly the old square rim and polygon as frontier. -/
theorem exists_polygon_source_complement {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) :
    frontier (D \ P.inside) = R ∪ P.boundary ℝ ∧
      ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧ K.space = D \ P.inside := by
  obtain ⟨_, hiP, hfP, hsP⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  have hDreg : closure (interior D) = D := by
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  have hPreg : closure (interior (closure P.inside)) = closure P.inside := by rw [hiP]
  have hPD : closure P.inside ⊆ interior D := by
    rw [interior_closedBall _ one_ne_zero]
    exact hsP
  obtain ⟨hreg, hf⟩ := closed_hole_complement isClosed_closedBall isClosed_closure
    hDreg hPreg hPD
  rw [hiP] at hreg hf
  rw [frontier_closedBall _ one_ne_zero, hfP] at hf
  refine ⟨hf, ?_⟩
  let U := PoincareMT.M76.Dehn.squareRimPolygon
  have hU : U.HasSimplicialEdges := PoincareMT.M76.Dehn.hasSimplicialEdges_squareRimPolygon
  obtain ⟨J, hJ, hJs⟩ := (U.simplicialComplex hU).exists_finite_triangulation_union
    (P.simplicialComplex hP) (U.finite_simplicialComplex_faces hU)
    (P.finite_simplicialComplex_faces hP)
  have hfront : J.space = frontier (D \ P.inside) := by
    rw [hJs, U.simplicialComplex_space hU, P.simplicialComplex_space hP, hf]
    exact congrArg (fun s => s ∪ P.boundary ℝ) PoincareMT.M76.Dehn.boundary_squareRimPolygon
  have hclosed : IsClosed (D \ P.inside) := by
    rw [← hiP]
    exact isClosed_closedBall.sdiff isOpen_interior
  obtain ⟨K, _, hK, _, hKs, _⟩ :=
    SimplicialComplex.exists_finite_triangulation_of_polyhedral_frontier
      ((isCompact_closedBall (0 : V2) 1).of_isClosed_subset hclosed sdiff_subset)
      hreg J hJ hfront
  exact ⟨K, hK, hKs⟩

/-- Removing the two literal polygon interiors yields a finite source
carrier. Intersecting the constructed one-hole carriers does not require
a supplied triangulation or a supplied annulus model. -/
theorem exists_two_polygon_source_complement {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hQsq : Q.boundary ℝ ⊆ ball 0 1) :
    ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧
      K.space = D \ (P.inside ∪ Q.inside) := by
  obtain ⟨_, K, hK, hKs⟩ := exists_polygon_source_complement P hP hinjP hPsq
  obtain ⟨_, L, hL, hLs⟩ := exists_polygon_source_complement Q hQ hinjQ hQsq
  obtain ⟨J, hJ, hJs⟩ := K.exists_finite_triangulation_inter L hK hL
  refine ⟨J, hJ, ?_⟩
  rw [hJs, hKs, hLs]
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_union]
  tauto

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.NestedAnnulusSource
section
set_option maxHeartbeats 1200000
/-!
# The literal source partition for nested annulus insertion

An original closed collar lies between two canonical polygon regions.
The retained inner disk is attached to its inner boundary by the actual
finite PL disk extension, and the retained exterior stays pointwise
fixed. These three pieces cover the original square with exactly the
two prescribed whole boundary seams. See Dehn022, section 10, and
Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- Canonical polygon regions determine the entire collar partition,
including both exact seams and the disjoint retained pieces. -/
theorem nested_annulus_source_partition {m n : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hinjI : Function.Injective I)
    (hPsq : P.boundary ℝ ⊆ ball 0 1)
    (hnest : closure I.inside ⊆ P.inside) :
    (closure I.inside ∪ (closure P.inside \ I.inside)) ∪ (D \ P.inside) = D ∧
      closure I.inside ∩ (closure P.inside \ I.inside) = I.boundary ℝ ∧
      (closure P.inside \ I.inside) ∩ (D \ P.inside) = P.boundary ℝ ∧
      Disjoint (closure I.inside) (D \ P.inside) ∧
      IsClosed (closure P.inside \ I.inside) ∧ IsClosed (D \ P.inside) ∧
      R ⊆ D \ P.inside := by
  obtain ⟨_, hiP, hfP, hPD⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  obtain ⟨_, hiI, hfI, _⟩ := polygon_source_region I
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hI hinjI convex_univ (subset_univ _)
  have hIo : IsOpen I.inside := hiI ▸ isOpen_interior
  have hPo : IsOpen P.inside := hiP ▸ isOpen_interior
  have hIbd : closure I.inside \ I.inside = I.boundary ℝ := by
    rw [← hfI, frontier, isClosed_closure.closure_eq, hiI]
  have hPbd : closure P.inside \ P.inside = P.boundary ℝ := by
    rw [← hfP, frontier, isClosed_closure.closure_eq, hiP]
  have hIP : closure I.inside ⊆ closure P.inside := hnest.trans subset_closure
  refine ⟨?_, ?_, ?_, ?_, isClosed_closure.sdiff hIo,
    isClosed_closedBall.sdiff hPo, ?_⟩
  · apply Subset.antisymm
    · exact union_subset (union_subset (hIP.trans (hPD.trans ball_subset_closedBall))
        (sdiff_subset.trans (hPD.trans ball_subset_closedBall))) sdiff_subset
    · intro x hx
      by_cases hxP : x ∈ P.inside
      · by_cases hxI : x ∈ I.inside
        · exact Or.inl (Or.inl (subset_closure hxI))
        · exact Or.inl (Or.inr ⟨subset_closure hxP, hxI⟩)
      · exact Or.inr ⟨hx, hxP⟩
  · rw [← hIbd]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hIP hx.1, hx.2⟩⟩
  · rw [← hPbd]
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2.2⟩
    · intro hx
      exact ⟨⟨hx.1, fun hi => hx.2 (hnest (subset_closure hi))⟩,
        hPD.trans ball_subset_closedBall hx.1, hx.2⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (hnest hx)
  · intro x hx
    exact ⟨sphere_subset_closedBall hx, fun hp => (ne_of_lt (hPD (subset_closure hp))) hx⟩

/-- The actual finite PL inner copy realizes the nested surgery inside
the original collar partition. No source disk after attachment is an
input; the final full disk and rim are the original square and rim. -/
theorem exists_nested_annulus_source_disk {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hinjI : Function.Injective I)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hIsq : I.boundary ℝ ⊆ ball 0 1)
    (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (eb : Q.boundary ℝ ≃ₜ I.boundary ℝ) (heb : eb.IsFinitePL) :
    ∃ (H : closure Q.inside ≃ₜ closure I.inside) (j : V2 → V2),
      H.IsFinitePL ∧ FinitePiecewiseAffineOn j (closure Q.inside) ∧
      (∀ x : closure Q.inside, j x = (H x : V2)) ∧
      (∀ x : Q.boundary ℝ, j x = (eb x : V2)) ∧
      j '' closure Q.inside = closure I.inside ∧
      (j '' closure Q.inside ∪ (closure P.inside \ I.inside)) ∪ (D \ P.inside) = D ∧
      j '' closure Q.inside ∩ (closure P.inside \ I.inside) = I.boundary ℝ ∧
      (closure P.inside \ I.inside) ∩ (D \ P.inside) = P.boundary ℝ ∧
      Disjoint (j '' closure Q.inside) (D \ P.inside) ∧
      IsFinitePLBallPair V2 D R := by
  obtain ⟨H, j, hH, hj, hjH, _, himage, hjb, _⟩ :=
    exists_nested_circle_source_disk I Q hI hinjI hQ hinjQ hIsq hQsq hQI eb heb
  obtain ⟨hcover, hinner, houter, hdis, _⟩ :=
    nested_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP
  refine ⟨H, j, hH, hj, hjH, hjb, himage, ?_, ?_, houter, ?_, isFinitePLBallPair_unit_cube⟩
  · simpa only [himage] using hcover
  · simpa only [himage] using hinner
  · simpa only [himage] using hdis

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.NestedContacts
section
set_option maxHeartbeats 1200000
/-!
# Whole source-tube contacts for nested paired collars
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn.PairedCircleCollars

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
  {D : OrdinaryIntervalMarkedModel old i} {L d : ℝ}

theorem nested_contacts (G : PairedCircleCollars D L d) (j : Fin 2)
    (hnest : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    (G.source 0 ∪ G.source 1) ∩ (D2 \ (G.collar j).outer.inside) =
        (G.collar j).outer.boundary ℝ ∧
      (G.source 0 ∪ G.source 1) ∩ closure (G.collar j.rev).inner.inside =
        (G.collar j.rev).inner.boundary ℝ := by
  have hparts (k : Fin 2) := _root_.Dehn.nested_annulus_source_partition
    (G.collar k).outer (G.collar k).inner
    (G.collar k).outer_simplicial (G.collar k).outer_injective
    (G.collar k).inner_simplicial (G.collar k).inner_injective
    (G.boundaries_interior k).1 (G.collar k).nested
  have hsource (k : Fin 2) : G.source k ⊆ closure (G.collar k).outer.inside :=
    (G.collar k).carrier.subset.trans sdiff_subset
  have hin : closure (G.collar j.rev).inner.inside ⊆ (G.collar j).inner.inside :=
    (G.collar j.rev).nested.trans (subset_closure.trans hnest)
  have hunion : G.source 0 ∪ G.source 1 = G.source j ∪ G.source j.rev := by
    fin_cases j
    · rfl
    · exact union_comm _ _
  rw [hunion]
  constructor
  · have hseam := (hparts j).2.2.1
    rw [← (G.collar j).carrier] at hseam
    ext x
    constructor
    · rintro ⟨hx | hx, ho⟩
      · exact hseam.subset ⟨hx, ho⟩
      · exact False.elim (ho.2 ((G.collar j).nested
          (subset_closure (hnest (hsource j.rev hx)))))
    · intro hx
      exact ⟨Or.inl (hseam.symm.subset hx).1, (hseam.symm.subset hx).2⟩
  · have hseam := (hparts j.rev).2.1
    rw [← (G.collar j.rev).carrier] at hseam
    ext x
    constructor
    · rintro ⟨hx | hx, hi⟩
      · exact False.elim (((G.collar j).carrier.subset hx).2 (hin hi))
      · exact hseam.subset ⟨hi, hx⟩
    · intro hx
      exact ⟨Or.inr (hseam.symm.subset hx).2, (hseam.symm.subset hx).1⟩

end PoincareMT.M76.Dehn.PairedCircleCollars
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.NestedTube
section
set_option maxHeartbeats 1200000
/-!
# The physical positive resolving strip for either nested source order

Reflect the second transverse coordinate precisely when the first
diagonal sheet is the outer source collar. Both complete corner circles
then have the prescribed positive-strip coordinates.
-/

set_option autoImplicit false

open Set Geometry

namespace Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

def nestedArmReindex (j : Fin 2) : P2 ≃L[ℝ] P2 :=
  if j = 0 then
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  else ContinuousLinearEquiv.refl ℝ P2

def nestedTubeReindex (j : Fin 2) : C3 ≃L[ℝ] C3 :=
  (nestedArmReindex j).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem nestedTubeReindex_corners (j : Fin 2) (d s : ℝ) :
    nestedTubeReindex j ((-d, d), s) =
      (PoincareMT.M76.Dehn.sourceTubeDiagonal j (-d), s) ∧
    nestedTubeReindex j ((d, d), s) =
      (PoincareMT.M76.Dehn.sourceTubeDiagonal j.rev d, s) := by
  fin_cases j <;>
    simp [nestedTubeReindex, nestedArmReindex, PoincareMT.M76.Dehn.sourceTubeDiagonal]

theorem nestedTubeReindex_mem (j : Fin 2) (L d : ℝ) (z : C3) :
    nestedTubeReindex j z ∈ identityTube L d ↔ z ∈ identityTube L d := by
  fin_cases j
  · change ((-d ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-d ≤ -z.1.2 ∧ -z.1.2 ≤ d)) ∧
      z.2 ∈ Icc 0 (4 * L) ↔ _
    change _ ↔ ((-d ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-d ≤ z.1.2 ∧ z.1.2 ≤ d)) ∧ _
    constructor <;> rintro ⟨⟨hx, hy⟩, ht⟩ <;>
      exact ⟨⟨hx, by constructor <;> linarith [hy.1, hy.2]⟩, ht⟩
  · rfl

theorem nestedTubeReindex_image (j : Fin 2) (L d : ℝ) :
    nestedTubeReindex j '' identityTube L d = identityTube L d := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (nestedTubeReindex_mem j L d z).mpr hz
  · intro z hz
    refine ⟨nestedTubeReindex j z, (nestedTubeReindex_mem j L d z).mpr hz, ?_⟩
    fin_cases j <;> ext <;> simp [nestedTubeReindex, nestedArmReindex]

theorem nestedTubeReindex_map
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X F) {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (j : Fin 2) (τ : C3 → X) (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) :
    PolyhedralPLInCharts e (τ ∘ nestedTubeReindex j) (identityTube L d) ∧
      (τ ∘ nestedTubeReindex j) '' identityTube L d = τ '' identityTube L d ∧
      ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
        (τ ∘ nestedTubeReindex j) z = (τ ∘ nestedTubeReindex j) w ↔
          z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
  have hmap : MapsTo (nestedTubeReindex j) (identityTube L d) (identityTube L d) :=
    fun z hz ↦ (nestedTubeReindex_mem j L d z).mpr hz
  have hPL : PolyhedralPLInCharts e (τ ∘ nestedTubeReindex j) (identityTube L d) := by
    have hI := isFinitePLBallPair_Icc (show -d < d by linarith)
    have hbox := (hI.prod hI).prod (isFinitePLBallPair_Icc (show 0 < 4 * L by positivity))
    obtain ⟨_, _, _, _, _, c, hc, _⟩ := hbox
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
    have hp : FinitePiecewiseAffineOn (nestedTubeReindex j) K.space :=
      ⟨K, hK, rfl, K.affineOnFaces_affine
        (nestedTubeReindex j).toContinuousLinearMap.toContinuousAffineMap⟩
    have hh := hτ.comp_finitePiecewiseAffineOn K hK hp
      (fun z hz ↦ hmap (hKs.subset hz))
    simpa only [identityTube, hKs] using hh
  refine ⟨hPL, ?_, ?_⟩
  · rw [image_comp, nestedTubeReindex_image]
  · intro z hz w hw
    change τ (nestedTubeReindex j z) = τ (nestedTubeReindex j w) ↔ _
    rw [hfib _ (hmap hz) _ (hmap hw)]
    change (nestedArmReindex j z.1 = nestedArmReindex j w.1 ∧ _) ↔ _
    rw [(nestedArmReindex j).injective.eq_iff]
    rfl

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.BoundaryCorrespondence
section
set_option maxHeartbeats 1200000
/-!
# Prescribed whole boundary maps between synchronized source collars

Restrict the actual collar-coordinate correspondence to its full polygon
boundary. Finite refinement supplies the finite PL certificate; the
result keeps the entire circle parameter, including its closing point.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

/-- Synchronized actual annulus charts induce the prescribed whole finite
PL correspondence between their positive-depth polygon boundaries. -/
theorem exists_synchronized_collar_boundary_homeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ A₁ : Set E} {L d : ℝ} {m n : ℕ}
    (Q₀ : Polygon E (m + 3)) (Q₁ : Polygon E (n + 3))
    (hQ₀ : Q₀.HasSimplicialEdges) (hQ₀i : Function.Injective Q₀)
    (hsub₀ : Q₀.boundary ℝ ⊆ A₀) (hsub₁ : Q₁.boundary ℝ ⊆ A₁)
    (c₀ : squareAnnulus L d ≃ₜ A₀) (c₁ : squareAnnulus L d ≃ₜ A₁)
    (hc₀ : c₀.IsFinitePL) (hc₁ : c₁.IsFinitePL)
    (hlevel₀ : ∀ p, (c₀ p : E) ∈ Q₀.boundary ℝ ↔ depth L p = d)
    (hlevel₁ : ∀ p, (c₁ p : E) ∈ Q₁.boundary ℝ ↔ depth L p = d) :
    ∃ eb : Q₀.boundary ℝ ≃ₜ Q₁.boundary ℝ,
      eb.IsFinitePL ∧ eb.symm.IsFinitePL ∧
      (∀ x : Q₀.boundary ℝ,
        (eb x : E) = c₁ (c₀.symm ⟨x, hsub₀ x.property⟩)) ∧
      ∀ (p : squareAnnulus L d) (hp : depth L p = d),
        (eb ⟨c₀ p, (hlevel₀ p).mpr hp⟩ : E) = c₁ p := by
  let e := c₀.symm.trans c₁
  obtain ⟨f, hf, hef⟩ := hc₀.symm.trans hc₁
  obtain ⟨_, heQ, _⟩ := Q₀.exists_finitePL_triangle_boundary_model hQ₀ hQ₀i
    TriangleDiskModel.rightTriangle TriangleDiskModel.independent_rightTriangle
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := heQ
  have hfQ : FinitePiecewiseAffineOn f (Q₀.boundary ℝ) := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hsub₀)
  have hfi : InjOn f (Q₀.boundary ℝ) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hef ⟨x, hsub₀ hx⟩).trans (hxy.trans (hef ⟨y, hsub₀ hy⟩).symm))))
  have him : f '' Q₀.boundary ℝ = Q₁.boundary ℝ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hsub₀ hx⟩]
      apply (hlevel₁ _).mpr
      apply (hlevel₀ _).mp
      change (c₀ (c₀.symm ⟨x, hsub₀ hx⟩) : E) ∈ Q₀.boundary ℝ
      simpa only [c₀.apply_symm_apply] using hx
    · intro hy
      let p := c₁.symm ⟨y, hsub₁ hy⟩
      have hp : depth L p = d := (hlevel₁ p).mp (by
        simpa only [p, c₁.apply_symm_apply] using hy)
      refine ⟨c₀ p, (hlevel₀ p).mpr hp, ?_⟩
      rw [← hef]
      change (c₁ (c₀.symm (c₀ p)) : E) = y
      rw [c₀.symm_apply_apply]
      exact congrArg Subtype.val (c₁.apply_symm_apply _)
  obtain ⟨b, hb, hbf⟩ := hfQ.exists_homeomorph_image hfi
  let eb := b.trans (Homeomorph.setCongr him)
  have heb : eb.IsFinitePL := by
    obtain ⟨g, hg, hbg⟩ := hb
    exact ⟨g, hg, hbg⟩
  have heval (x : Q₀.boundary ℝ) :
      (eb x : E) = c₁ (c₀.symm ⟨x, hsub₀ x.property⟩) :=
    (hbf x).trans (hef ⟨x, hsub₀ x.property⟩).symm
  refine ⟨eb, heb, heb.symm, heval, ?_⟩
  intro p hp
  rw [heval]
  exact congrArg (fun q ↦ (c₁ q : E)) (c₀.symm_apply_apply p)

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.ClosedSeamLocalInjectivity
section
set_option maxHeartbeats 1200000
/-!
# Local injectivity across closed attachment seams

Local injectivity on each closed source piece and exact cross-piece
fibers prove local injectivity of the actual pasted map. No local
injectivity assertion about the pasted map is supplied. This is the
seam criterion for Dehn022, section 10, circle replacement; see Hatcher
2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Dehn

theorem exists_open_injOn_inter_closed
    {X Y : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    {f : X → Y} (hf : IsLocallyInjective (fun x : A => f x)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f (U ∩ A) := by
  by_cases hx : x ∈ A
  · obtain ⟨V, hV, hxV, hinj⟩ := hf ⟨x, hx⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
    refine ⟨U, hU, hxV, ?_⟩
    intro y hy z hz heq
    exact congrArg Subtype.val (hinj (show (⟨y, hy.2⟩ : A) ∈ Subtype.val ⁻¹' U from hy.1)
      (show (⟨z, hz.2⟩ : A) ∈ Subtype.val ⁻¹' U from hz.1) heq)
  · refine ⟨Aᶜ, hA.isOpen_compl, hx, ?_⟩
    intro y hy
    exact (hy.1 hy.2).elim

/-- Two closed pieces covering the source preserve local injectivity
when their only equal-image cross pairs are literally the same point. -/
theorem isLocallyInjective_of_closed_cover
    {X Y : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    {f : X → Y}
    (hfA : IsLocallyInjective (fun x : A => f x))
    (hfB : IsLocallyInjective (fun x : B => f x))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, f x = f y → x = y) :
    IsLocallyInjective f := by
  intro x
  obtain ⟨U, hU, hxU, hiU⟩ := exists_open_injOn_inter_closed hA hfA x
  obtain ⟨V, hV, hxV, hiV⟩ := exists_open_injOn_inter_closed hB hfB x
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
  intro y hy z hz heq
  have hycover : y ∈ A ∪ B := hcover.symm ▸ mem_univ y
  have hzcover : z ∈ A ∪ B := hcover.symm ▸ mem_univ z
  rcases hycover with hyA | hyB <;> rcases hzcover with hzA | hzB
  · exact hiU ⟨hy.1, hyA⟩ ⟨hz.1, hzA⟩ heq
  · exact hcross y hyA z hzB heq
  · exact (hcross z hzA y hyB heq.symm).symm
  · exact hiV ⟨hy.2, hyB⟩ ⟨hz.2, hzB⟩ heq

/-- The same closed-seam criterion for a map on a literal union,
without requiring the two pieces to cover the ambient space. -/
theorem isLocallyInjective_on_closed_union
    {X Y : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) {f : X → Y}
    (hfA : IsLocallyInjective (fun x : A => f x))
    (hfB : IsLocallyInjective (fun x : B => f x))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, f x = f y → x = y) :
    IsLocallyInjective (fun x : ↥(A ∪ B) => f x) := by
  let A' : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let B' : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hcover : A' ∪ B' = univ := by
    ext x
    exact iff_true_intro x.property
  apply isLocallyInjective_of_closed_cover
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hcover
  · let j : A' → A := fun x => ⟨x.1, x.2⟩
    exact hfA.comp_right
      (by fun_prop : Continuous j) (fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : X)) h)))
  · let j : B' → B := fun x => ⟨x.1, x.2⟩
    exact hfB.comp_right
      (by fun_prop : Continuous j) (fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : X)) h)))
  · intro x hx y hy heq
    exact Subtype.ext (hcross x hx y hy heq)

/-- Disjoint closed retained pieces preserve local injectivity even
when their distant target images have existing double fibers. -/
theorem isLocallyInjective_on_disjoint_closed_union
    {X Y : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B) {f : X → Y}
    (hfA : IsLocallyInjective (fun x : A => f x))
    (hfB : IsLocallyInjective (fun x : B => f x)) :
    IsLocallyInjective (fun x : ↥(A ∪ B) => f x) := by
  intro x
  rcases x.property with hxA | hxB
  · obtain ⟨U, hU, hxU, hiU⟩ := exists_open_injOn_inter_closed hA hfA x
    refine ⟨Subtype.val ⁻¹' (U ∩ Bᶜ), (hU.inter hB.isOpen_compl).preimage continuous_subtype_val,
      ⟨hxU, Set.disjoint_left.mp hdis hxA⟩, ?_⟩
    intro y hy z hz heq
    exact Subtype.ext (hiU ⟨hy.1, y.property.resolve_right hy.2⟩
      ⟨hz.1, z.property.resolve_right hz.2⟩ heq)
  · obtain ⟨U, hU, hxU, hiU⟩ := exists_open_injOn_inter_closed hB hfB x
    refine ⟨Subtype.val ⁻¹' (U ∩ Aᶜ), (hU.inter hA.isOpen_compl).preimage continuous_subtype_val,
      ⟨hxU, Set.disjoint_right.mp hdis hxB⟩, ?_⟩
    intro y hy z hz heq
    exact Subtype.ext (hiU ⟨hy.1, y.property.resolve_left hy.2⟩
      ⟨hz.1, z.property.resolve_left hz.2⟩ heq)

/-- On a compact Hausdorff source the seam criterion gives actual
embedded compact neighborhoods, not just injective point germs. -/
theorem exists_compact_embedded_neighborhood
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hlocal : IsLocallyInjective f) (x : X) :
    ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x ∧
      Topology.IsEmbedding (fun y : K => f y) := by
  obtain ⟨U, hU, hxU, hiU⟩ := hlocal x
  obtain ⟨K, hxK, hK, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  refine ⟨K, hK.isCompact, hxK, ?_⟩
  exact (hf.comp continuous_subtype_val).isClosedEmbedding
    (fun y z h => Subtype.ext (hiU (hKU y.property) (hKU z.property) h)) |>.isEmbedding

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.NestedResolvedAnnulus
section
set_option maxHeartbeats 1200000
/-!
# Actual resolved annulus insertion in the nested circle source

The original closed source collar and whole corner parameter values
place the constructed resolving annulus between the unchanged exterior
and the actual retained inner disk copy. Finite PL pasting constructs
the map. The original full tube preimage and far-arm contacts force
all mixed fibers to be seam identifications, proving local injectivity
also across both seams. See Dehn022, section 10, and Hatcher 2014,
section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip
open scoped Topology
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- Insert the actual identity-monodromy resolving annulus into a
nested source collar. Inputs describe only original disks, a source
collar, original tube values, and the original full tube preimage. -/
theorem exists_nested_resolved_annulus_map
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hinjI : Function.Injective I)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hIsq : I.boundary ℝ ⊆ ball 0 1)
    (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (eb : Q.boundary ℝ ≃ₜ I.boundary ℝ) (heb : eb.IsFinitePL)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (c : squareAnnulus L d ≃ₜ ↥(closure P.inside \ I.inside)) (hc : c.IsFinitePL)
    (hnegative : ∀ p : squareAnnulus L d,
      (c p : V2) ∈ P.boundary ℝ ↔ depth L p = -d)
    (hpositive : ∀ p : squareAnnulus L d,
      (c p : V2) ∈ I.boundary ℝ ↔ depth L p = d)
    (f : V2 → X) (hf : PolyhedralPLInCharts e f D)
    (hlocal : IsLocallyInjective (fun x : D => f x))
    (τ : (P2 × ℝ) → X) (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (houter : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d),
      (p : P2) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d) →
        f (c p) = τ ((-d, d), s))
    (hinner : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d)
      (x : Q.boundary ℝ),
      (p : P2) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), d) →
      (eb x : V2) = c p → f x = τ ((d, d), s))
    (Told : Set V2) (htube : D ∩ f ⁻¹' (τ '' identityTube L d) = Told)
    (htouter : Told ∩ (D \ P.inside) = P.boundary ℝ)
    (htinner : Told ∩ closure Q.inside = Q.boundary ℝ) :
    ∃ (H : closure Q.inside ≃ₜ closure I.inside) (j : V2 → V2)
      (a : P2 → X) (g : V2 → X),
      H.IsFinitePL ∧ FinitePiecewiseAffineOn j (closure Q.inside) ∧
      (∀ x : closure Q.inside, j x = (H x : V2)) ∧
      (∀ x : Q.boundary ℝ, j x = (eb x : V2)) ∧
      j '' closure Q.inside = closure I.inside ∧
      Topology.IsEmbedding (fun p : squareAnnulus L d => a p) ∧
      PolyhedralPLInCharts e a (squareAnnulus L d) ∧
      PolyhedralPLInCharts e g D ∧ IsLocallyInjective (fun x : D => g x) ∧
      (∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x ∧
        Topology.IsEmbedding (fun y : K => g (y : D))) ∧
      (∀ x ∈ closure Q.inside, g (j x) = f x) ∧
      EqOn g f (D \ P.inside) ∧ EqOn g f R ∧
      (∀ p : squareAnnulus L d, g (c p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a (annulusMap L (by linarith) ((s : AddCircle (4 * L)), u)) =
          τ ((u, max |(u : ℝ)| b), s)) ∧
      g '' D = (f '' closure Q.inside ∪ f '' (D \ P.inside)) ∪ a '' squareAnnulus L d ∧
      (∀ x ∈ closure P.inside \ I.inside,
        ∀ y ∈ closure I.inside ∪ (D \ P.inside), g x = g y ↔ x = y) ∧
      (∀ W : Set X, D ∩ g ⁻¹' W =
        (j '' (closure Q.inside ∩ f ⁻¹' W) ∪ ((D \ P.inside) ∩ f ⁻¹' W)) ∪
          (fun p : squareAnnulus L d => (c p : V2)) '' {p | a p ∈ W}) ∧
      (∀ Z : Set X, (∀ x ∈ D, f x ∈ Z ↔ x ∈ R) →
        Disjoint (τ '' identityTube L d) Z →
        (∀ x ∈ D, g x ∈ Z ↔ x ∈ R) ∧ IsFinitePLBallPair V2 D (D ∩ g ⁻¹' Z)) ∧
      IsFinitePLBallPair V2 D R := by
  classical
  obtain ⟨H, j, hH, hj, hjH, hjb, himage, hcover₀, hcontactI, hcontactP, hdis₀, hball⟩ :=
    exists_nested_annulus_source_disk P I Q hP hinjP hI hinjI hQ hinjQ
      hPsq hIsq hQsq hIP hQI eb heb
  obtain ⟨hcover, hseamI, hseamP, hdis, hclosedC, hclosedO, hrim⟩ :=
    nested_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP
  obtain ⟨_, _, _, hQD⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
  have hQsub : closure Q.inside ⊆ D := hQD.trans ball_subset_closedBall
  have hIsub : closure I.inside ⊆ D := fun _ hx => hcover ▸ Or.inl (Or.inl hx)
  have hCsub : closure P.inside \ I.inside ⊆ D := fun _ hx => hcover ▸ Or.inl (Or.inr hx)
  obtain ⟨aa, E, a, _, haemb, haPL, hE, haE, haperiod, haimage, hasub, hacorners, _, _, _⟩ :=
    exists_identity_resolving_annulus e hcompat hd hwidth hb hbd true τ hτ hfib
  have haper (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a (annulusMap L (by linarith) ((s : AddCircle (4 * L)), u)) =
        τ ((u, max |(u : ℝ)| b), s) := by
    rw [← hE ((s : AddCircle (4 * L)), u), haE]
    exact haperiod s hs u
  obtain ⟨rI, hrI, hrIH⟩ := hH.symm
  obtain ⟨rC, hrC, hrCc⟩ := hc.symm
  have hrImap : MapsTo rI (closure I.inside) (closure Q.inside) := by
    intro x hx
    rw [← hrIH ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have hrCmap : MapsTo rC (closure P.inside \ I.inside) (squareAnnulus L d) := by
    intro x hx
    rw [← hrCc ⟨x, hx⟩]
    exact (c.symm ⟨x, hx⟩).property
  have hrIj (x : closure Q.inside) : rI (j x) = x := by
    rw [hjH, ← hrIH, H.symm_apply_apply]
  have hjrI (x : closure I.inside) : j (rI x) = x := by
    rw [← hrIH, hjH, H.apply_symm_apply]
  have hrCc' (p : squareAnnulus L d) : rC (c p) = p := by
    rw [← hrCc, c.symm_apply_apply]
  have hcoord (x : ↥(closure P.inside \ I.inside)) :
      (c ⟨rC x, hrCmap x.property⟩ : V2) = x := by
    have hp : (⟨rC x, hrCmap x.property⟩ : squareAnnulus L d) = c.symm x :=
      Subtype.ext (hrCc x).symm
    rw [hp, c.apply_symm_apply]
  have hagreeP (x : V2) (hx : x ∈ P.boundary ℝ) :
      a (rC x) = f x := by
    have hxC : x ∈ closure P.inside \ I.inside := (hseamP.symm ▸ hx).1
    let p : squareAnnulus L d := ⟨rC x, hrCmap hxC⟩
    have hcp : (c p : V2) = x := hcoord ⟨x, hxC⟩
    have hpdepth : depth L p = -d := (hnegative p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    rw [hpdepth] at hsp
    have hcval := (hacorners s hs).1
    simp only [if_true] at hcval
    exact (congrArg a hsp).trans (hcval.trans ((houter s hs p hsp).symm.trans (congrArg f hcp)))
  have hagreeI (x : V2) (hx : x ∈ I.boundary ℝ) :
      a (rC x) = f (rI x) := by
    have hxI : x ∈ closure I.inside := (hseamI.symm ▸ hx).1
    have hxC : x ∈ closure P.inside \ I.inside := (hseamI.symm ▸ hx).2
    let p : squareAnnulus L d := ⟨rC x, hrCmap hxC⟩
    let q : Q.boundary ℝ := eb.symm ⟨x, hx⟩
    have hq : j q = x := (hjb q).trans (congrArg Subtype.val (eb.apply_symm_apply _))
    have hqQ : (q : V2) ∈ closure Q.inside := by
      obtain ⟨_, hi, hfr, _⟩ := polygon_source_region Q
        (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
      have hxfront : (q : V2) ∈ frontier (closure Q.inside) := hfr.symm ▸ q.property
      simpa only [isClosed_closure.closure_eq] using frontier_subset_closure hxfront
    have hrq : rI x = q := by rw [← hq]; exact hrIj ⟨q, hqQ⟩
    have hcp : (c p : V2) = x := hcoord ⟨x, hxC⟩
    have hpdepth : depth L p = d := (hpositive p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    rw [hpdepth] at hsp
    have hcval := (hacorners s hs).2
    simp only [if_true] at hcval
    have heq : (eb q : V2) = c p :=
      (congrArg Subtype.val (eb.apply_symm_apply _)).trans hcp.symm
    rw [hrq]
    exact (congrArg a hsp).trans (hcval.trans (hinner s hs p q hsp heq).symm)
  have hrIcopy := hrI
  have hrCcopy := hrC
  obtain ⟨KI, hKI, hKIs, _⟩ := hrIcopy
  obtain ⟨KC, hKC, hKCs, _⟩ := hrCcopy
  obtain ⟨_, KO, hKO, hKOs⟩ := exists_polygon_source_complement P hP hinjP hPsq
  have hfi : PolyhedralPLInCharts e (f ∘ rI) KI.space :=
    hf.comp_finitePiecewiseAffineOn KI hKI (by simpa only [hKIs] using hrI)
      (fun _ hx => hQsub (hrImap (hKIs.subset hx)))
  have hfo : PolyhedralPLInCharts e f KO.space :=
    hf.restrict_finite KO hKO (fun _ hx => (hKOs.subset hx).1)
  have hfa : PolyhedralPLInCharts e (a ∘ rC) KC.space :=
    haPL.comp_finitePiecewiseAffineOn KC hKC (by simpa only [hKCs] using hrC)
      (fun _ hx => hrCmap (hKCs.subset hx))
  obtain ⟨v, hvPL, hvi, hvo⟩ := exists_circle_attachment_map_union hcompat KI KO hKI hKO hfi hfo
    (fun x hxi hxo => (Set.disjoint_left.mp hdis (hKIs.subset hxi) (hKOs.subset hxo)).elim)
  obtain ⟨KR, hKR, hKRs⟩ := KI.exists_finite_triangulation_union KO hKI hKO
  have hvR : PolyhedralPLInCharts e v KR.space := by simpa only [hKRs] using hvPL
  obtain ⟨g, hgPL, hgr, hga⟩ := exists_circle_attachment_map_union hcompat KR KC hKR hKC hvR hfa (by
    intro x hxr hxc
    rcases hKRs.subset hxr with hxi | hxo
    · rw [hvi hxi]
      exact (hagreeI x (hseamI ▸ ⟨hKIs.subset hxi, hKCs.subset hxc⟩)).symm
    · rw [hvo hxo]
      exact (hagreeP x (hseamP ▸ ⟨hKCs.subset hxc, hKOs.subset hxo⟩)).symm)
  have hdom : KR.space ∪ KC.space = D := by
    rw [hKRs, hKIs, hKOs, hKCs, union_right_comm]
    exact hcover
  have hgD : PolyhedralPLInCharts e g D := by simpa only [hdom] using hgPL
  have hgi (x : V2) (hx : x ∈ closure I.inside) : g x = f (rI x) :=
    (hgr (hKRs.symm ▸ Or.inl (hKIs.symm ▸ hx))).trans (hvi (hKIs.symm ▸ hx))
  have hgo : EqOn g f (D \ P.inside) := fun x hx =>
    (hgr (hKRs.symm ▸ Or.inr (hKOs.symm ▸ hx))).trans (hvo (hKOs.symm ▸ hx))
  have hgc (x : V2) (hx : x ∈ closure P.inside \ I.inside) : g x = a (rC x) :=
    hga (hKCs.symm ▸ hx)
  have hgj (x : V2) (hx : x ∈ closure Q.inside) : g (j x) = f x := by
    rw [hgi (j x) (himage ▸ mem_image_of_mem j hx), hrIj ⟨x, hx⟩]
  have hgca (p : squareAnnulus L d) : g (c p) = a p := by
    rw [hgc (c p) (c p).property, hrCc' p]
  have hinjC : InjOn g (closure P.inside \ I.inside) := by
    intro x hx y hy heq
    rw [hgc x hx, hgc y hy] at heq
    have hp := haemb.injective (show a (⟨rC x, hrCmap hx⟩ : squareAnnulus L d) =
      a (⟨rC y, hrCmap hy⟩ : squareAnnulus L d) from heq)
    exact (hcoord ⟨x, hx⟩).symm.trans ((congrArg (fun p => (c p : V2)) hp).trans (hcoord ⟨y, hy⟩))
  have hcross : ∀ x ∈ closure P.inside \ I.inside,
      ∀ y ∈ closure I.inside ∪ (D \ P.inside), g x = g y → x = y := by
    intro x hx y hy heq
    have hxtube : g x ∈ τ '' identityTube L d := by
      rw [hgc x hx]
      exact hasub (mem_image_of_mem a (hrCmap hx))
    have hytube : g y ∈ τ '' identityTube L d := heq ▸ hxtube
    rcases hy with hyI | hyO
    · rw [hgi y hyI] at hytube
      have hqbd : rI y ∈ Q.boundary ℝ := htinner ▸
        ⟨htube ▸ ⟨hQsub (hrImap hyI), hytube⟩, hrImap hyI⟩
      have hybd : y ∈ I.boundary ℝ := by
        have he := (hjb ⟨rI y, hqbd⟩).symm.trans (hjrI ⟨y, hyI⟩)
        rw [← show (eb ⟨rI y, hqbd⟩ : V2) = y from he]
        exact (eb ⟨rI y, hqbd⟩).property
      exact hinjC hx (hseamI.symm ▸ hybd).2 heq
    · rw [hgo hyO] at hytube
      have hybd : y ∈ P.boundary ℝ := htouter ▸ ⟨htube ▸ ⟨hyO.1, hytube⟩, hyO⟩
      exact hinjC hx (hseamP.symm ▸ hybd).1 heq
  have hlocalI : IsLocallyInjective (fun x : closure I.inside => g x) := by
    let k : closure I.inside → D := fun x => ⟨rI x, hQsub (hrImap x.property)⟩
    have hk : Continuous k := by
      have he : (fun x : closure I.inside => rI x) = fun x => (H.symm x : V2) :=
        funext fun x => (hrIH x).symm
      apply Continuous.subtype_mk
      rw [he]
      exact continuous_subtype_val.comp H.symm.continuous
    have hki : Function.Injective k := by
      intro x y heq
      apply H.symm.injective
      apply Subtype.ext
      exact (hrIH x).trans ((congrArg (fun z : D => (z : V2)) heq).trans (hrIH y).symm)
    have he : (fun x : closure I.inside => g x) = (fun x : D => f x) ∘ k :=
      funext fun x => hgi x x.property
    rw [he]
    exact hlocal.comp_right hk hki
  have hlocalO : IsLocallyInjective (fun x : ↥(D \ P.inside) => g x) := by
    have he : (fun x : ↥(D \ P.inside) => g x) =
        (fun x : D => f x) ∘ Set.inclusion (show D \ P.inside ⊆ D from sdiff_subset) :=
      funext fun x => hgo x.property
    rw [he]
    exact hlocal.comp_right (continuous_inclusion _) (Set.inclusion_injective _)
  have hlocalR := isLocallyInjective_on_disjoint_closed_union isClosed_closure hclosedO hdis hlocalI hlocalO
  have hlocalC : IsLocallyInjective (fun x : ↥(closure P.inside \ I.inside) => g x) := by
    have hi : Function.Injective (fun x : ↥(closure P.inside \ I.inside) => g x) :=
      fun x y heq => Subtype.ext (hinjC x.property y.property heq)
    exact hi.IsLocallyInjective
  have hlocalAll := isLocallyInjective_on_closed_union hclosedC
    (isClosed_closure.union hclosedO) hlocalC hlocalR hcross
  have hwhole : (closure P.inside \ I.inside) ∪ (closure I.inside ∪ (D \ P.inside)) = D := by
    rw [← union_assoc, union_comm (closure P.inside \ I.inside)]
    exact hcover
  have hlocalg : IsLocallyInjective (fun x : D => g x) := by
    exact hlocalAll.comp_right (Homeomorph.setCongr hwhole.symm).continuous
      (Homeomorph.setCongr hwhole.symm).injective
  have hembed : ∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x ∧
      Topology.IsEmbedding (fun y : K => g (y : D)) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
    exact exists_compact_embedded_neighborhood hgD.continuousOn.domRestrict hlocalg
  refine ⟨H, j, a, g, hH, hj, hjH, hjb, himage, haemb, haPL, hgD, hlocalg, hembed,
    hgj, hgo, fun _ hx => hgo (hrim hx), hgca, haper, ?_, ?_, ?_, ?_, hball⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases hcover.symm ▸ hx with (hxI | hxC) | hxO
      · exact Or.inl (Or.inl ⟨rI x, hrImap hxI, (hgi x hxI).symm⟩)
      · exact Or.inr ⟨rC x, hrCmap hxC, (hgc x hxC).symm⟩
      · exact Or.inl (Or.inr ⟨x, hxO, (hgo hxO).symm⟩)
    · rintro _ ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨j x, hIsub (himage ▸ mem_image_of_mem j hx), hgj x hx⟩
      · exact ⟨x, hx.1, hgo hx⟩
      · exact ⟨c ⟨p, hp⟩, hCsub (c ⟨p, hp⟩).property, hgca ⟨p, hp⟩⟩
  · intro x hx y hy
    exact ⟨hcross x hx y hy, fun he => congrArg g he⟩
  · intro W
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      change g x ∈ W at hxW
      rcases hcover.symm ▸ hx with (hxI | hxC) | hxO
      · refine Or.inl (Or.inl ⟨rI x, ⟨hrImap hxI, ?_⟩, hjrI ⟨x, hxI⟩⟩)
        rwa [hgi x hxI] at hxW
      · refine Or.inr ⟨⟨rC x, hrCmap hxC⟩, ?_, hcoord ⟨x, hxC⟩⟩
        rwa [hgc x hxC] at hxW
      · exact Or.inl (Or.inr ⟨hxO, by rwa [hgo hxO] at hxW⟩)
    · rintro ((⟨y, ⟨hy, hyW⟩, rfl⟩ | ⟨hxO, hxW⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨hIsub (himage ▸ mem_image_of_mem j hy), by rwa [mem_preimage, hgj y hy]⟩
      · exact ⟨hxO.1, by rwa [mem_preimage, hgo hxO]⟩
      · exact ⟨hCsub (c p).property, by rwa [mem_preimage, hgca p]⟩
  · intro Z hproper havoid
    obtain ⟨_, _, _, hPD⟩ := polygon_source_region P
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
    have hnewproper : ∀ x ∈ D, g x ∈ Z ↔ x ∈ R := by
      intro x hx
      rcases hcover.symm ▸ hx with (hxI | hxC) | hxO
      · have hleft : g x ∉ Z := by
          rw [hgi x hxI]
          intro hZ
          exact (ne_of_lt (hQD (hrImap hxI))) ((hproper (rI x) (hQsub (hrImap hxI))).mp hZ)
        have hright : x ∉ R := fun hr => (ne_of_lt (hPD (subset_closure (hIP hxI)))) hr
        exact iff_of_false hleft hright
      · have hleft : g x ∉ Z := by
          rw [hgc x hxC]
          exact Set.disjoint_left.mp havoid (hasub (mem_image_of_mem a (hrCmap hxC)))
        have hright : x ∉ R := fun hr => (ne_of_lt (hPD hxC.1)) hr
        exact iff_of_false hleft hright
      · rw [hgo hxO]
        exact hproper x hxO.1
    refine ⟨hnewproper, ?_⟩
    have hr : D ∩ g ⁻¹' Z = R := by
      ext x
      exact ⟨fun hx => (hnewproper x hx.1).mp hx.2,
        fun hx => ⟨sphere_subset_closedBall hx, (hnewproper x (sphere_subset_closedBall hx)).mpr hx⟩⟩
    rw [hr]
    exact hball

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.LocalInjectivity
section
set_option maxHeartbeats 1200000
/-!
# Local injectivity of an ordinary double-curve disk

At a double point an original raw crossing branch is embedded. Away
from the compact finite double locus the whole map is injective.
Thus local injectivity is a consequence of the ordinary model and
does not need to be supplied separately to circle surgery.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

theorem OrdinaryDoubleCurveModel.isLocallyInjective
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) :
    IsLocallyInjective (fun x : D2 => f x) := by
  classical
  let : Finite old.Index := old.finiteIndex
  have hG : IsClosed (doubleLocusOn f D2) := by
    rw [← old.cover]
    exact (isCompact_iUnion old.compact).isClosed
  intro x
  by_cases hx : (x : V2) ∈ doubleLocusOn f D2
  · obtain ⟨y, hy, hxy, hne⟩ := hx.2
    obtain ⟨C⟩ := old.crossings x x.property y hy hne hxy
    have hbranch (A : Set V2) (hAo : IsOpen ((Subtype.val : D2 → V2) ⁻¹' A))
        (hxA : (x : V2) ∈ A) (he : IsEmbedding (fun z : A => f z)) :
        ∃ U : Set D2, IsOpen U ∧ x ∈ U ∧ InjOn (fun z : D2 => f z) U := by
      refine ⟨Subtype.val ⁻¹' A, hAo, hxA, ?_⟩
      intro z hz w hw hzw
      exact Subtype.ext (congrArg (fun t : A => (t : V2)) (he.injective
        (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw))
    rcases C.labels with h | h
    · exact hbranch C.left C.left_open h.1 C.left_embedding
    · exact hbranch C.right C.right_open h.1 C.right_embedding
  · refine ⟨Subtype.val ⁻¹' (doubleLocusOn f D2)ᶜ,
      hG.isOpen_compl.preimage continuous_subtype_val, hx, ?_⟩
    intro z hz w hw hzw
    apply Subtype.ext
    by_contra hne
    exact hz ⟨z.property, w, w.property, hzw, hne⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.NestedInsertion
section
set_option maxHeartbeats 1200000
/-!
# Actual nested resolution from the original paired-circle collars

Construct the prescribed whole boundary map from synchronized collar
coordinates, reindex the original physical tube, and apply finite PL
annulus insertion. Both possible nested source orders use this same
construction. See Dehn022, section 10, and Hatcher 2014, section 3.1,
printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn.PairedCircleCollars

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
  {D : OrdinaryIntervalMarkedModel old i} {L d : ℝ}

theorem exists_nested_insertion (G : PairedCircleCollars D L d)
    (hd : 0 < d) (hwidth : 4 * d < L) {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : PolyhedralPLInCharts e f D2)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3)
    (j : Fin 2)
    (hnest : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    let P := (G.collar j).outer
    let I := (G.collar j).inner
    let Q := (G.collar j.rev).inner
    let c := (G.collar j).regionChart
    ∃ (H : closure Q.inside ≃ₜ closure I.inside) (J : V2 → V2)
      (a : P2 → X) (g : V2 → X),
      H.IsFinitePL ∧ FinitePiecewiseAffineOn J (closure Q.inside) ∧
      (∀ x : closure Q.inside, J x = (H x : V2)) ∧
      J '' closure Q.inside = closure I.inside ∧
      Topology.IsEmbedding (fun p : squareAnnulus L d ↦ a p) ∧
      PolyhedralPLInCharts e a (squareAnnulus L d) ∧
      PolyhedralPLInCharts e g D2 ∧ IsLocallyInjective (fun x : D2 ↦ g x) ∧
      (∀ x ∈ closure Q.inside, g (J x) = f x) ∧
      EqOn g f (D2 \ P.inside) ∧ EqOn g f Q2 ∧
      (∀ p : squareAnnulus L d, g (c p) = a p) ∧
      g '' D2 = (f '' closure Q.inside ∪ f '' (D2 \ P.inside)) ∪
        a '' squareAnnulus L d ∧
      (∀ x ∈ closure P.inside \ I.inside,
        ∀ y ∈ closure I.inside ∪ (D2 \ P.inside), g x = g y ↔ x = y) ∧
      (∀ W : Set X, D2 ∩ g ⁻¹' W =
        (J '' (closure Q.inside ∩ f ⁻¹' W) ∪ ((D2 \ P.inside) ∩ f ⁻¹' W)) ∪
          (fun p : squareAnnulus L d ↦ (c p : V2)) '' {p | a p ∈ W}) ∧
      (∀ Z : Set X, (∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) →
        Disjoint (G.tube '' _root_.Dehn.identityTube L d) Z →
        (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧ IsFinitePLBallPair V2 D2 (D2 ∩ g ⁻¹' Z)) ∧
      IsFinitePLBallPair V2 D2 Q2 ∧
      a '' squareAnnulus L d ⊆ G.tube '' _root_.Dehn.identityTube L d ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a (annulusMap L (by linarith) ((s : AddCircle (4 * L)), u)) =
          G.tube (_root_.Dehn.nestedTubeReindex j ((u, max |(u : ℝ)| b), s)) := by
  let P := (G.collar j).outer
  let I := (G.collar j).inner
  let Q := (G.collar j.rev).inner
  let c := (G.collar j).regionChart
  let tau := G.tube ∘ _root_.Dehn.nestedTubeReindex j
  have hQI : closure Q.inside ⊆ I.inside :=
    (G.collar j.rev).nested.trans (subset_closure.trans hnest)
  obtain ⟨eb, heb, _, heval, _⟩ :=
    _root_.Dehn.exists_synchronized_collar_boundary_homeomorph Q I
      (G.collar j.rev).inner_simplicial (G.collar j.rev).inner_injective
      (G.collar j.rev).boundary_subset_source.2 (G.collar j).boundary_subset_source.2
      (G.collar j.rev).chart (G.collar j).chart
      (G.collar j.rev).chart_PL (G.collar j).chart_PL
      (G.collar j.rev).inner_depth (G.collar j).inner_depth
  obtain ⟨htau, himage, htauFib⟩ := _root_.Dehn.nestedTubeReindex_map e G.length_pos hd
    j G.tube G.tube_PL G.tube_fibers
  have houter (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d)
      (hp : (p : P2) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) :
      f (c p) = tau ((-d, d), s) := by
    change f ((G.collar j).chart p) = _
    rw [G.period_value j s hs ⟨-d, by constructor <;> linarith⟩ p hp]
    exact congrArg G.tube (_root_.Dehn.nestedTubeReindex_corners j d s).1.symm
  have hinner (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d)
      (x : Q.boundary ℝ)
      (hp : (p : P2) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), d))
      (hx : (eb x : V2) = c p) : f x = tau ((d, d), s) := by
    have heq := (heval x).symm.trans hx
    have hparam : (G.collar j.rev).chart.symm
        ⟨x, (G.collar j.rev).boundary_subset_source.2 x.property⟩ = p :=
      (G.collar j).chart.injective (Subtype.ext heq)
    have hxp : (x : V2) = (G.collar j.rev).chart p := by
      rw [← hparam, (G.collar j.rev).chart.apply_symm_apply]
    rw [hxp, G.period_value j.rev s hs ⟨d, by constructor <;> linarith⟩ p hp]
    exact congrArg G.tube (_root_.Dehn.nestedTubeReindex_corners j d s).2.symm
  have hpre : D2 ∩ f ⁻¹' (tau '' _root_.Dehn.identityTube L d) =
      G.source 0 ∪ G.source 1 := by
    rw [himage]
    exact G.full_preimage
  obtain ⟨hout, hin⟩ := G.nested_contacts j hnest
  obtain ⟨H, J, a, g, hH, hJ, hJH, hJb, hJimage, haemb, haPL, hgPL, hglocal,
    hglocalEmb, hJvalue, houtside, hrim, hcollar, hperiod, hfullimage, hcross,
    hpreimage, hproper, hball⟩ :=
    _root_.Dehn.exists_nested_resolved_annulus_map e hcompat P I Q
      (G.collar j).outer_simplicial (G.collar j).outer_injective
      (G.collar j).inner_simplicial (G.collar j).inner_injective
      (G.collar j.rev).inner_simplicial (G.collar j.rev).inner_injective
      (G.boundaries_interior j).1 (G.boundaries_interior j).2
      (G.boundaries_interior j.rev).2 (G.collar j).nested hQI eb heb hd hwidth hb hbd
      c (G.collar j).regionChart_PL (G.collar j).outer_depth (G.collar j).inner_depth
      f hf old.isLocallyInjective tau htau htauFib houter hinner
      (G.source 0 ∪ G.source 1) hpre hout hin
  have hasub : a '' squareAnnulus L d ⊆ G.tube '' _root_.Dehn.identityTube L d := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth ⟨p, hp⟩
    let u : Icc (-d) d := ⟨depth L p, mem_squareAnnulus_iff_depth.mp hp⟩
    have hval : a p = tau (((u : ℝ), max |(u : ℝ)| b), s) :=
      (congrArg a hsp).trans (hperiod s hs u)
    apply himage.subset
    refine ⟨(((u : ℝ), max |(u : ℝ)| b), s), ?_, hval.symm⟩
    exact ⟨⟨u.property, ⟨by linarith [le_max_left |(u : ℝ)| b, abs_nonneg (u : ℝ)],
      max_le (abs_le.mpr u.property) hbd.le⟩⟩, hs⟩
  exact ⟨H, J, a, g, hH, hJ, hJH, hJimage, haemb, haPL, hgPL, hglocal,
    hJvalue, houtside, hrim, hcollar, hfullimage, hcross, hpreimage,
    fun Z hfZ hdis ↦ hproper Z hfZ (himage.symm ▸ hdis), hball, hasub, hperiod⟩

end PoincareMT.M76.Dehn.PairedCircleCollars
end
