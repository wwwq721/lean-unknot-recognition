-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL051
import MyMathProject.TopologyPilot.HKPL052

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterPrismBoundary
section
set_option maxHeartbeats 1200000
/-!
# The four prescribed faces of a signed quarter prism

The two radial faces and two end quarters form the actual disk
complementary to the outer lateral rectangle of the source sector.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

def signedTubeSectorPrescribed (eps delta : Bool) (α β : ℝ) : Set (P2 × ℝ) :=
  (signedTubeRadialRim eps delta ×ˢ Icc α β) ∪
    (signedTubeQuarter eps delta ×ˢ {α, β})

def signedTubeSectorRim (eps delta : Bool) (α β : ℝ) : Set (P2 × ℝ) :=
  (({signedTubeCorner 0 delta, signedTubeCorner 1 eps} : Set P2) ×ˢ Icc α β) ∪
    (signedTubeOuterArc eps delta ×ˢ {α, β})

theorem signedTubeSector_boundary_disks (eps delta : Bool) (α β : ℝ) (hαβ : α < β) :
    IsFinitePLBallPair (P2 × ℝ) (signedTubeQuarter eps delta ×ˢ Icc α β)
      ((signedTubeOuterArc eps delta ×ˢ Icc α β) ∪
        signedTubeSectorPrescribed eps delta α β) ∧
    IsFinitePLBallPair P2 (signedTubeOuterArc eps delta ×ˢ Icc α β)
      (signedTubeSectorRim eps delta α β) ∧
    IsFinitePLBallPair P2 (signedTubeSectorPrescribed eps delta α β)
      (signedTubeSectorRim eps delta α β) ∧
    (signedTubeOuterArc eps delta ×ˢ Icc α β) ∩
      signedTubeSectorPrescribed eps delta α β =
        signedTubeSectorRim eps delta α β := by
  classical
  let Q := signedTubeQuarter eps delta
  let O := signedTubeOuterArc eps delta
  let R := signedTubeRadialRim eps delta
  let ends : Set P2 := {signedTubeCorner 0 delta, signedTubeCorner 1 eps}
  let S := (O ×ˢ Icc α β) ∪ signedTubeSectorPrescribed eps delta α β
  have hQ := signedTube_quarter_ball eps delta
  have hOQ : O ⊆ Q := subset_union_left.trans hQ.1
  have hRQ : R ⊆ Q := subset_union_right.trans hQ.1
  have hends : O ∩ R = ends := signedTube_outer_inter_rim eps delta
  have hOBall : IsFinitePLBallPair ℝ O ends := by
    have hne : signedTubeCorner 1 eps ≠ signedTubeCorner 0 delta :=
      signedTube_corner_ne_corner 1 eps 0 delta (by simp)
    simpa only [O, ends, signedTubeOuterArc, pair_comm] using
      signedTube_segment_ball _ _ hne
  have hside := hOBall.prod (isFinitePLBallPair_Icc hαβ)
  change IsFinitePLBallPair P2 (O ×ˢ Icc α β)
    (signedTubeSectorRim eps delta α β) at hside
  have hball : IsFinitePLBallPair (P2 × ℝ) (Q ×ˢ Icc α β) S := by
    have h := hQ.prod (isFinitePLBallPair_Icc hαβ)
    have heq : ((O ∪ R) ×ˢ Icc α β) ∪ (Q ×ˢ {α, β}) = S := by
      ext x
      simp only [S, signedTubeSectorPrescribed, O, R, Q, mem_union, mem_prod]
      tauto
    rwa [heq] at h
  have hmeet : (O ×ˢ Icc α β) ∩ signedTubeSectorPrescribed eps delta α β =
      signedTubeSectorRim eps delta α β := by
    ext x
    have hm := Set.ext_iff.mp hends x.1
    change (x.1 ∈ O ∧ x.1 ∈ R) ↔ x.1 ∈ ends at hm
    have ho := hOQ (a := x.1)
    have ht : x.2 ∈ ({α, β} : Set ℝ) → x.2 ∈ Icc α β := by
      rintro (rfl | rfl)
      · exact ⟨le_rfl, hαβ.le⟩
      · exact ⟨hαβ.le, le_rfl⟩
    change ((x.1 ∈ O ∧ x.2 ∈ Icc α β) ∧
      ((x.1 ∈ R ∧ x.2 ∈ Icc α β) ∨ (x.1 ∈ Q ∧ x.2 ∈ ({α, β} : Set ℝ)))) ↔
      ((x.1 ∈ ends ∧ x.2 ∈ Icc α β) ∨ (x.1 ∈ O ∧ x.2 ∈ ({α, β} : Set ℝ)))
    tauto
  have hzR : (0, 0) ∈ R := Or.inl (left_mem_segment ℝ _ _)
  have hzO : (0, 0) ∉ O := by
    intro hz
    have h := hends.subset ⟨hz, hzR⟩
    rcases h with h | h
    · exact signedTube_corner_ne_center 0 delta h.symm
    · exact signedTube_corner_ne_center 1 eps h.symm
  have hout : (S \ (O ×ˢ Icc α β)).Nonempty := by
    refine ⟨((0, 0), α), Or.inr (Or.inl ⟨hzR, le_rfl, hαβ.le⟩), ?_⟩
    exact fun h => hzO h.1
  have hcomp := hball.boundary_disk_complement (by simp [Module.finrank_prod])
    hside subset_union_left hout
  have heq : S \ ((O ×ˢ Icc α β) \ signedTubeSectorRim eps delta α β) =
      signedTubeSectorPrescribed eps delta α β := by
    ext x
    have hm := Set.ext_iff.mp hmeet x
    change (x ∈ O ×ˢ Icc α β ∧ x ∈ signedTubeSectorPrescribed eps delta α β) ↔
      x ∈ signedTubeSectorRim eps delta α β at hm
    change ((x ∈ O ×ˢ Icc α β ∨ x ∈ signedTubeSectorPrescribed eps delta α β) ∧
      ¬(x ∈ O ×ˢ Icc α β ∧ x ∉ signedTubeSectorRim eps delta α β)) ↔
        x ∈ signedTubeSectorPrescribed eps delta α β
    constructor
    · rintro ⟨hx | hx, hn⟩
      · by_contra hnot
        exact hn ⟨hx, fun hr => hnot (hm.mpr hr).2⟩
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun h => h.2 (hm.mp ⟨h.1, hx⟩)⟩
  exact ⟨hball, hside, heq ▸ hcomp, hmeet⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterPrismFaceMaps
section
set_option maxHeartbeats 1200000
/-!
# Prescribed radial and end faces of a quarter prism

The two actual half-face maps paste along their unchanged axis.
End-face projections retain the quarter coordinate exactly.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signed_diamond_quarter_restriction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s Q : Set E} (G : signedTubeDiamond ≃ₜ s) (hG : G.IsFinitePL)
    (eps delta : Bool) (hQ : Q ⊆ s)
    (hmem : ∀ x : signedTubeDiamond,
      (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ Q) :
    ∃ e : signedTubeQuarter eps delta ≃ₜ Q, e.IsFinitePL ∧
      ∀ x, (e x : E) =
        G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ := by
  have hsrc : signedTubeQuarter eps delta ⊆ signedTubeDiamond :=
    fun _ hx => mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩
  let e := G.restrictSubsets hsrc hQ hmem
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    signedTube_quarter_ball eps delta
  exact ⟨e, hG.restrictSubsets hsrc hQ hmem K hK hKs, fun _ => rfl⟩

noncomputable def signedTubeQuarterEndProjection (eps delta : Bool) (t : ℝ) :
    ↥(signedTubeQuarter eps delta ×ˢ {t}) ≃ₜ signedTubeQuarter eps delta :=
  (Homeomorph.Set.prod _ _).trans (Homeomorph.prodUnique _ _)

theorem signedTubeQuarterEndProjection_isFinitePL (eps delta : Bool) (t : ℝ) :
    (signedTubeQuarterEndProjection eps delta t).IsFinitePL := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (signedTube_quarter_ball eps delta).prod_singleton t
  exact ⟨Prod.fst, ⟨K, hK, hKs,
    K.affineOnFaces_affine (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap⟩,
      fun _ => rfl⟩

theorem exists_signed_sector_radial_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) (α β : ℝ) {F0 F1 Z : Set E}
    (f0 : ↥(signedTubeRadius 0 delta ×ˢ Icc α β) ≃ₜ F0)
    (f1 : ↥(signedTubeRadius 1 eps ×ˢ Icc α β) ≃ₜ F1)
    (hf0 : f0.IsFinitePL) (hf1 : f1.IsFinitePL)
    (hinter : F0 ∩ F1 = Z) (z : Icc α β → E)
    (haxis : ∀ x : ↥(signedTubeRadius 0 delta ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (f0 x : E) ∈ Z)
    (hz0 : ∀ t : Icc α β,
      (f0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t)
    (hz1 : ∀ t : Icc α β,
      (f1 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t) :
    ∃ f : ↥(signedTubeRadialRim eps delta ×ˢ Icc α β) ≃ₜ ↥(F0 ∪ F1),
      f.IsFinitePL ∧
      (∀ x : ↥(signedTubeRadius 0 delta ×ˢ Icc α β),
        (f ⟨x, Or.inl x.property.1, x.property.2⟩ : E) = f0 x) ∧
      ∀ x : ↥(signedTubeRadius 1 eps ×ˢ Icc α β),
        (f ⟨x, Or.inr x.property.1, x.property.2⟩ : E) = f1 x := by
  have hoverlap (x : ↥(signedTubeRadius 0 delta ×ˢ Icc α β)) :
      (x : P2 × ℝ) ∈ signedTubeRadius 1 eps ×ˢ Icc α β ↔ (f0 x : E) ∈ F1 := by
    have hs : (x : P2 × ℝ).1 ∈ signedTubeRadius 1 eps ↔
        (x : P2 × ℝ).1 = (0, 0) := by
      rw [← mem_singleton_iff, ← signedTube_cross_radius_inter eps delta]
      simp only [mem_inter_iff, x.property.1, true_and]
    have ht : (f0 x : E) ∈ F1 ↔ (f0 x : E) ∈ Z := by
      rw [← hinter]
      simp only [mem_inter_iff, (f0 x).property, true_and]
    simpa only [mem_prod, x.property.2, and_true] using hs.trans ((haxis x).trans ht.symm)
  have hagree (x : P2 × ℝ) (hx0 : x ∈ signedTubeRadius 0 delta ×ˢ Icc α β)
      (hx1 : x ∈ signedTubeRadius 1 eps ×ˢ Icc α β) :
      (f0 ⟨x, hx0⟩ : E) = f1 ⟨x, hx1⟩ := by
    have hx : x.1 = (0, 0) :=
      (signedTube_cross_radius_inter eps delta).subset ⟨hx0.1, hx1.1⟩
    have heq : x = ((0, 0), x.2) := Prod.ext hx rfl
    have he0 : (⟨x, hx0⟩ : ↥(signedTubeRadius 0 delta ×ˢ Icc α β)) =
        ⟨((0, 0), x.2), left_mem_segment ℝ _ _, hx0.2⟩ := Subtype.ext heq
    have he1 : (⟨x, hx1⟩ : ↥(signedTubeRadius 1 eps ×ˢ Icc α β)) =
        ⟨((0, 0), x.2), left_mem_segment ℝ _ _, hx0.2⟩ := Subtype.ext heq
    rw [he0, he1]
    exact (hz0 ⟨x.2, hx0.2⟩).trans (hz1 ⟨x.2, hx0.2⟩).symm
  obtain ⟨f, hf, hkeep0, hkeep1⟩ :=
    Homeomorph.exists_union_finitePL f0 f1 hf0 hf1 hoverlap hagree
  have hsource : (signedTubeRadius 0 delta ×ˢ Icc α β) ∪
      (signedTubeRadius 1 eps ×ˢ Icc α β) = signedTubeRadialRim eps delta ×ˢ Icc α β := by
    ext x
    simp only [signedTubeRadialRim, mem_union, mem_prod]
    tauto
  let f' := (Homeomorph.setCongr hsource.symm).trans f
  exact ⟨f', hf.setCongr hsource rfl, hkeep0, hkeep1⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterPrismEndMaps
section
set_option maxHeartbeats 1200000
/-!
# The two prescribed end-quarter maps of a sector

Disjoint target end quarters are pasted using the original quarter maps.
The half-face end preimage follows from their exact common radius values.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signed_sector_end_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) (α β : ℝ) (hαβ : α < β) {Q0 Q1 : Set E}
    (e0 : signedTubeQuarter eps delta ≃ₜ Q0) (e1 : signedTubeQuarter eps delta ≃ₜ Q1)
    (he0 : e0.IsFinitePL) (he1 : e1.IsFinitePL) (hdisj : Disjoint Q0 Q1) :
    ∃ e : ↥(signedTubeQuarter eps delta ×ˢ ({α, β} : Set ℝ)) ≃ₜ ↥(Q0 ∪ Q1),
      e.IsFinitePL ∧
      (∀ x : signedTubeQuarter eps delta,
        (e ⟨(x, α), x.property, Or.inl rfl⟩ : E) = e0 x) ∧
      ∀ x : signedTubeQuarter eps delta,
        (e ⟨(x, β), x.property, Or.inr rfl⟩ : E) = e1 x := by
  let f0 := (signedTubeQuarterEndProjection eps delta α).trans e0
  let f1 := (signedTubeQuarterEndProjection eps delta β).trans e1
  have hf0 : f0.IsFinitePL := (signedTubeQuarterEndProjection_isFinitePL eps delta α).trans he0
  have hf1 : f1.IsFinitePL := (signedTubeQuarterEndProjection_isFinitePL eps delta β).trans he1
  have hoverlap (x : ↥(signedTubeQuarter eps delta ×ˢ {α})) :
      (x : P2 × ℝ) ∈ signedTubeQuarter eps delta ×ˢ {β} ↔ (f0 x : E) ∈ Q1 := by
    constructor
    · intro hx
      exact (hαβ.ne (x.property.2.symm.trans hx.2)).elim
    · intro hx
      exact (disjoint_left.mp hdisj (f0 x).property hx).elim
  have hagree (x : P2 × ℝ) (h0 : x ∈ signedTubeQuarter eps delta ×ˢ {α})
      (h1 : x ∈ signedTubeQuarter eps delta ×ˢ {β}) :
      (f0 ⟨x, h0⟩ : E) = f1 ⟨x, h1⟩ :=
    (hαβ.ne (h0.2.symm.trans h1.2)).elim
  obtain ⟨f, hf, hkeep0, hkeep1⟩ :=
    Homeomorph.exists_union_finitePL f0 f1 hf0 hf1 hoverlap hagree
  have hsource : (signedTubeQuarter eps delta ×ˢ {α}) ∪
      (signedTubeQuarter eps delta ×ˢ {β}) =
        signedTubeQuarter eps delta ×ˢ ({α, β} : Set ℝ) := by
    ext x
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  let e := (Homeomorph.setCongr hsource.symm).trans f
  refine ⟨e, hf.setCongr hsource rfl, ?_, ?_⟩
  · intro x
    exact hkeep0 ⟨(x, α), x.property, rfl⟩
  · intro x
    exact hkeep1 ⟨(x, β), x.property, rfl⟩

theorem signed_half_face_end_preimage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) (i : Fin 2) (sign : Bool) (α β t : ℝ) (ht : t ∈ Icc α β)
    {F Q : Set E} (hRQ : signedTubeRadius i sign ⊆ signedTubeQuarter eps delta)
    (f : ↥(signedTubeRadius i sign ×ˢ Icc α β) ≃ₜ F)
    (e : signedTubeQuarter eps delta ≃ₜ Q)
    (hcontact : ∀ x : signedTubeQuarter eps delta,
      (e x : E) ∈ F ↔ (x : P2) ∈ signedTubeRadius i sign)
    (hkeep : ∀ x : signedTubeRadius i sign,
      (f ⟨(x, t), x.property, ht⟩ : E) = e ⟨x, hRQ x.property⟩)
    (x : ↥(signedTubeRadius i sign ×ˢ Icc α β)) :
    (x : P2 × ℝ).2 = t ↔ (f x : E) ∈ Q := by
  constructor
  · intro htime
    have heq : x = ⟨((x : P2 × ℝ).1, t), x.property.1, ht⟩ :=
      Subtype.ext (Prod.ext rfl htime)
    rw [heq]
    exact (hkeep ⟨(x : P2 × ℝ).1, x.property.1⟩).symm ▸ (e _).property
  · intro hQ
    let y := e.symm ⟨f x, hQ⟩
    have hyval : (e y : E) = f x := congrArg Subtype.val (e.apply_symm_apply _)
    have hyR : (y : P2) ∈ signedTubeRadius i sign :=
      (hcontact y).mp (hyval.symm ▸ (f x).property)
    have hfy : f ⟨(y, t), hyR, ht⟩ = f x :=
      Subtype.ext ((hkeep ⟨y, hyR⟩).trans hyval)
    exact (congrArg (fun z : ↥(signedTubeRadius i sign ×ˢ Icc α β) =>
      (z : P2 × ℝ).2) (f.injective hfy)).symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterPrismPrescribedMap
section
set_option maxHeartbeats 1200000
/-!
# The prescribed four-face map of a signed sector

Paste the two actual half-face maps and the two actual end-quarter maps.
Exact end preimages are derived from their shared radius values.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem signedTubeRadius_subset_radialRim (signs : Fin 2 → Bool) (i : Fin 2) :
    signedTubeRadius i (signs i.rev) ⊆ signedTubeRadialRim (signs 0) (signs 1) := by
  fin_cases i
  · exact subset_union_left
  · exact subset_union_right

theorem signedTubeRadius_subset_quarter (signs : Fin 2 → Bool) (i : Fin 2) :
    signedTubeRadius i (signs i.rev) ⊆ signedTubeQuarter (signs 0) (signs 1) := by
  fin_cases i
  · exact fun _ hx => (signedTube_quarter_ball (signs 0) (signs 1)).1 (Or.inr (Or.inl hx))
  · exact fun _ hx => (signedTube_quarter_ball (signs 0) (signs 1)).1 (Or.inr (Or.inr hx))

theorem exists_signed_sector_prescribed_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (signs : Fin 2 → Bool) (α β : ℝ) (hαβ : α < β)
    (F : Fin 2 → Set E) (Q : Bool → Set E) (Z : Set E)
    (f : ∀ i, ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc α β) ≃ₜ F i)
    (e : ∀ j, signedTubeQuarter (signs 0) (signs 1) ≃ₜ Q j)
    (hf : ∀ i, (f i).IsFinitePL) (he : ∀ j, (e j).IsFinitePL)
    (hinter : F 0 ∩ F 1 = Z) (hdisj : Disjoint (Q false) (Q true))
    (z : Icc α β → E)
    (haxis : ∀ x : ↥(signedTubeRadius 0 (signs 1) ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (f 0 x : E) ∈ Z)
    (hz : ∀ i (t : Icc α β),
      (f i ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t)
    (hcontact : ∀ j i (x : signedTubeQuarter (signs 0) (signs 1)),
      (e j x : E) ∈ F i ↔ (x : P2) ∈ signedTubeRadius i (signs i.rev))
    (hkeep : ∀ i j (x : signedTubeRadius i (signs i.rev)),
      (f i ⟨(x, if j then β else α), x.property,
        by cases j <;> simp [hαβ.le]⟩ : E) =
          e j ⟨x, signedTubeRadius_subset_quarter signs i x.property⟩) :
    ∃ H : signedTubeSectorPrescribed (signs 0) (signs 1) α β ≃ₜ
        ↥((F 0 ∪ F 1) ∪ (Q false ∪ Q true)),
      H.IsFinitePL ∧
      (∀ i (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc α β)),
        (H ⟨x, Or.inl ⟨signedTubeRadius_subset_radialRim signs i x.property.1,
          x.property.2⟩⟩ : E) = f i x) ∧
      ∀ j (x : signedTubeQuarter (signs 0) (signs 1)),
        (H ⟨(x, if j then β else α), Or.inr ⟨x.property,
          by cases j <;> simp⟩⟩ : E) = e j x := by
  classical
  let R := signedTubeRadialRim (signs 0) (signs 1)
  let sourceQ := signedTubeQuarter (signs 0) (signs 1)
  let time := fun j : Bool => if j then β else α
  have htime (j : Bool) : time j ∈ Icc α β := by cases j <;> exact (by simpa [time] using hαβ.le)
  have hRQ : R ⊆ sourceQ :=
    fun _ hx => (signedTube_quarter_ball (signs 0) (signs 1)).1 (Or.inr hx)
  obtain ⟨r, hr, hr0, hr1⟩ := exists_signed_sector_radial_map (signs 0) (signs 1) α β
    (f 0) (f 1) (hf 0) (hf 1) hinter z haxis (hz 0) (hz 1)
  have hrad (i : Fin 2) : signedTubeRadius i (signs i.rev) ⊆ R :=
    signedTubeRadius_subset_radialRim signs i
  have hrkeep (i : Fin 2) (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc α β)) :
      (r ⟨x, hrad i x.property.1, x.property.2⟩ : E) = f i x := by
    fin_cases i
    · exact hr0 x
    · exact hr1 x
  have hpre (i : Fin 2) (j : Bool)
      (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc α β)) :
      (x : P2 × ℝ).2 = time j ↔ (f i x : E) ∈ Q j :=
    signed_half_face_end_preimage (signs 0) (signs 1) i (signs i.rev) α β
      (time j) (htime j) (signedTubeRadius_subset_quarter signs i)
      (f i) (e j) (hcontact j i) (hkeep i j) x
  have hrpre (j : Bool) (x : ↥(R ×ˢ Icc α β)) :
      (x : P2 × ℝ).2 = time j ↔ (r x : E) ∈ Q j := by
    rcases x.property.1 with hx | hx
    · have hv := hrkeep 0 ⟨x, hx, x.property.2⟩
      exact (hpre 0 j ⟨x, hx, x.property.2⟩).trans (by rw [← hv])
    · have hv := hrkeep 1 ⟨x, hx, x.property.2⟩
      exact (hpre 1 j ⟨x, hx, x.property.2⟩).trans (by rw [← hv])
  have hrend (j : Bool) (x : R) :
      (r ⟨(x, time j), x.property, htime j⟩ : E) = e j ⟨x, hRQ x.property⟩ := by
    rcases x.property with hx | hx
    · exact (hrkeep 0 ⟨(x, time j), hx, htime j⟩).trans (hkeep 0 j ⟨x, hx⟩)
    · exact (hrkeep 1 ⟨(x, time j), hx, htime j⟩).trans (hkeep 1 j ⟨x, hx⟩)
  obtain ⟨d, hd, hd0, hd1⟩ := exists_signed_sector_end_map
    (signs 0) (signs 1) α β hαβ (e false) (e true) (he false) (he true) hdisj
  have hdend (j : Bool) (x : sourceQ) :
      (d ⟨(x, time j), x.property, by cases j <;> simp [time]⟩ : E) = e j x := by
    cases j
    · exact hd0 x
    · exact hd1 x
  have hoverlap (x : ↥(R ×ˢ Icc α β)) :
      (x : P2 × ℝ) ∈ sourceQ ×ˢ ({α, β} : Set ℝ) ↔ (r x : E) ∈ Q false ∪ Q true := by
    have h0 := hrpre false x
    have h1 := hrpre true x
    simpa only [mem_prod, hRQ x.property.1, true_and, mem_insert_iff,
      mem_singleton_iff, mem_union, time, Bool.false_eq_true, if_false, if_true] using h0.or h1
  have hagree (x : P2 × ℝ) (hxR : x ∈ R ×ˢ Icc α β)
      (hxQ : x ∈ sourceQ ×ˢ ({α, β} : Set ℝ)) :
      (r ⟨x, hxR⟩ : E) = d ⟨x, hxQ⟩ := by
    rcases x with ⟨y, t⟩
    rcases hxQ.2 with h | h
    · change t = α at h
      subst t
      exact (hrend false ⟨y, hxR.1⟩).trans (hdend false ⟨y, hxQ.1⟩).symm
    · change t = β at h
      subst t
      exact (hrend true ⟨y, hxR.1⟩).trans (hdend true ⟨y, hxQ.1⟩).symm
  obtain ⟨H, hH, hHr, hHd⟩ := Homeomorph.exists_union_finitePL r d hr hd hoverlap hagree
  refine ⟨H, hH, ?_, ?_⟩
  · intro i x
    exact (hHr ⟨x, hrad i x.property.1, x.property.2⟩).trans (hrkeep i x)
  · intro j x
    exact (hHd ⟨(x, time j), x.property, by cases j <;> simp [time]⟩).trans (hdend j x)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.NestedPLBallBoundary
section
set_option maxHeartbeats 1200000
/-!
# Approach to the rim of a nested finite PL ball

The actual chart of the larger ball identifies the smaller rim with
an ambient frontier in their common model dimension. Away from the
larger rim, complement approach stays inside the larger ball.
See Alexander 1924, p. 7, Hudson 1969, pp. 15--19, 60--61 and
M76 derivations 247 and 256.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A point on the rim of a nested finite PL ball, away from the
larger rim, is approached from the larger ball outside the smaller one.
Both ball pairs have the same model dimension. See Alexander p. 7,
Hudson pp. 60--61 and M76 derivations 247 and 256. -/
theorem IsFinitePLBallPair.mem_closure_sdiff_of_nested
    {s b t c : Set E} (hs : IsFinitePLBallPair V s b)
    (ht : IsFinitePLBallPair V t c) (hst : s ⊆ t)
    {x : E} (hxb : x ∈ b) (hxc : x ∉ c) : x ∈ closure (t \ s) := by
  have hxt : x ∈ t := hst (hs.1 hxb)
  obtain ⟨_, C, hC, _, _, e, he, heb⟩ := ht
  have hecopy := he
  obtain ⟨f, hf, hfval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  have hfmap (z : E) (hz : z ∈ t) : f z ∈ C :=
    hfval ⟨z, hz⟩ ▸ (e ⟨z, hz⟩).property
  have hinj : InjOn f t := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hfval ⟨z, hz⟩).trans (hzw.trans (hfval ⟨w, hw⟩).symm))))
  have hgmap (y : V) (hy : y ∈ C) : g y ∈ t :=
    hgval ⟨y, hy⟩ ▸ (e.symm ⟨y, hy⟩).property
  have hfg (y : V) (hy : y ∈ C) : f (g y) = y := by
    rw [← hgval ⟨y, hy⟩, ← hfval (e.symm ⟨y, hy⟩), e.apply_symm_apply]
  have hgf (z : E) (hz : z ∈ t) : g (f z) = z := by
    rw [← hfval ⟨z, hz⟩, ← hgval (e ⟨z, hz⟩), e.symm_apply_apply]
  have hsmall := hs.image_of_subset hf hst hinj
  have hxfront : f x ∈ frontier (f '' s) := by
    rw [hsmall.frontier_eq_of_finrank_eq rfl]
    exact mem_image_of_mem f hxb
  have hxint : f x ∈ interior C := by
    by_contra hn
    have hxfrontC : f x ∈ frontier C := ⟨subset_closure (hfmap x hxt), hn⟩
    exact hxc ((heb ⟨x, hxt⟩).mpr (by rwa [hfval]))
  have hxcompl : f x ∈ closure (f '' s)ᶜ := by
    rw [closure_compl]
    exact hxfront.2
  have hxcl : f x ∈ closure (C \ f '' s) :=
    closure_mono (inter_subset_inter_left _ interior_subset)
      (isOpen_interior.inter_closure ⟨hxint, hxcompl⟩)
  have hmap : MapsTo g (C \ f '' s) (t \ s) := by
    intro y hy
    refine ⟨hgmap y hy.1, ?_⟩
    intro hys
    exact hy.2 ⟨g y, hys, hfg y hy.1⟩
  have hcontinuous : ContinuousOn g (closure (C \ f '' s)) :=
    hg.continuousOn.mono (closure_minimal sdiff_subset hC.isClosed)
  have hresult := hmap.closure_of_continuousOn hcontinuous hxcl
  rwa [hgf x hxt] at hresult

/-- Two finite PL ball pairs with one carrier and model dimension
have the same specified rim. A putative unmatched rim point would
be approached from the empty difference of that carrier with itself.
See Hudson pp. 60--61 and M76 derivation 256. -/
theorem IsFinitePLBallPair.boundary_eq_of_same_carrier
    {s b c : Set E} (hb : IsFinitePLBallPair V s b)
    (hc : IsFinitePLBallPair V s c) : b = c := by
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    have h := hb.mem_closure_sdiff_of_nested hc Subset.rfl hx hn
    simp only [sdiff_self, closure_empty, mem_empty_iff_false] at h
  · intro x hx
    by_contra hn
    have h := hc.mem_closure_sdiff_of_nested hb Subset.rfl hx hn
    simp only [sdiff_self, closure_empty, mem_empty_iff_false] at h

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterBoundaryMaps
section
set_option maxHeartbeats 1200000
/-!
# Outer-arc preservation by an already prescribed quarter map

Finite PL boundary invariance and the retained radial and endpoint
preimages recover the outer arc of the same quarter map.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

theorem finitePL_ball_boundary_iff
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s b : Set E} {t c : Set F}
    (hs : IsFinitePLBallPair V s b) (ht : IsFinitePLBallPair V t c)
    (e : s ≃ₜ t) (he : e.IsFinitePL) (x : s) :
    (x : E) ∈ b ↔ (e x : F) ∈ c := by
  obtain ⟨f, hf, hval⟩ := he
  have hinj : InjOn f s := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hval ⟨z, hz⟩).trans (hzw.trans (hval ⟨w, hw⟩).symm))))
  have himage : f '' s = t := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hval ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hval, e.apply_symm_apply]
  have hball := hs.image hf hinj
  rw [himage] at hball
  have hboundary : f '' b = c := hball.boundary_eq_of_same_carrier ht
  rw [← hboundary, hval]
  constructor
  · exact fun hx => mem_image_of_mem f hx
  · rintro ⟨z, hz, hzx⟩
    exact hinj (hs.1 hz) x.property hzx ▸ hz

theorem signed_quarter_outer_arc_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) {Q outer radial ends : Set E}
    (hQ : IsFinitePLBallPair (ℝ × ℝ) Q (outer ∪ radial))
    (hinter : outer ∩ radial = ends)
    (e : signedTubeQuarter eps delta ≃ₜ Q) (he : e.IsFinitePL)
    (hradial : ∀ x : signedTubeQuarter eps delta,
      (x : ℝ × ℝ) ∈ signedTubeRadialRim eps delta ↔ (e x : E) ∈ radial)
    (hends : ∀ x : signedTubeQuarter eps delta, (x : ℝ × ℝ) ∈
      ({signedTubeCorner 0 delta, signedTubeCorner 1 eps} : Set (ℝ × ℝ)) ↔ (e x : E) ∈ ends)
    (x : signedTubeQuarter eps delta) :
    (x : ℝ × ℝ) ∈ signedTubeOuterArc eps delta ↔ (e x : E) ∈ outer := by
  have hboundary := finitePL_ball_boundary_iff (signedTube_quarter_ball eps delta) hQ e he x
  have hs := Set.ext_iff.mp (signedTube_outer_inter_rim eps delta) (x : ℝ × ℝ)
  have ht := Set.ext_iff.mp hinter (e x : E)
  have hr := hradial x
  have hm := hends x
  change ((x : ℝ × ℝ) ∈ signedTubeOuterArc eps delta ∨
      (x : ℝ × ℝ) ∈ signedTubeRadialRim eps delta) ↔
    ((e x : E) ∈ outer ∨ (e x : E) ∈ radial) at hboundary
  change ((x : ℝ × ℝ) ∈ signedTubeOuterArc eps delta ∧
      (x : ℝ × ℝ) ∈ signedTubeRadialRim eps delta) ↔
    (x : ℝ × ℝ) ∈ ({signedTubeCorner 0 delta, signedTubeCorner 1 eps} : Set (ℝ × ℝ)) at hs
  change ((e x : E) ∈ outer ∧ (e x : E) ∈ radial) ↔ (e x : E) ∈ ends at ht
  tauto

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterPrismVolumeMap
section
set_option maxHeartbeats 1200000
/-!
# Extend the actual four prescribed sector faces over the volume

The boundary map is constructed from the given half-face and end-quarter
maps. Its rim is preserved by finite PL boundary invariance. Extend over
the actual complementary lateral disk and then the actual three-ball.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)

theorem exists_signed_sector_volume_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (signs : Fin 2 → Bool) (α β : ℝ) (hαβ : α < β)
    (F : Fin 2 → Set E) (Q : Bool → Set E) (Z N S rim : Set E)
    (hBall : IsFinitePLBallPair V3 N S)
    (hDisk : IsFinitePLBallPair P2 ((F 0 ∪ F 1) ∪ (Q false ∪ Q true)) rim)
    (hSub : (F 0 ∪ F 1) ∪ (Q false ∪ Q true) ⊆ S)
    (hOut : (S \ ((F 0 ∪ F 1) ∪ (Q false ∪ Q true))).Nonempty)
    (f : ∀ i, ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc α β) ≃ₜ F i)
    (e : ∀ j, signedTubeQuarter (signs 0) (signs 1) ≃ₜ Q j)
    (hf : ∀ i, (f i).IsFinitePL) (he : ∀ j, (e j).IsFinitePL)
    (hinter : F 0 ∩ F 1 = Z) (hdisj : Disjoint (Q false) (Q true))
    (z : Icc α β → E)
    (haxis : ∀ x : ↥(signedTubeRadius 0 (signs 1) ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (f 0 x : E) ∈ Z)
    (hz : ∀ i (t : Icc α β),
      (f i ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t)
    (hcontact : ∀ j i (x : signedTubeQuarter (signs 0) (signs 1)),
      (e j x : E) ∈ F i ↔ (x : P2) ∈ signedTubeRadius i (signs i.rev))
    (hkeep : ∀ i j (x : signedTubeRadius i (signs i.rev)),
      (f i ⟨(x, if j then β else α), x.property,
        by cases j <;> simp [hαβ.le]⟩ : E) =
          e j ⟨x, signedTubeRadius_subset_quarter signs i x.property⟩) :
    ∃ H : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc α β) ≃ₜ N,
      H.IsFinitePL ∧
      (∀ i (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc α β)),
        (H ⟨x, signedTubeRadius_subset_quarter signs i x.property.1, x.property.2⟩ : E) = f i x) ∧
      (∀ j (x : signedTubeQuarter (signs 0) (signs 1)),
        (H ⟨(x, if j then β else α), x.property, by cases j <;> simp [hαβ.le]⟩ : E) = e j x) ∧
      ∀ x : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc α β),
        (x : P2 × ℝ) ∈
          (signedTubeOuterArc (signs 0) (signs 1) ×ˢ Icc α β) ∪
            signedTubeSectorPrescribed (signs 0) (signs 1) α β ↔ (H x : E) ∈ S := by
  classical
  let D := (F 0 ∪ F 1) ∪ (Q false ∪ Q true)
  let complement := S \ (D \ rim)
  obtain ⟨p, hp, hpf, hpe⟩ := exists_signed_sector_prescribed_map
    signs α β hαβ F Q Z f e hf he hinter hdisj z haxis hz hcontact hkeep
  obtain ⟨hSource, hOuter, hPrescribed, hSourceMeet⟩ :=
    signedTubeSector_boundary_disks (signs 0) (signs 1) α β hαβ
  have hComplement : IsFinitePLBallPair P2 complement rim :=
    hBall.boundary_disk_complement (by simp) hDisk hSub hOut
  have hTargetUnion : complement ∪ D = S := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hSub hx
    · intro hx
      by_cases hd : x ∈ D
      · exact Or.inr hd
      · exact Or.inl ⟨hx, fun h => hd h.1⟩
  have hTargetMeet : complement ∩ D = rim := by
    ext x
    constructor
    · rintro ⟨hxC, hxD⟩
      by_contra hr
      exact hxC.2 ⟨hxD, hr⟩
    · intro hx
      exact ⟨⟨hSub (hDisk.1 hx), fun h => h.2 hx⟩, hDisk.1 hx⟩
  have hrim (x : signedTubeSectorPrescribed (signs 0) (signs 1) α β) :
      (x : P2 × ℝ) ∈ signedTubeSectorRim (signs 0) (signs 1) α β ↔ (p x : E) ∈ rim :=
    finitePL_ball_boundary_iff hPrescribed hDisk p hp x
  obtain ⟨b, hb, hbkeep, _, _⟩ := hOuter.exists_union_homeomorph_of_boundary_piece
    hComplement hSourceMeet hTargetMeet p hp hrim
  have hTarget : IsFinitePLBallPair V3 N (complement ∪ D) := hTargetUnion.symm ▸ hBall
  obtain ⟨H, hH, hHb, hHboundary⟩ := hSource.exists_extension hTarget b hb
  have hHkeep (x : signedTubeSectorPrescribed (signs 0) (signs 1) α β) :
      (H ⟨x, hSource.1 (Or.inr x.property)⟩ : E) = p x :=
    (congrArg Subtype.val (hHb ⟨x, Or.inr x.property⟩)).trans
      (congrArg Subtype.val (hbkeep x))
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro i x
    exact (hHkeep ⟨x, Or.inl ⟨signedTubeRadius_subset_radialRim signs i x.property.1,
      x.property.2⟩⟩).trans (hpf i x)
  · intro j x
    exact (hHkeep ⟨(x, if j then β else α), Or.inr ⟨x.property,
      by cases j <;> simp⟩⟩).trans (hpe j x)
  · intro x
    simpa only [hTargetUnion] using hHboundary x

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcInteriorSectorMaps
section
set_option maxHeartbeats 1200000
/-!
# Interior sector volume maps with prescribed joint ends

Extend the actual four-piece boundary map into each original sector.
All sectors use the same half-face maps and the same two preselected
joint maps, with one end order and the literal original arc parameter.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_interior_sector_maps_of_joint_maps_of_axis_superset
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {Aaxis : Set E} (bArc : Icc (0 : ℝ) 1 ≃ₜ Aaxis) (hbArc : bArc.IsFinitePL)
    (hZAaxis : (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space ⊆ Aaxis) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      ∃ halfMap : ∀ i sign,
          ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        (∀ i sign, (halfMap i sign).IsFinitePL) ∧
        (∀ i sign (t : Icc (α : ℝ) (β : ℝ)),
          (halfMap i sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            bArc ⟨t, hsub t.property⟩) ∧
        ∀ signs : Fin 2 → Bool,
          let sector := D.space ∩ {z | ∀ i : Fin 2,
            if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
          let boundary := {z | z ∈ sector ∧
            (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
          ∃ map : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ sector,
            map.IsFinitePL ∧
            (∀ i (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc (α : ℝ) (β : ℝ))),
              (map ⟨x, signedTubeRadius_subset_quarter signs i x.property.1, x.property.2⟩ : E) =
                halfMap i (signs i.rev) x) ∧
            (∀ j (x : signedTubeQuarter (signs 0) (signs 1)),
              (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
                by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                  aligned (index j) ⟨x, mem_iUnion.mpr
                    ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩) ∧
            (∀ t : Icc (α : ℝ) (β : ℝ),
              (map ⟨((0, 0), t), signedTubeRadius_subset_quarter signs 0
                (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
            ∀ x : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)),
              (x : P2 × ℝ) ∈
                (signedTubeOuterArc (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ∪
                  signedTubeSectorPrescribed (signs 0) (signs 1) α β ↔ (map x : E) ∈ boundary := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let Z := V.space ∩ (M arc).space
  let J := fun j => (K.barycentricDualBlock (s j)).space
  let c := fun (i : Fin 2) z => B v (g z) i.castSucc
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
  obtain ⟨α, β, hlt, hsub, axis, reverseEnds, haxisPL, haxisval, horder, hHalf⟩ :=
    exists_original_interior_half_face_maps_of_joint_maps_of_axis_superset hAC hAR S K H g hg hgPL M hMK
      reg fr arc sheet hreg hfr harc hsheet v (B v) (hB v).1 (hB v).2.1 (hB v).2.2.1
      (hB v).2.2.2 hregion hvFr s hs hcard hvs hdisj G hG eta hQ hcenter bArc hbArc hZAaxis
  let index := fun j : Bool => if reverseEnds then !j else j
  choose halfMap hHalfPL hAxis hEnd hAxisMem hOuterMem using hHalf
  have hAligned (j : Bool) : (aligned j).IsFinitePL :=
    signedTubeDiamondReflection_trans_isFinitePL (hG j) (eta j)
  have hAlignedQ (j : Bool) := signedDiamond_reflection_coordinate_quarters (J j) c (eta j) (G j) (hQ j)
  obtain ⟨hcoord, hAxisSet⟩ := original_vertex_block_coordinate_marks S K
    (fun z => (g z : X)) M hMK reg arc sheet hreg harc hsheet v (B v)
    (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  obtain ⟨hD, _, _⟩ := original_interior_vertex_region_eq hAC hAR K H g hg hgPL M hMK
    reg fr arc hreg hfr harc v (B v) (hB v).1 (hB v).2.1 hvFr
  have hJD (j : Bool) : J j ⊆ D.space := by
    rw [hD]
    exact space_subset_of_le (K.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr (hvs j)))
  refine ⟨α, β, hlt, hsub, reverseEnds, halfMap, hHalfPL, hAxis, ?_⟩
  intro signs
  let cuts := {z | ∀ i : Fin 2,
    if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  let faces := fun i => face i (signs i.rev)
  let quarters := fun j => J j ∩ cuts
  let boundary := {z | z ∈ D.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
  have hQuarter (j : Bool) : ∃ qmap : signedTubeQuarter (signs 0) (signs 1) ≃ₜ quarters j,
      qmap.IsFinitePL ∧ ∀ x : signedTubeQuarter (signs 0) (signs 1),
        (qmap x : E) = aligned j ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ := by
    apply exists_signed_diamond_quarter_restriction (aligned j) (hAligned j)
      (signs 0) (signs 1) inter_subset_left
    intro x
    simpa [aligned, signedCoordinateSector, signedCoordinateCut, signedTubeReindex, quarters,
      cuts, c, Fin.forall_fin_two] using hAlignedQ j (signs 0) (signs 1) x
  choose qmap hqmap hqval using hQuarter
  obtain ⟨rim, hDisk, hSub, hOut, hBall, _, hInter, _, hDisj⟩ :=
    exists_original_interior_sector_boundary_disk hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs hdisj signs
  have hUnion : quarters (index false) ∪ quarters (index true) = quarters false ∪ quarters true := by
    cases reverseEnds <;> simp [index, union_comm]
  have hDisk' : IsFinitePLBallPair P2 ((faces 0 ∪ faces 1) ∪
      (quarters (index false) ∪ quarters (index true))) rim := by
    rw [hUnion]
    exact hDisk
  have hSub' : (faces 0 ∪ faces 1) ∪ (quarters (index false) ∪ quarters (index true)) ⊆ boundary := by
    rw [hUnion]
    exact hSub
  have hOut' : (boundary \ ((faces 0 ∪ faces 1) ∪
      (quarters (index false) ∪ quarters (index true)))).Nonempty := by
    rw [hUnion]
    exact hOut
  have hd : Disjoint (quarters (index false)) (quarters (index true)) := by
    cases reverseEnds
    · exact hDisj
    · exact hDisj.symm
  have hA (x : ↥(signedTubeRadius 0 (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (x : P2 × ℝ).1 = (0, 0) ↔ (halfMap 0 (signs 1) x : E) ∈ Z := by
    simpa only [signedTubePrismAxis, mem_prod, mem_singleton_iff, x.property.2, and_true]
      using hAxisMem 0 (signs 1) x
  have hContact (j : Bool) (i : Fin 2) (x : signedTubeQuarter (signs 0) (signs 1)) :
      (qmap (index j) x : E) ∈ faces i ↔ (x : P2) ∈ signedTubeRadius i (signs i.rev) := by
    rw [hqval]
    let xd : signedTubeDiamond := ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩
    have hzJ := (aligned (index j) xd).property
    have hzD := hJD (index j) hzJ
    have hi : (aligned (index j) xd : E) ∈ faces i ↔
        (aligned (index j) xd : E) ∈ signedCoordinateFace (J (index j)) c (fun _ => true) i (signs i.rev) := by
      exact ⟨fun h => ⟨hzJ, (hcoord i _ hzD).mp h.2.1, h.2.2⟩,
        fun h => ⟨hzD, (hcoord i _ hzD).mpr h.2.1, h.2.2⟩⟩
    exact hi.trans (signedDiamond_coordinate_radius_iff (J (index j)) c
      (aligned (index j)) (hAlignedQ (index j)) i (signs i.rev) xd).symm
  have hKeep (i : Fin 2) (j : Bool) (x : signedTubeRadius i (signs i.rev)) :
      (halfMap i (signs i.rev) ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
        qmap (index j) ⟨x, signedTubeRadius_subset_quarter signs i x.property⟩ := by
    rw [hqval]
    exact hEnd i (signs i.rev) j x
  obtain ⟨map, hmap, hFace, hEndQuarter, hBoundary⟩ := exists_signed_sector_volume_map
    signs α β hlt faces (fun j => quarters (index j)) Z _ _ rim hBall hDisk' hSub' hOut'
      (fun i => halfMap i (signs i.rev)) (fun j => qmap (index j))
      (fun i => hHalfPL i (signs i.rev)) (fun j => hqmap (index j)) hInter hd
      (fun t => (bArc ⟨t, hsub t.property⟩ : E)) hA
      (fun i => hAxis i (signs i.rev)) hContact hKeep
  refine ⟨map, hmap, hFace, ?_, ?_, ?_⟩
  · intro j x
    exact (hEndQuarter j x).trans (hqval (index j) x)
  · intro t
    exact (hFace 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans (hAxis 0 (signs 1) t)
  · intro x
    simpa only [mem_setOf_eq, mem_inter_iff, and_assoc] using hBoundary x

open Classical in
theorem exists_original_interior_sector_maps_of_joint_maps
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      ∃ halfMap : ∀ i sign,
          ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        (∀ i sign, (halfMap i sign).IsFinitePL) ∧
        (∀ i sign (t : Icc (α : ℝ) (β : ℝ)),
          (halfMap i sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            bArc ⟨t, hsub t.property⟩) ∧
        ∀ signs : Fin 2 → Bool,
          let sector := D.space ∩ {z | ∀ i : Fin 2,
            if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
          let boundary := {z | z ∈ sector ∧
            (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
          ∃ map : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ sector,
            map.IsFinitePL ∧
            (∀ i (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc (α : ℝ) (β : ℝ))),
              (map ⟨x, signedTubeRadius_subset_quarter signs i x.property.1, x.property.2⟩ : E) =
                halfMap i (signs i.rev) x) ∧
            (∀ j (x : signedTubeQuarter (signs 0) (signs 1)),
              (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
                by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                  aligned (index j) ⟨x, mem_iUnion.mpr
                    ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩) ∧
            (∀ t : Icc (α : ℝ) (β : ℝ),
              (map ⟨((0, 0), t), signedTubeRadius_subset_quarter signs 0
                (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
            ∀ x : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)),
              (x : P2 × ℝ) ∈
                (signedTubeOuterArc (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ∪
                  signedTubeSectorPrescribed (signs 0) (signs 1) α β ↔ (map x : E) ∈ boundary := by
  exact exists_original_interior_sector_maps_of_joint_maps_of_axis_superset hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull
    reg fr arc sheet hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs hdisj
    G hG eta hQ hcenter bArc hbArc inter_subset_right

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedSectorBlockGluing
section
set_option maxHeartbeats 1200000
/-!
# Glue four actual sectors along their shared half-faces

The exact sector incidences and common face maps give both overlap
preimages and pointwise agreement. The four maps then paste over the
whole diamond prism without changing any sector or face value.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signed_sector_block_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (α β : ℝ) (sector : Bool → Bool → Set E) (face : Fin 2 → Bool → Set E)
    (axis target : Set E)
    (halfMap : ∀ i sign, ↥(signedTubeRadius i sign ×ˢ Icc α β) ≃ₜ face i sign)
    (map : ∀ eps delta, ↥(signedTubeQuarter eps delta ×ˢ Icc α β) ≃ₜ sector eps delta)
    (hmap : ∀ eps delta, (map eps delta).IsFinitePL)
    (hInter : ∀ eps delta,
      sector eps delta ∩ sector eps (!delta) = face 1 eps ∧
      sector eps delta ∩ sector (!eps) delta = face 0 delta ∧
      sector eps delta ∩ sector (!eps) (!delta) = axis)
    (hFaceMeet : ∀ eps delta, face 0 delta ∩ face 1 eps = axis)
    (hCover : (⋃ eps, ⋃ delta, sector eps delta) = target)
    (hkeep0 : ∀ eps delta (x : ↥(signedTubeRadius 0 delta ×ˢ Icc α β)),
      (map eps delta ⟨x, (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inl x.property.1)),
        x.property.2⟩ : E) = halfMap 0 delta x)
    (hkeep1 : ∀ eps delta (x : ↥(signedTubeRadius 1 eps ×ˢ Icc α β)),
      (map eps delta ⟨x, (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inr x.property.1)),
        x.property.2⟩ : E) = halfMap 1 eps x)
    (z : Icc α β → E)
    (haxis : ∀ eps delta (t : Icc α β),
      (map eps delta ⟨((0, 0), t), (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inl (left_mem_segment ℝ _ _))), t.property⟩ : E) = z t) :
    ∃ H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ target, H.IsFinitePL ∧
      (∀ eps delta (x : ↥(signedTubeQuarter eps delta ×ˢ Icc α β)),
        (H ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property.1⟩⟩,
          x.property.2⟩ : E) = map eps delta x) ∧
      ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc α β)),
        (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔ (H x : E) ∈ sector eps delta := by
  classical
  have hSrc0 (eps delta : Bool) : signedTubeRadius 0 delta ×ˢ Icc α β ⊆
      signedTubeQuarter eps delta ×ˢ Icc α β :=
    fun _ hx => ⟨(signedTube_quarter_ball eps delta).1 (Or.inr (Or.inl hx.1)), hx.2⟩
  have hSrc1 (eps delta : Bool) : signedTubeRadius 1 eps ×ˢ Icc α β ⊆
      signedTubeQuarter eps delta ×ˢ Icc α β :=
    fun _ hx => ⟨(signedTube_quarter_ball eps delta).1 (Or.inr (Or.inr hx.1)), hx.2⟩
  have hTgt0 (eps delta : Bool) : face 0 delta ⊆ sector eps delta := by
    rw [← (hInter eps delta).2.1]
    exact inter_subset_left
  have hTgt1 (eps delta : Bool) : face 1 eps ⊆ sector eps delta := by
    rw [← (hInter eps delta).1]
    exact inter_subset_left
  have hR0 (eps delta : Bool) (x : ↥(signedTubeQuarter eps delta ×ˢ Icc α β)) :
      (x : P2 × ℝ).1 ∈ signedTubeRadius 0 delta ↔ (map eps delta x : E) ∈ face 0 delta := by
    have h := (map eps delta).mem_subset_iff_of_extension (halfMap 0 delta)
      (hSrc0 eps delta) (hTgt0 eps delta) (fun y => Subtype.ext (hkeep0 eps delta y)) x
    simpa only [mem_prod, x.property.2, and_true] using h
  have hR1 (eps delta : Bool) (x : ↥(signedTubeQuarter eps delta ×ˢ Icc α β)) :
      (x : P2 × ℝ).1 ∈ signedTubeRadius 1 eps ↔ (map eps delta x : E) ∈ face 1 eps := by
    have h := (map eps delta).mem_subset_iff_of_extension (halfMap 1 eps)
      (hSrc1 eps delta) (hTgt1 eps delta) (fun y => Subtype.ext (hkeep1 eps delta y)) x
    simpa only [mem_prod, x.property.2, and_true] using h
  have hA (eps delta : Bool) (x : ↥(signedTubeQuarter eps delta ×ˢ Icc α β)) :
      (x : P2 × ℝ).1 = (0, 0) ↔ (map eps delta x : E) ∈ axis := by
    rw [← mem_singleton_iff, ← signedTube_cross_radius_inter eps delta, ← hFaceMeet eps delta]
    exact (hR0 eps delta x).and (hR1 eps delta x)
  have hoverlap (u w : Bool × Bool) (x : ↥(signedTubeQuarter u.1 u.2 ×ˢ Icc α β)) :
      (x : P2 × ℝ) ∈ signedTubeQuarter w.1 w.2 ×ˢ Icc α β ↔
        (map u.1 u.2 x : E) ∈ sector w.1 w.2 := by
    rcases u with ⟨eps, delta⟩
    rcases w with ⟨eps', delta'⟩
    dsimp only at x ⊢
    by_cases heps : eps = eps'
    · subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        exact iff_of_true x.property (map eps delta x).property
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hs : (x : P2 × ℝ).1 ∈ signedTubeQuarter eps (!delta) ↔
            (x : P2 × ℝ).1 ∈ signedTubeRadius 1 eps := by
          rw [← signedTube_quarter_inter_delta eps delta]
          simp only [mem_inter_iff, x.property.1, true_and]
        have ht : (map eps delta x : E) ∈ sector eps (!delta) ↔
            (map eps delta x : E) ∈ face 1 eps := by
          rw [← (hInter eps delta).1]
          simp only [mem_inter_iff, (map eps delta x).property, true_and]
        simpa only [mem_prod, x.property.2, and_true] using hs.trans ((hR1 eps delta x).trans ht.symm)
    · have hn : eps' = !eps := Bool.eq_not_of_ne (Ne.symm heps)
      subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        have hs : (x : P2 × ℝ).1 ∈ signedTubeQuarter (!eps) delta ↔
            (x : P2 × ℝ).1 ∈ signedTubeRadius 0 delta := by
          rw [← signedTube_quarter_inter_eps eps delta]
          simp only [mem_inter_iff, x.property.1, true_and]
        have ht : (map eps delta x : E) ∈ sector (!eps) delta ↔
            (map eps delta x : E) ∈ face 0 delta := by
          rw [← (hInter eps delta).2.1]
          simp only [mem_inter_iff, (map eps delta x).property, true_and]
        simpa only [mem_prod, x.property.2, and_true] using hs.trans ((hR0 eps delta x).trans ht.symm)
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hs : (x : P2 × ℝ).1 ∈ signedTubeQuarter (!eps) (!delta) ↔
            (x : P2 × ℝ).1 = (0, 0) := by
          rw [← mem_singleton_iff, ← signedTube_quarter_inter_opposite eps delta]
          simp only [mem_inter_iff, x.property.1, true_and]
        have ht : (map eps delta x : E) ∈ sector (!eps) (!delta) ↔
            (map eps delta x : E) ∈ axis := by
          rw [← (hInter eps delta).2.2]
          simp only [mem_inter_iff, (map eps delta x).property, true_and]
        simpa only [mem_prod, x.property.2, and_true] using hs.trans ((hA eps delta x).trans ht.symm)
  have hAxisVal (eps delta : Bool) (x : P2 × ℝ)
      (hx : x ∈ signedTubeQuarter eps delta ×ˢ Icc α β) (hz : x.1 = (0, 0)) :
      (map eps delta ⟨x, hx⟩ : E) = z ⟨x.2, hx.2⟩ := by
    have heq : (⟨x, hx⟩ : ↥(signedTubeQuarter eps delta ×ˢ Icc α β)) =
        ⟨((0, 0), x.2), (signedTube_quarter_ball eps delta).1
          (Or.inr (Or.inl (left_mem_segment ℝ _ _))), hx.2⟩ := Subtype.ext (Prod.ext hz rfl)
    rw [heq]
    exact haxis eps delta ⟨x.2, hx.2⟩
  have hagree (u w : Bool × Bool) (x : P2 × ℝ)
      (hx : x ∈ signedTubeQuarter u.1 u.2 ×ˢ Icc α β)
      (hy : x ∈ signedTubeQuarter w.1 w.2 ×ˢ Icc α β) :
      (map u.1 u.2 ⟨x, hx⟩ : E) = map w.1 w.2 ⟨x, hy⟩ := by
    rcases u with ⟨eps, delta⟩
    rcases w with ⟨eps', delta'⟩
    by_cases heps : eps = eps'
    · subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        rfl
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hr := (signedTube_quarter_inter_delta eps delta).subset ⟨hx.1, hy.1⟩
        exact (hkeep1 eps delta ⟨x, hr, hx.2⟩).trans (hkeep1 eps (!delta) ⟨x, hr, hx.2⟩).symm
    · have hn : eps' = !eps := Bool.eq_not_of_ne (Ne.symm heps)
      subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        have hr := (signedTube_quarter_inter_eps eps delta).subset ⟨hx.1, hy.1⟩
        exact (hkeep0 eps delta ⟨x, hr, hx.2⟩).trans (hkeep0 (!eps) delta ⟨x, hr, hx.2⟩).symm
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hz := (signedTube_quarter_inter_opposite eps delta).subset ⟨hx.1, hy.1⟩
        exact (hAxisVal eps delta x hx hz).trans (hAxisVal (!eps) (!delta) x hy hz).symm
  obtain ⟨G, hG, hGkeep⟩ := Homeomorph.exists_iUnion_finitePL
    (fun u : Bool × Bool => signedTubeQuarter u.1 u.2 ×ˢ Icc α β)
    (fun u : Bool × Bool => sector u.1 u.2)
    (fun u => map u.1 u.2) (fun u => hmap u.1 u.2) hoverlap hagree
  have hSource : (⋃ u : Bool × Bool, signedTubeQuarter u.1 u.2 ×ˢ Icc α β) =
      signedTubeDiamond ×ˢ Icc α β := by
    ext x
    simp only [signedTubeDiamond, mem_iUnion, mem_prod, Prod.exists]
    exact ⟨fun ⟨eps, delta, hx, ht⟩ => ⟨⟨eps, delta, hx⟩, ht⟩,
      fun ⟨⟨eps, delta, hx⟩, ht⟩ => ⟨eps, delta, hx, ht⟩⟩
  have hTarget : (⋃ u : Bool × Bool, sector u.1 u.2) = target := by
    calc
      (⋃ u : Bool × Bool, sector u.1 u.2) = ⋃ eps, ⋃ delta, sector eps delta := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = target := hCover
  let H := (Homeomorph.setCongr hSource.symm).trans (G.trans (Homeomorph.setCongr hTarget))
  have hH : H.IsFinitePL := hG.setCongr hSource hTarget
  have hKeep (eps delta : Bool) (x : ↥(signedTubeQuarter eps delta ×ˢ Icc α β)) :
      (H ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property.1⟩⟩, x.property.2⟩ : E) =
        map eps delta x := hGkeep (eps, delta) x
  refine ⟨H, hH, hKeep, ?_⟩
  intro eps delta x
  have hSourceSub : signedTubeQuarter eps delta ×ˢ Icc α β ⊆ signedTubeDiamond ×ˢ Icc α β :=
    fun _ hx => ⟨mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx.1⟩⟩, hx.2⟩
  have hTargetSub : sector eps delta ⊆ target :=
    fun _ hx => hCover.subset (mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩)
  have h := H.mem_subset_iff_of_extension (map eps delta) hSourceSub hTargetSub
    (fun y => Subtype.ext (hKeep eps delta y)) x
  simpa only [mem_prod, x.property.2, and_true] using h

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcInteriorBlockMap
section
set_option maxHeartbeats 1200000
/-!
# Whole interior tube blocks with the prescribed joint family

Glue the four sector volume maps along their common half-face maps and
axis. Both entire end diamonds remain the chosen joint maps, with the
explicit incident-chart reflections and one common original end order.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_interior_block_map_of_joint_maps_of_axis_superset
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {Aaxis : Set E} (bArc : Icc (0 : ℝ) 1 ≃ₜ Aaxis) (hbArc : bArc.IsFinitePL)
    (hZAaxis : (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space ⊆ Aaxis) :
    let D := (M reg).barycentricDualBlock {(v : E)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      ∃ (halfMap : ∀ i sign,
          ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign)
        (map : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space),
        map.IsFinitePL ∧ (∀ i sign, (halfMap i sign).IsFinitePL) ∧
        (∀ i sign (x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ))),
          (map ⟨x, signedTubeRadius_subset_diamond i sign x.property.1, x.property.2⟩ : E) =
            halfMap i sign x) ∧
        (∀ j (x : signedTubeDiamond),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) = aligned (index j) x) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0} := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let Z := V.space ∩ (M arc).space
  obtain ⟨α, β, hlt, hsub, reverseEnds, halfMap, hHalfPL, hHalfAxis, hSectors⟩ :=
    exists_original_interior_sector_maps_of_joint_maps_of_axis_superset hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs
      hdisj G hG eta hQ hcenter bArc hbArc hZAaxis
  let coords := fun (i : Fin 2) (z : E) => B v (g z) i.castSucc
  let sector := fun eps delta : Bool => D.space ∩ {z | ∀ i : Fin 2,
    if (![eps, delta] i) then 0 ≤ coords i z else coords i z ≤ 0}
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ coords i.rev z else coords i.rev z ≤ 0}
  obtain ⟨hSheet, hAxis⟩ := original_vertex_block_coordinate_marks S K (fun z => (g z : X))
    M hMK reg arc sheet hreg harc hsheet v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have hSector (eps delta : Bool) : sector eps delta =
      signedCoordinateSector D.space coords (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have hFace (i : Fin 2) (sign : Bool) : face i sign =
      signedCoordinateFace D.space coords (fun _ => true) i sign := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (hSheet i z hz.1).mp hz.2.1, hz.2.2⟩,
      fun hz => ⟨hz.1, (hSheet i z hz.1).mpr hz.2.1, hz.2.2⟩⟩
  have hAxisEq : {z | z ∈ D.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := hAxis
  have hInter (eps delta : Bool) :
      sector eps delta ∩ sector eps (!delta) = face 1 eps ∧
      sector eps delta ∩ sector (!eps) delta = face 0 delta ∧
      sector eps delta ∩ sector (!eps) (!delta) = Z := by
    have h := signedCoordinateSector_incidence D.space coords (fun _ => true) eps delta
    rw [hSector, hSector, hSector, hSector, hFace, hFace, ← hAxisEq]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hMeet (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [hFace, hFace, ← hAxisEq]
    exact (signedCoordinateSector_incidence D.space coords (fun _ => true) eps delta).2.2.2
  have hCover : (⋃ eps, ⋃ delta, sector eps delta) = D.space := by
    simp only [hSector]
    exact signedCoordinateSector_cover D.space coords (fun _ => true)
  choose maps hMaps hMapsFace hMapsEnd hMapsAxis hMapsBoundary using
    fun eps delta => hSectors ![eps, delta]
  have h0 (eps delta : Bool) (x : ↥(signedTubeRadius 0 delta ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩ : E) = halfMap 0 delta x :=
    hMapsFace eps delta 0 x
  have h1 (eps delta : Bool) (x : ↥(signedTubeRadius 1 eps ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩ : E) = halfMap 1 eps x :=
    hMapsFace eps delta 1 x
  obtain ⟨map, hmap, hkeep, hmem⟩ := exists_signed_sector_block_map α β sector face Z D.space
    halfMap maps hMaps hInter hMeet hCover h0 h1
      (fun t => (bArc ⟨t, hsub t.property⟩ : E)) hMapsAxis
  refine ⟨α, β, hlt, hsub, reverseEnds, halfMap, map, hmap, hHalfPL, ?_, ?_, ?_, hmem⟩
  · intro i sign x
    fin_cases i
    · exact (hkeep false sign ⟨x, (signedTube_quarter_ball false sign).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩).trans (h0 false sign x)
    · exact (hkeep sign false ⟨x, (signedTube_quarter_ball sign false).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩).trans (h1 sign false x)
  · intro j x
    obtain ⟨eps, heps⟩ := mem_iUnion.mp x.property
    obtain ⟨delta, hx⟩ := mem_iUnion.mp heps
    exact (hkeep eps delta ⟨(x, if j then (β : ℝ) else (α : ℝ)), hx,
      by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩).trans (hMapsEnd eps delta j ⟨x, hx⟩)
  · intro t
    exact (hkeep false false ⟨((0, 0), t), signedTube_center_mem, t.property⟩).trans
      (hMapsAxis false false t)

open Classical in
theorem exists_original_interior_block_map_of_joint_maps
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let D := (M reg).barycentricDualBlock {(v : E)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      ∃ (halfMap : ∀ i sign,
          ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign)
        (map : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space),
        map.IsFinitePL ∧ (∀ i sign, (halfMap i sign).IsFinitePL) ∧
        (∀ i sign (x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ))),
          (map ⟨x, signedTubeRadius_subset_diamond i sign x.property.1, x.property.2⟩ : E) =
            halfMap i sign x) ∧
        (∀ j (x : signedTubeDiamond),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) = aligned (index j) x) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0} := by
  exact exists_original_interior_block_map_of_joint_maps_of_axis_superset hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull
    reg fr arc sheet hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs hdisj
    G hG eta hQ hcenter bArc hbArc inter_subset_right

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointHalfFaceMaps
section
set_option maxHeartbeats 1200000
/-!
# Actual endpoint half-face maps from one joint and foot construction

Consume the original geometric producers once, retain their same diamond
maps and sign change, and extend the literal original arc parameter and
both prescribed end maps across each actual endpoint half-face.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_endpoint_half_face_maps
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let J := K.barycentricDualBlock s
    let Z := V.space ∩ (M arc).space
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign =>
      {z | z ∈ face i sign ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
    ∃ (p : (M arc).vertices) (jointMap : signedTubeDiamond ≃ₜ J.space)
      (eta : Fin 2 → Bool) (footMap : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space)),
      let alignedFoot := (signedTubeDiamondReflection eta).trans footMap
      let localSign := fun i sign => signedTubeReindex (eta i.rev) sign
      jointMap.IsFinitePL ∧ alignedFoot.IsFinitePL ∧
      (∀ eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔
          (jointMap x : E) ∈ {z | z ∈ J.space ∧
            (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
            if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}) ∧
      (∀ eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔
          (alignedFoot x : E) ∈ foot ![signedTubeReindex (eta 0) eps,
            signedTubeReindex (eta 1) delta]) ∧
      (∀ signs : Fin 2 → Bool,
        let localSigns := fun i => signedTubeReindex (eta i) (signs i)
        let faces := fun i => face i (localSigns i.rev)
        let quarters := fun j : Bool => if j then
          {z | z ∈ J.space ∧
            (if signs 0 then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
            if signs 1 then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
          else foot localSigns
        let prescribed := (faces 0 ∪ faces 1) ∪ (quarters false ∪ quarters true)
        let boundary := {z | z ∈ D.space ∧
          (∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc
            else B v (g z) i.castSucc ≤ 0) ∧
          (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
        faces 0 ∩ faces 1 = Z ∧ Disjoint (quarters false) (quarters true) ∧
        (∀ (j : Bool) i (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeQuarter (signs 0) (signs 1) →
          ((if j then (jointMap x : E) else (alignedFoot x : E)) ∈ faces i ↔
            (x : P2) ∈ signedTubeRadius i (signs i.rev))) ∧
        ∃ rim : Set E, IsFinitePLBallPair P2 prescribed rim ∧
          prescribed ⊆ boundary ∧ (boundary \ prescribed).Nonempty ∧
          IsFinitePLBallPair V3
            (D.space ∩ {z | ∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0}) boundary) ∧
      ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
        (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
        (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (reverseEnds : Bool),
        let index := fun j : Bool => if reverseEnds then !j else j
        axis.IsFinitePL ∧ (∀ t, (axis t : E) = (bArc ⟨t, hsub t.property⟩ : E)) ∧
        (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
          by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
            if index j then s.centroid ℝ id else (v : E)) ∧
        ∀ i sign, ∃ map : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i (localSign i sign),
          map.IsFinitePL ∧
          (∀ t : Icc (α : ℝ) (β : ℝ),
            (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
              bArc ⟨t, hsub t.property⟩) ∧
          (∀ j (x : signedTubeRadius i sign),
            (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
              by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                if index j then (jointMap ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E)
                else (alignedFoot ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E)) ∧
          (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
            (x : P2 × ℝ) ∈ signedTubePrismAxis α β ↔ (map x : E) ∈ Z) ∧
          ∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
            (x : P2 × ℝ) ∈ signedTubePrismOuter i sign α β ↔
              (map x : E) ∈ outer i (localSign i sign) := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let J := K.barycentricDualBlock s
  let m := s.centroid ℝ id
  let Z := V.space ∩ (M arc).space
  let footRadius := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let outer := fun i sign =>
    {z | z ∈ face i sign ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  obtain ⟨C0, theta, p, T, G, eta, bFoot, footMap, hC, hcv, hzero,
    htheta, hthetaInv, hlink, hmarks, hmiss, hJV, hJarc, hJlink, hvm, hZboundary,
    hZ, hfaces, hFootGeometry, hFootRegion, hEndGeometry, hG, hGquarters,
    hGradii, hGcenter, hGcorners, hFoot, hFootQuarter, hFootRadius, hFootEnds,
    hFootOuter, hAlignedFoot, hAlignedQuarter, hAlignedRadius, hSectors⟩ :=
    exists_original_endpoint_joint_boundary_disk hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard v hvs hregion hvFr
  let a := fun i sign => (T i sign).centroid ℝ id
  let jointRadius := fun i sign => segment ℝ m (a i sign)
  let localSign := fun (i : Fin 2) (sign : Bool) => signedTubeReindex (eta i.rev) sign
  let alignedFoot := (signedTubeDiamondReflection eta).trans footMap
  let center := fun j : Bool => if j then m else (v : E)
  let corner := fun (j : Bool) i sign => if j then a i sign else bFoot i (localSign i sign)
  let target := fun j : Bool => if j then J.space else V.space ∩ (M fr).space
  let rad := fun (j : Bool) i sign => if j then jointRadius i sign else footRadius i (localSign i sign)
  let maps : ∀ j, signedTubeDiamond ≃ₜ target j := fun j => by
    cases j
    · exact alignedFoot
    · exact G
  have hmaps (j : Bool) : (maps j).IsFinitePL := by
    cases j
    · exact hAlignedFoot
    · exact hG
  have hmapRad (j : Bool) (i : Fin 2) (sign : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeRadius i sign ↔ (maps j x : E) ∈ rad j i sign := by
    cases j
    · exact hAlignedRadius i sign x
    · exact hGradii i sign x
  have hmapCenter (j : Bool) : (maps j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) = center j := by
    cases j
    · have heq : signedTubeDiamondReflection eta
          ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ =
        ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ :=
          Subtype.ext (signedTubeReflection_zero eta)
      change (footMap (signedTubeDiamondReflection eta _) : E) = (v : E)
      rw [heq]
      exact (hFootEnds 0 false ⟨(0, 0), left_mem_segment ℝ _ _⟩).1.mpr rfl
    · exact hGcenter
  have hmapCorner (j : Bool) (i : Fin 2) (sign : Bool) :
      (maps j ⟨signedTubeCorner i sign,
        signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ : E) = corner j i sign := by
    cases j
    · have heq : signedTubeDiamondReflection eta
          ⟨signedTubeCorner i sign, signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ =
        ⟨signedTubeCorner i (localSign i sign),
          signedTubeRadius_subset_diamond i _ (right_mem_segment ℝ _ _)⟩ :=
            Subtype.ext (signedTubeReflection_corner eta i sign)
      change (footMap (signedTubeDiamondReflection eta _) : E) = bFoot i (localSign i sign)
      rw [heq]
      exact (hFootEnds i (localSign i sign)
        ⟨signedTubeCorner i (localSign i sign), right_mem_segment ℝ _ _⟩).2.mpr rfl
    · exact hGcorners i sign
  have hZ' : IsFinitePLBallPair ℝ Z {center false, center true} := by
    rw [hZboundary] at hZ
    exact hZ
  have hOuter (i : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (outer i (localSign i sign)) {center false, center true} := by
    have h := (hfaces i (localSign i sign)).2
    rw [hZboundary] at h
    exact h
  have hrad (j : Bool) (i : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (rad j i sign) {center j, corner j i sign} := by
    cases j
    · exact (hFootGeometry i (localSign i sign)).2.1
    · exact (hEndGeometry i sign).1
  have hRadOuter (j : Bool) (i : Fin 2) (sign : Bool) :
      rad j i sign ⊆ outer i (localSign i sign) := by
    cases j
    · exact (hEndGeometry i sign).2.2.1
    · exact (hEndGeometry i sign).2.1
  have hRadTarget (j : Bool) (i : Fin 2) (sign : Bool) : rad j i sign ⊆ target j := by
    cases j
    · exact fun _ hz => ⟨hz.1, hz.2.1⟩
    · exact (hEndGeometry i sign).2.2.2.2.2.2
  have hcorner (j : Bool) (i : Fin 2) (sign : Bool) : center j ≠ corner j i sign := by
    cases j
    · exact (hFootGeometry i (localSign i sign)).1.symm
    · exact (hEndGeometry i sign).2.2.2.2.2.1.symm
  obtain ⟨α, β, hlt, hsub, axis, reverseEnds, haxis, haxisval, horder, hHalfFaces⟩ :=
    exists_signed_endpoint_half_face_maps center corner target rad
      (fun i sign => face i (localSign i sign)) (fun i sign => outer i (localSign i sign))
      bArc hbArc hZ' inter_subset_right hvm
      (fun i sign => (hfaces i (localSign i sign)).1) hOuter
      (fun i sign => (hEndGeometry i sign).2.2.2.2.1) hrad hRadOuter hRadTarget hcorner
      (fun i sign => (hEndGeometry i sign).2.2.2.1) maps hmaps hmapRad hmapCenter hmapCorner
  refine ⟨p, G, eta, footMap, hG, hAlignedFoot, hGquarters, hAlignedQuarter, ?_,
    α, β, hlt, hsub, axis, reverseEnds, haxis, haxisval, horder, ?_⟩
  · intro signs
    obtain ⟨hdisk, _, hsub, hout, hball, _, hFF, hFC, hJC, hDisj⟩ := hSectors signs
    rw [union_assoc] at hdisk hsub hout
    refine ⟨hFF, hDisj.symm, ?_, _, hdisk, hsub, hout, hball⟩
    intro j i x hx
    cases j
    · have hvec : ![signedTubeReindex (eta 0) (signs 0),
          signedTubeReindex (eta 1) (signs 1)] =
        (fun i : Fin 2 => if eta i then signs i else !(signs i)) := by
          funext i
          fin_cases i <;> rfl
      have hxfoot := (hAlignedQuarter (signs 0) (signs 1) x).mp hx
      rw [hvec] at hxfoot
      have hface : (alignedFoot x : E) ∈ face i (localSign i (signs i.rev)) ↔
          (alignedFoot x : E) ∈ footRadius i (localSign i (signs i.rev)) := by
        exact ⟨fun hh => (hFC i).subset ⟨hxfoot, hh⟩,
          fun hh => ((hFC i).superset hh).2⟩
      exact hface.trans (hAlignedRadius i (signs i.rev) x).symm
    · have hxjoint := (hGquarters (signs 0) (signs 1) x).mp hx
      have hface : (G x : E) ∈ face i (localSign i (signs i.rev)) ↔
          (G x : E) ∈ jointRadius i (signs i.rev) := by
        exact ⟨fun hh => (hJC i).subset ⟨hxjoint, hh⟩,
          fun hh => ((hJC i).superset hh).2⟩
      exact hface.trans (hGradii i (signs i.rev) x).symm
  intro i sign
  obtain ⟨map, hmap, hAxisKeep, hEndKeep, hAxisMem, hOuterMem⟩ := hHalfFaces i sign
  refine ⟨map, hmap, hAxisKeep, ?_, hAxisMem, hOuterMem⟩
  intro j x
  cases reverseEnds <;> cases j <;> exact hEndKeep _ x

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointSectorMaps
section
set_option maxHeartbeats 1200000
/-!
# Actual endpoint-sector volume maps from the original tube geometry

Choose the half-face maps once, retaining the original arc parameter.
Every sector consumes those same maps and the same joint and reflected
foot maps, with one common order of its two ends.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_endpoint_sector_maps
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let J := K.barycentricDualBlock s
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    ∃ (p : (M arc).vertices) (jointMap : signedTubeDiamond ≃ₜ J.space)
      (eta : Fin 2 → Bool) (footMap : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space))
      (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let alignedFoot := (signedTubeDiamondReflection eta).trans footMap
      let index := fun j : Bool => if reverseEnds then !j else j
      let localSign := fun i sign => signedTubeReindex (eta i.rev) sign
      ∃ halfMap : ∀ i sign,
          ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i (localSign i sign),
        jointMap.IsFinitePL ∧ alignedFoot.IsFinitePL ∧
        (∀ i sign, (halfMap i sign).IsFinitePL) ∧
        (∀ i sign (t : Icc (α : ℝ) (β : ℝ)),
          (halfMap i sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            bArc ⟨t, hsub t.property⟩) ∧
        ∀ signs : Fin 2 → Bool,
          let localSigns := fun i => signedTubeReindex (eta i) (signs i)
          let sector := D.space ∩ {z | ∀ i : Fin 2,
            if localSigns i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
          let boundary := {z | z ∈ sector ∧
            (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
          ∃ map : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ sector,
            map.IsFinitePL ∧
            (∀ i (x : ↥(signedTubeRadius i (signs i.rev) ×ˢ Icc (α : ℝ) (β : ℝ))),
              (map ⟨x, signedTubeRadius_subset_quarter signs i x.property.1, x.property.2⟩ : E) =
                halfMap i (signs i.rev) x) ∧
            (∀ j (x : signedTubeQuarter (signs 0) (signs 1)),
              (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
                by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                if index j then
                  (jointMap ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E)
                else
                  (alignedFoot ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E)) ∧
            (∀ t : Icc (α : ℝ) (β : ℝ),
              (map ⟨((0, 0), t), signedTubeRadius_subset_quarter signs 0
                (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
            ∀ x : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)),
              (x : P2 × ℝ) ∈
                (signedTubeOuterArc (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ∪
                  signedTubeSectorPrescribed (signs 0) (signs 1) α β ↔ (map x : E) ∈ boundary := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let J := K.barycentricDualBlock s
  let Z := V.space ∩ (M arc).space
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  obtain ⟨p, jointMap, eta, footMap, hJoint, hFoot, hJointQuarter, hFootQuarter, hGeometry,
    α, β, hlt, hsub, axis, reverseEnds, _, _, _, hHalf⟩ :=
    exists_original_endpoint_half_face_maps hAC hAR hAF S K F hF H hH g hg hgPL M hMK
      hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard v hvs hregion hvFr bArc hbArc
  let alignedFoot := (signedTubeDiamondReflection eta).trans footMap
  let index := fun j : Bool => if reverseEnds then !j else j
  choose halfMap hHalfPL hAxis hEnd hAxisMem hOuterMem using hHalf
  refine ⟨p, jointMap, eta, footMap, α, β, hlt, hsub, reverseEnds,
    halfMap, hJoint, hFoot, hHalfPL, hAxis, ?_⟩
  intro signs
  let localSigns := fun i => signedTubeReindex (eta i) (signs i)
  let faces := fun i => face i (localSigns i.rev)
  let quarters := fun j : Bool => if j then
    {z | z ∈ J.space ∧
      (if signs 0 then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
      if signs 1 then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
    else {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if localSigns i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  have hQuarter (j : Bool) :
      ∃ qmap : signedTubeQuarter (signs 0) (signs 1) ≃ₜ quarters j,
        qmap.IsFinitePL ∧ ∀ x : signedTubeQuarter (signs 0) (signs 1),
          (qmap x : E) = if j then
            (jointMap ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E)
          else (alignedFoot ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E) := by
    cases j
    · have hvec : ![signedTubeReindex (eta 0) (signs 0),
          signedTubeReindex (eta 1) (signs 1)] = localSigns := by
        funext i
        fin_cases i <;> rfl
      have hm := hFootQuarter (signs 0) (signs 1)
      rw [hvec] at hm
      exact exists_signed_diamond_quarter_restriction alignedFoot hFoot (signs 0) (signs 1)
        (fun _ hx => ⟨hx.1, hx.2.1⟩) hm
    · exact exists_signed_diamond_quarter_restriction jointMap hJoint (signs 0) (signs 1)
        (fun _ hx => hx.1) (hJointQuarter (signs 0) (signs 1))
  choose qmap hqmap hqval using hQuarter
  obtain ⟨hInter, hDisj, hContact, rim, hDisk, hSub, hOut, hBall⟩ := hGeometry signs
  have hUnion : quarters (index false) ∪ quarters (index true) = quarters false ∪ quarters true := by
    cases reverseEnds <;> simp [index, union_comm]
  have hD : IsFinitePLBallPair P2 ((faces 0 ∪ faces 1) ∪
      (quarters (index false) ∪ quarters (index true))) rim := by
    rw [hUnion]
    exact hDisk
  have hS : (faces 0 ∪ faces 1) ∪ (quarters (index false) ∪ quarters (index true)) ⊆
      {z | z ∈ D.space ∧
        (∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0) ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
    rw [hUnion]
    exact hSub
  have hO : ({z | z ∈ D.space ∧
        (∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0) ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} \
      ((faces 0 ∪ faces 1) ∪ (quarters (index false) ∪ quarters (index true)))).Nonempty := by
    rw [hUnion]
    exact hOut
  have hd : Disjoint (quarters (index false)) (quarters (index true)) := by
    cases reverseEnds
    · exact hDisj
    · exact hDisj.symm
  have hA (x : ↥(signedTubeRadius 0 (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (x : P2 × ℝ).1 = (0, 0) ↔ (halfMap 0 (signs 1) x : E) ∈ Z := by
    simpa only [signedTubePrismAxis, mem_prod, mem_singleton_iff, x.property.2, and_true]
      using hAxisMem 0 (signs 1) x
  have hC (j : Bool) (i : Fin 2) (x : signedTubeQuarter (signs 0) (signs 1)) :
      (qmap (index j) x : E) ∈ faces i ↔ (x : P2) ∈ signedTubeRadius i (signs i.rev) := by
    rw [hqval]
    exact hContact (index j) i
      ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ x.property
  have hK (i : Fin 2) (j : Bool) (x : signedTubeRadius i (signs i.rev)) :
      (halfMap i (signs i.rev) ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
      qmap (index j) ⟨x, signedTubeRadius_subset_quarter signs i x.property⟩ := by
    rw [hqval]
    exact hEnd i (signs i.rev) j x
  obtain ⟨map, hmap, hFace, hEndQuarter, hBoundary⟩ := exists_signed_sector_volume_map
    signs α β hlt faces (fun j => quarters (index j)) Z _ _ rim hBall hD hS hO
      (fun i => halfMap i (signs i.rev)) (fun j => qmap (index j))
      (fun i => hHalfPL i (signs i.rev)) (fun j => hqmap (index j)) hInter hd
      (fun t => (bArc ⟨t, hsub t.property⟩ : E)) hA
      (fun i => hAxis i (signs i.rev)) hC hK
  refine ⟨map, hmap, hFace, ?_, ?_, ?_⟩
  · intro j x
    exact (hEndQuarter j x).trans (hqval (index j) x)
  · intro t
    exact (hFace 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans (hAxis 0 (signs 1) t)
  · intro x
    simpa only [mem_setOf_eq, mem_inter_iff, and_assoc] using hBoundary x

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointBlockMap
section
set_option maxHeartbeats 1200000
/-!
# The actual whole endpoint block map

The four sectors of the same original region block are glued using
their common half-face maps and original arc parameter. Both entire
end diamonds and every half-face retain their prescribed maps.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_endpoint_block_map
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let J := K.barycentricDualBlock s
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    ∃ (p : (M arc).vertices) (jointMap : signedTubeDiamond ≃ₜ J.space)
      (eta : Fin 2 → Bool) (footMap : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space))
      (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let alignedFoot := (signedTubeDiamondReflection eta).trans footMap
      let index := fun j : Bool => if reverseEnds then !j else j
      let localSign := fun i sign => signedTubeReindex (eta i.rev) sign
      ∃ (halfMap : ∀ i sign,
          ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i (localSign i sign))
        (map : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space),
        jointMap.IsFinitePL ∧ alignedFoot.IsFinitePL ∧ map.IsFinitePL ∧
        (∀ i sign, (halfMap i sign).IsFinitePL) ∧
        (∀ i sign (x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ))),
          (map ⟨x, signedTubeRadius_subset_diamond i sign x.property.1, x.property.2⟩ : E) =
            halfMap i sign x) ∧
        (∀ j (x : signedTubeDiamond),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
            if index j then (jointMap x : E) else (alignedFoot x : E)) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if signedTubeReindex (eta i) (![eps, delta] i) then
                0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0} := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let Z := V.space ∩ (M arc).space
  obtain ⟨p, jointMap, eta, footMap, α, β, hlt, hsub, reverseEnds, halfMap,
    hJoint, hFoot, hHalfPL, hHalfAxis, hSectors⟩ :=
    exists_original_endpoint_sector_maps hAC hAR hAF S K F hF H hH g hg hgPL M hMK
      hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard v hvs hregion hvFr bArc hbArc
  let coords := fun (i : Fin 2) (z : E) => B v (g z) i.castSucc
  let sector := fun eps delta : Bool => D.space ∩ {z | ∀ i : Fin 2,
    if signedTubeReindex (eta i) (![eps, delta] i) then
      0 ≤ coords i z else coords i z ≤ 0}
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if signedTubeReindex (eta i.rev) sign then 0 ≤ coords i.rev z else coords i.rev z ≤ 0}
  obtain ⟨hSheet, hAxis⟩ := original_vertex_block_coordinate_marks S K (fun z => (g z : X))
    M hMK reg arc sheet hreg harc hsheet v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have hSector (eps delta : Bool) : sector eps delta = signedCoordinateSector D.space coords eta eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have hFace (i : Fin 2) (sign : Bool) : face i sign = signedCoordinateFace D.space coords eta i sign := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (hSheet i z hz.1).mp hz.2.1, hz.2.2⟩,
      fun hz => ⟨hz.1, (hSheet i z hz.1).mpr hz.2.1, hz.2.2⟩⟩
  have hAxisEq : {z | z ∈ D.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := hAxis
  have hInter (eps delta : Bool) :
      sector eps delta ∩ sector eps (!delta) = face 1 eps ∧
      sector eps delta ∩ sector (!eps) delta = face 0 delta ∧
      sector eps delta ∩ sector (!eps) (!delta) = Z := by
    have h := signedCoordinateSector_incidence D.space coords eta eps delta
    rw [hSector, hSector, hSector, hSector, hFace, hFace, ← hAxisEq]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hMeet (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [hFace, hFace, ← hAxisEq]
    exact (signedCoordinateSector_incidence D.space coords eta eps delta).2.2.2
  have hCover : (⋃ eps, ⋃ delta, sector eps delta) = D.space := by
    simp only [hSector]
    exact signedCoordinateSector_cover D.space coords eta
  choose maps hMaps hMapsFace hMapsEnd hMapsAxis hMapsBoundary using
    fun eps delta => hSectors ![eps, delta]
  have h0 (eps delta : Bool) (x : ↥(signedTubeRadius 0 delta ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩ : E) = halfMap 0 delta x :=
    hMapsFace eps delta 0 x
  have h1 (eps delta : Bool) (x : ↥(signedTubeRadius 1 eps ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩ : E) = halfMap 1 eps x :=
    hMapsFace eps delta 1 x
  obtain ⟨map, hmap, hkeep, hmem⟩ := exists_signed_sector_block_map α β sector face Z D.space
    halfMap maps hMaps hInter hMeet hCover h0 h1
      (fun t => (bArc ⟨t, hsub t.property⟩ : E)) hMapsAxis
  refine ⟨p, jointMap, eta, footMap, α, β, hlt, hsub, reverseEnds,
    halfMap, map, hJoint, hFoot, hmap, hHalfPL, ?_, ?_, ?_, hmem⟩
  · intro i sign x
    fin_cases i
    · exact (hkeep false sign ⟨x, (signedTube_quarter_ball false sign).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩).trans (h0 false sign x)
    · exact (hkeep sign false ⟨x, (signedTube_quarter_ball sign false).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩).trans (h1 sign false x)
  · intro j x
    obtain ⟨eps, heps⟩ := mem_iUnion.mp x.property
    obtain ⟨delta, hx⟩ := mem_iUnion.mp heps
    exact (hkeep eps delta ⟨(x, if j then (β : ℝ) else (α : ℝ)), hx,
      by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩).trans (hMapsEnd eps delta j ⟨x, hx⟩)
  · intro t
    exact (hkeep false false ⟨((0, 0), t), signedTube_center_mem, t.property⟩).trans
      (hMapsAxis false false t)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedPrismReparametrization
section
set_option maxHeartbeats 1200000
/-!
# Reparametrizing the diamond factor of a tube block

A finite PL change of diamond coordinates acts on the whole prism with
the height unchanged. This replaces a previously constructed joint end
by a prescribed map while carrying the other end and the axis along.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

noncomputable def signedTubePrismReparametrization
    (d : signedTubeDiamond ≃ₜ signedTubeDiamond) (α β : ℝ) :
    ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ ↥(signedTubeDiamond ×ˢ Icc α β) :=
  (Homeomorph.Set.prod signedTubeDiamond (Icc α β)).trans
    ((d.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod signedTubeDiamond (Icc α β)).symm)

theorem signedTubePrismReparametrization_apply
    (d : signedTubeDiamond ≃ₜ signedTubeDiamond) (α β : ℝ)
    (x : ↥(signedTubeDiamond ×ˢ Icc α β)) :
    (signedTubePrismReparametrization d α β x : (ℝ × ℝ) × ℝ) =
      ((d ⟨(x : (ℝ × ℝ) × ℝ).1, x.property.1⟩ : ℝ × ℝ), (x : (ℝ × ℝ) × ℝ).2) := rfl

theorem signedTubePrismReparametrization_isFinitePL
    {d : signedTubeDiamond ≃ₜ signedTubeDiamond} (hd : d.IsFinitePL)
    {α β : ℝ} (hαβ : α < β) :
    (signedTubePrismReparametrization d α β).IsFinitePL := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := isFinitePLBallPair_Icc hαβ
  have hid : (Homeomorph.refl (Icc α β)).IsFinitePL :=
    ⟨id, ⟨K, hK, hKs, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ ℝ)⟩, fun _ => rfl⟩
  exact hd.prod hid

theorem signedTubePrismReparametrization_center
    (d : signedTubeDiamond ≃ₜ signedTubeDiamond) (α β : ℝ)
    (hzero : d ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ =
      ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩)
    (t : Icc α β) :
    signedTubePrismReparametrization d α β
      ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _), t.property⟩ =
      ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _), t.property⟩ := by
  apply Subtype.ext
  exact Prod.ext (congrArg Subtype.val hzero) rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcPrescribedEndpointBlock
section
set_option maxHeartbeats 1200000
/-!
# Endpoint blocks retaining the globally prescribed joint map

Reparametrize the diamond factor of the constructed endpoint block by
the prescribed joint map followed by the previous joint inverse. The
other end remains an actual foot map, while height and the original
arc parameter stay fixed. This consumes the once-per-edge joint family.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_endpoint_block_map_of_joint_map
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R)
    (G : signedTubeDiamond ≃ₜ (K.barycentricDualBlock s).space)
    (hG : G.IsFinitePL) (eta : Fin 2 → Bool)
    (hQ : ∀ eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G x : E) ∈ signedCoordinateSector (K.barycentricDualBlock s).space
          (fun i z => B v (g z) i.castSucc) eta eps delta)
    (hcenter : (G ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) = s.centroid ℝ id)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let aligned := (signedTubeDiamondReflection eta).trans G
    ∃ (foot : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space))
      (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      ∃ map : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space,
        foot.IsFinitePL ∧ map.IsFinitePL ∧
        (∀ j (x : signedTubeDiamond),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              if index j then (aligned x : E) else (foot x : E)) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0} := by
  classical
  dsimp only
  let D := (M reg).barycentricDualBlock {(v : E)}
  let J := (K.barycentricDualBlock s).space
  let aligned := (signedTubeDiamondReflection eta).trans G
  let zero : signedTubeDiamond := ⟨(0, 0),
    signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩
  have hAligned : aligned.IsFinitePL := signedTubeDiamondReflection_trans_isFinitePL hG eta
  have hAlignedCenter : (aligned zero : E) = s.centroid ℝ id := by
    have hz : signedTubeDiamondReflection eta zero = zero := Subtype.ext (signedTubeReflection_zero eta)
    change (G (signedTubeDiamondReflection eta zero) : E) = _
    rw [hz]
    exact hcenter
  obtain ⟨p, oldJoint, oldEta, oldFoot, α, β, hlt, hsub, reverseEnds,
    halfMap, oldMap, hOldJoint, hOldFoot, hOldMap, hHalf, hKeepHalf, hEnd, hAxis, hMem⟩ :=
    exists_original_endpoint_block_map hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull
      reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard v hvs hregion hvFr bArc hbArc
  let index := fun j : Bool => if reverseEnds then !j else j
  let oldAlignedFoot := (signedTubeDiamondReflection oldEta).trans oldFoot
  let jointEnd : Bool := !reverseEnds
  have hIndex : index jointEnd = true := by cases reverseEnds <;> rfl
  let jt : Icc (α : ℝ) (β : ℝ) := ⟨if jointEnd then (β : ℝ) else (α : ℝ),
    by cases jointEnd <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩
  have hJointEnd (x : signedTubeDiamond) :
      (oldMap ⟨(x, jt), x.property, jt.property⟩ : E) = oldJoint x := by
    have h := hEnd jointEnd x
    change _ = if index jointEnd then _ else _ at h
    simpa only [hIndex, ↓reduceIte] using h
  obtain ⟨_, _, _, _, _, _, _, hJarc, _⟩ := exists_original_signed_tube_joint_intervals
    hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB s hs hcard
  have hOldCenter : (oldJoint zero : E) = s.centroid ℝ id := by
    apply hJarc.subset
    refine ⟨(oldJoint zero).property, ?_⟩
    rw [← hJointEnd zero, hAxis jt]
    exact (bArc ⟨jt, hsub jt.property⟩).property
  let d : signedTubeDiamond ≃ₜ signedTubeDiamond := aligned.trans oldJoint.symm
  have hd : d.IsFinitePL := hAligned.trans hOldJoint.symm
  have hdValue (x : signedTubeDiamond) : oldJoint (d x) = aligned x := oldJoint.apply_symm_apply _
  have hdZero : d zero = zero := oldJoint.injective
    ((hdValue zero).trans (Subtype.ext (hAlignedCenter.trans hOldCenter.symm)))
  let foot := d.trans oldAlignedFoot
  let map := (signedTubePrismReparametrization d α β).trans oldMap
  have hmap : map.IsFinitePL := (signedTubePrismReparametrization_isFinitePL hd hlt).trans hOldMap
  have hfoot : foot.IsFinitePL := hd.trans hOldFoot
  have hValue (x : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (map x : E) = oldMap ⟨(d ⟨(x : P2 × ℝ).1, x.property.1⟩, (x : P2 × ℝ).2),
        (d _).property, x.property.2⟩ := rfl
  refine ⟨foot, α, β, hlt, hsub, reverseEnds, map, hfoot, hmap, ?_, ?_, ?_⟩
  · intro j x
    rw [hValue, hEnd]
    change (if index j then (oldJoint (d x) : E) else (oldAlignedFoot (d x) : E)) = _
    rw [hdValue]
    rfl
  · intro t
    have hp := signedTubePrismReparametrization_center d α β hdZero t
    change (oldMap (signedTubePrismReparametrization d α β _) : E) = _
    rw [hp]
    exact hAxis t
  · intro eps delta x
    let oldEps := signedTubeReindex (oldEta 0) eps
    let oldDelta := signedTubeReindex (oldEta 1) delta
    let cuts := {z | ∀ i : Fin 2,
      if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    have hCuts : {z | ∀ i : Fin 2,
        if signedTubeReindex (oldEta i) (![oldEps, oldDelta] i) then
          0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0} = cuts := by
      ext z
      simp [cuts, Fin.forall_fin_two, oldEps, oldDelta]
      intro _
      rfl
    have hOldMem (y : ↥(signedTubeDiamond ×ˢ Icc (α : ℝ) (β : ℝ))) :
        (y : P2 × ℝ).1 ∈ signedTubeQuarter oldEps oldDelta ↔ (oldMap y : E) ∈ D.space ∩ cuts := by
      have h := hMem oldEps oldDelta y
      rw [hCuts] at h
      exact h
    let xd : signedTubeDiamond := ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hNewD : (aligned xd : E) ∈ D.space := by
      rw [← hdValue, ← hJointEnd]
      exact (oldMap _).property
    have hAtJoint := hOldMem ⟨(d xd, jt), (d xd).property, jt.property⟩
    rw [hJointEnd, hdValue] at hAtJoint
    have hNewQuarter := signedDiamond_reflection_coordinate_quarters J
      (fun i z => B v (g z) i.castSucc) eta G hQ eps delta xd
    have hModel : (xd : P2) ∈ signedTubeQuarter eps delta ↔
        (d xd : P2) ∈ signedTubeQuarter oldEps oldDelta := by
      have hNew : (xd : P2) ∈ signedTubeQuarter eps delta ↔ (aligned xd : E) ∈ cuts := by
        constructor
        · intro hx
          have ht := hNewQuarter.mp hx
          intro i
          fin_cases i
          · exact ht.2.1
          · exact ht.2.2
        · intro hx
          exact hNewQuarter.mpr ⟨(aligned xd).property, hx 0, hx 1⟩
      have hOld : (d xd : P2) ∈ signedTubeQuarter oldEps oldDelta ↔ (aligned xd : E) ∈ cuts := by
        simpa only [mem_inter_iff, hNewD, true_and] using hAtJoint
      exact hNew.trans hOld.symm
    exact hModel.trans (hOldMem
      ⟨(d xd, (x : P2 × ℝ).2), (d xd).property, x.property.2⟩)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedPrismPreimages
section
set_option maxHeartbeats 1200000
/-!
# Exact axis and end fibers of constructed tube blocks

Prescribed whole end maps determine their entire preimages by
injectivity. Whole-quarter preimages similarly determine the common
axis, which will identify the block's original parameter interval.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem signed_prism_end_preimage
    {E : Type*} [TopologicalSpace E] {D J : Set E} {α β t : ℝ}
    (ht : t ∈ Icc α β)
    (H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ D) (G : signedTubeDiamond ≃ₜ J)
    (hkeep : ∀ x : signedTubeDiamond, (H ⟨(x, t), x.property, ht⟩ : E) = G x)
    (x : ↥(signedTubeDiamond ×ˢ Icc α β)) :
    (H x : E) ∈ J ↔ (x : P2 × ℝ).2 = t := by
  constructor
  · intro hx
    let y : signedTubeDiamond := G.symm ⟨H x, hx⟩
    have he : (H ⟨(y, t), y.property, ht⟩ : E) = H x :=
      (hkeep y).trans (congrArg Subtype.val (G.apply_symm_apply _))
    exact (congrArg (fun z : ↥(signedTubeDiamond ×ˢ Icc α β) => (z : P2 × ℝ).2)
      (H.injective (Subtype.ext he))).symm
  · intro hx
    let y : signedTubeDiamond := ⟨(x : P2 × ℝ).1, x.property.1⟩
    have he : x = ⟨(y, t), y.property, ht⟩ := Subtype.ext (Prod.ext rfl hx)
    rw [he, hkeep]
    exact (G y).property

theorem signed_prism_axis_preimage
    {E : Type*} [TopologicalSpace E] {D Z : Set E} {α β : ℝ}
    (H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ D) (Q : Bool → Bool → Set E)
    (hQ : ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc α β)),
      (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔ (H x : E) ∈ Q eps delta)
    (hAxis : Q false false ∩ Q true true = Z)
    (x : ↥(signedTubeDiamond ×ˢ Icc α β)) :
    (x : P2 × ℝ).1 = (0, 0) ↔ (H x : E) ∈ Z := by
  rw [← mem_singleton_iff, ← signedTube_quarter_inter_opposite false false]
  change ((x : P2 × ℝ).1 ∈ signedTubeQuarter false false ∧
    (x : P2 × ℝ).1 ∈ signedTubeQuarter true true) ↔ _
  rw [hQ, hQ]
  exact Set.ext_iff.mp hAxis (H x)

theorem signed_prism_coordinate_axis_preimage
    {E : Type*} [TopologicalSpace E] {D Z : Set E} {α β : ℝ}
    (H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ D) (c : Fin 2 → E → ℝ)
    (hQ : ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc α β)),
      (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
        (H x : E) ∈ D ∩ {z | ∀ i : Fin 2,
          if (![eps, delta] i) then 0 ≤ c i z else c i z ≤ 0})
    (hAxis : {z | z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0} = Z)
    (x : ↥(signedTubeDiamond ×ˢ Icc α β)) :
    (x : P2 × ℝ).1 = (0, 0) ↔ (H x : E) ∈ Z := by
  have hSector (eps delta : Bool) :
      D ∩ {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ c i z else c i z ≤ 0} =
        signedCoordinateSector D c (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  apply signed_prism_axis_preimage H
    (fun eps delta => signedCoordinateSector D c (fun _ => true) eps delta)
    (fun eps delta y => by rw [← hSector]; exact hQ eps delta y) ?_ x
  exact (signedCoordinateSector_incidence D c (fun _ => true) false false).2.2.1.trans hAxis

theorem signed_prism_coordinate_sheet_preimage
    {E : Type*} [TopologicalSpace E] {D : Set E} {α β : ℝ}
    (H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ D) (c : Fin 2 → E → ℝ)
    (hQ : ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc α β)),
      (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
        (H x : E) ∈ D ∩ {z | ∀ i : Fin 2,
          if (![eps, delta] i) then 0 ≤ c i z else c i z ≤ 0})
    (i : Fin 2) (x : ↥(signedTubeDiamond ×ˢ Icc α β)) :
    (x : P2 × ℝ).1 ∈ signedTubeSheet i ↔ c i (H x) = 0 := by
  have hSector (eps delta : Bool) :
      (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
        (H x : E) ∈ signedCoordinateSector D c (fun _ => true) eps delta := by
    refine (hQ eps delta x).trans ?_
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro k
      fin_cases k
      · exact h0
      · exact h1
  have hRadius (i : Fin 2) (sign : Bool) :
      (x : P2 × ℝ).1 ∈ signedTubeRadius i sign ↔
        (H x : E) ∈ signedCoordinateFace D c (fun _ => true) i sign := by
    fin_cases i
    · change (x : P2 × ℝ).1 ∈ signedTubeRadius 0 sign ↔ _
      rw [← signedTube_quarter_inter_eps false sign]
      change ((x : P2 × ℝ).1 ∈ signedTubeQuarter false sign ∧
        (x : P2 × ℝ).1 ∈ signedTubeQuarter (!false) sign) ↔ _
      rw [hSector, hSector]
      exact Set.ext_iff.mp (signedCoordinateSector_incidence D c (fun _ => true) false sign).2.1 (H x)
    · change (x : P2 × ℝ).1 ∈ signedTubeRadius 1 sign ↔ _
      rw [← signedTube_quarter_inter_delta sign false]
      change ((x : P2 × ℝ).1 ∈ signedTubeQuarter sign false ∧
        (x : P2 × ℝ).1 ∈ signedTubeQuarter sign (!false)) ↔ _
      rw [hSector, hSector]
      exact Set.ext_iff.mp (signedCoordinateSector_incidence D c (fun _ => true) sign false).1 (H x)
  change ((x : P2 × ℝ).1 ∈ signedTubeRadius i false ∨
    (x : P2 × ℝ).1 ∈ signedTubeRadius i true) ↔ _
  rw [hRadius, hRadius]
  constructor
  · rintro (hx | hx) <;> exact hx.2.1
  · intro hx
    rcases le_total (c i.rev (H x)) 0 with hneg | hpos
    · exact Or.inl ⟨(H x).property, hx, hneg⟩
    · exact Or.inr ⟨(H x).property, hx, hpos⟩

theorem signedTubeReflection_mem_sheet (eta : Fin 2 → Bool) (i : Fin 2) (x : P2) :
    signedTubeReflection eta x ∈ signedTubeSheet i ↔ x ∈ signedTubeSheet i := by
  have h := (signedTubeReflection_mem_radius eta i false x).or
    (signedTubeReflection_mem_radius eta i true x)
  change (_ ∈ signedTubeRadius i false ∨ _ ∈ signedTubeRadius i true) ↔
    (x ∈ signedTubeRadius i false ∨ x ∈ signedTubeRadius i true)
  cases he : eta i.rev
  · simpa only [he, signedTubeReindex, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, or_comm] using h
  · simpa only [he, signedTubeReindex, ↓reduceIte] using h

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.PrescribedPrismInterval
section
set_option maxHeartbeats 1200000
/-!
# Identifying a tube block's original parameter interval

An exact axis fiber and pointwise preservation of the original arc
identify the block interval with any already constructed restriction
of that same arc onto the same axis carrier.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem prescribed_prism_interval_eq
    {E : Type*} [TopologicalSpace E] {A D Z : Set E}
    (b : Icc (0 : ℝ) 1 ≃ₜ A) (hZD : Z ⊆ D)
    {α β γ δ : ℝ} (hαβ : α ≤ β) (hγδ : γ ≤ δ)
    (hsub : Icc α β ⊆ Icc (0 : ℝ) 1) (hcanonSub : Icc γ δ ⊆ Icc (0 : ℝ) 1)
    (H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ D)
    (haxis : ∀ x : ↥(signedTubeDiamond ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (H x : E) ∈ Z)
    (hkeep : ∀ t : Icc α β,
      (H ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : E) = b ⟨t, hsub t.property⟩)
    (canonical : Icc γ δ ≃ₜ Z)
    (hcanon : ∀ t : Icc γ δ, (canonical t : E) = b ⟨t, hcanonSub t.property⟩) :
    α = γ ∧ β = δ := by
  have hforward (t : Icc α β) : (t : ℝ) ∈ Icc γ δ := by
    let x : ↥(signedTubeDiamond ×ˢ Icc α β) := ⟨((0, 0), t),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _), t.property⟩
    have hz : (H x : E) ∈ Z := (haxis x).mp rfl
    let u : Icc γ δ := canonical.symm ⟨H x, hz⟩
    have hcu : (canonical u : E) = H x := congrArg Subtype.val (canonical.apply_symm_apply _)
    have he : (b ⟨t, hsub t.property⟩ : E) = b ⟨u, hcanonSub u.property⟩ :=
      (hkeep t).symm.trans (hcu.symm.trans (hcanon u))
    have htu : (t : ℝ) = u := congrArg Subtype.val (b.injective (Subtype.ext he))
    exact htu.symm ▸ u.property
  have hbackward (u : Icc γ δ) : (u : ℝ) ∈ Icc α β := by
    let x : ↥(signedTubeDiamond ×ˢ Icc α β) := H.symm ⟨canonical u, hZD (canonical u).property⟩
    have hx : (H x : E) = canonical u := congrArg Subtype.val (H.apply_symm_apply _)
    have hfirst : (x : P2 × ℝ).1 = (0, 0) := (haxis x).mpr (hx.symm ▸ (canonical u).property)
    let t : Icc α β := ⟨(x : P2 × ℝ).2, x.property.2⟩
    have hxeq : x = ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), t.property⟩ := Subtype.ext (Prod.ext hfirst rfl)
    have he : (b ⟨t, hsub t.property⟩ : E) = b ⟨u, hcanonSub u.property⟩ :=
      (hkeep t).symm.trans ((congrArg (fun p => (H p : E)) hxeq).symm.trans
        (hx.trans (hcanon u)))
    have htu : (t : ℝ) = u := congrArg Subtype.val (b.injective (Subtype.ext he))
    exact htu ▸ t.property
  exact ⟨le_antisymm (hbackward ⟨γ, le_rfl, hγδ⟩).1 (hforward ⟨α, le_rfl, hαβ⟩).1,
    le_antisymm (hforward ⟨β, hαβ, le_rfl⟩).2 (hbackward ⟨δ, hγδ, le_rfl⟩).2⟩

theorem prescribed_prism_end_time
    {E : Type*} [TopologicalSpace E] {A D J : Set E}
    (b : Icc (0 : ℝ) 1 ≃ₜ A) {α β : ℝ} (hαβ : α ≤ β)
    (hsub : Icc α β ⊆ Icc (0 : ℝ) 1)
    (H : ↥(signedTubeDiamond ×ˢ Icc α β) ≃ₜ D)
    (G : signedTubeDiamond ≃ₜ J) (j : Bool) (τ : Icc (0 : ℝ) 1)
    (hkeep : ∀ x : signedTubeDiamond,
      (H ⟨(x, if j then β else α), x.property, by cases j <;> simp [hαβ]⟩ : E) = G x)
    (hcenter : (G ⟨(0, 0), signedTubeRadius_subset_diamond 0 false
      (left_mem_segment ℝ _ _)⟩ : E) = b τ)
    (haxis : ∀ t : Icc α β,
      (H ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : E) = b ⟨t, hsub t.property⟩) :
    (if j then β else α) = (τ : ℝ) := by
  let t : Icc α β := ⟨if j then β else α, by cases j <;> simp [hαβ]⟩
  have he := (haxis t).symm.trans ((hkeep ⟨(0, 0),
    signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩).trans hcenter)
  exact congrArg Subtype.val (b.injective (Subtype.ext he))

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcCanonicalBlockMaps
section
set_option maxHeartbeats 1200000
/-!
# Constructed blocks at the original ordered arc times

The exact axis fiber identifies the interval chosen by the volume extension
with the prescribed original interval. The literal arc values then determine
the joint order, preserving the same supplied, already constructed joint maps.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1

section Original

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))

noncomputable local instance : DecidableEq E := Classical.decEq E

variable
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))

include hAC hAR hAF hF hH hg hgPL hMK hfull hreg hfr harc hsheet hB

open Classical in
theorem exists_original_canonical_interior_block_map_of_axis_superset
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {Aaxis : Set E} (bArc : I ≃ₜ Aaxis) (hbArc : bArc.IsFinitePL)
    (hZAaxis : (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space ⊆ Aaxis)
    (γ δ : I) (hγδ : γ < δ) (hsub : Icc (γ : ℝ) (δ : ℝ) ⊆ I)
    (axis : Icc (γ : ℝ) (δ : ℝ) ≃ₜ
      ↥((K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space))
    (haxis : ∀ t, (axis t : E) = bArc ⟨t, hsub t.property⟩)
    (htimes : ∀ j : Bool, (s j).centroid ℝ id = (bArc (if j then δ else γ) : E)) :
    ∃ map : ↥(signedTubeDiamond ×ˢ Icc (γ : ℝ) (δ : ℝ)) ≃ₜ
      ((M reg).barycentricDualBlock {(v : E)}).space,
      map.IsFinitePL ∧
      (∀ j (x : signedTubeDiamond),
        (map ⟨(x, if j then (δ : ℝ) else (γ : ℝ)), x.property,
          by cases j <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) =
            G j (signedTubeDiamondReflection (eta j) x)) ∧
      (∀ t : Icc (γ : ℝ) (δ : ℝ),
        (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
      ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (γ : ℝ) (δ : ℝ))),
        (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
          (map x : E) ∈ ((M reg).barycentricDualBlock {(v : E)}).space ∩
            {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0} := by
  classical
  obtain ⟨α, β, hlt, hsub', reverseEnds, halfMap, map, hmap, hhalf, hkeepHalf,
    hEnd, hAxis, hMem⟩ := exists_original_interior_block_map_of_joint_maps_of_axis_superset
      hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs hdisj G hG eta hQ hcenter bArc hbArc hZAaxis
  obtain ⟨_, hAxisEq⟩ := original_vertex_block_coordinate_marks S K (fun z => (g z : X))
    M hMK reg arc sheet hreg harc hsheet v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have hZD : (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space ⊆
      ((M reg).barycentricDualBlock {(v : E)}).space :=
    fun _ hz => (hAxisEq.symm.subset hz).1
  have hExact := signed_prism_coordinate_axis_preimage map
    (fun i z => B v (g z) i.castSucc) hMem hAxisEq
  obtain ⟨hα, hβ⟩ := prescribed_prism_interval_eq bArc hZD hlt.le hγδ.le
    hsub' hsub map hExact hAxis axis haxis
  have hα' : α = γ := Subtype.ext hα
  have hβ' : β = δ := Subtype.ext hβ
  subst α
  subst β
  cases reverseEnds with
  | false => exact ⟨map, hmap, hEnd, hAxis, hMem⟩
  | true =>
      let zero : signedTubeDiamond := ⟨(0, 0),
        signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩
      have hzero : signedTubeDiamondReflection (eta true) zero = zero :=
        Subtype.ext (signedTubeReflection_zero _)
      have hend := hEnd false zero
      change (map ⟨(zero, (γ : ℝ)), zero.property, by simpa using
        (show (γ : ℝ) ∈ Icc (γ : ℝ) (δ : ℝ) from ⟨le_rfl, hγδ.le⟩)⟩ : E) =
          G true (signedTubeDiamondReflection (eta true) zero) at hend
      rw [hzero, hcenter, htimes] at hend
      have he : (bArc γ : E) = bArc δ := (hAxis ⟨γ, le_rfl, hγδ.le⟩).symm.trans hend
      exact (hγδ.ne (bArc.injective (Subtype.ext he))).elim

open Classical in
theorem exists_original_canonical_interior_block_map
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    (bArc : I ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL)
    (γ δ : I) (hγδ : γ < δ) (hsub : Icc (γ : ℝ) (δ : ℝ) ⊆ I)
    (axis : Icc (γ : ℝ) (δ : ℝ) ≃ₜ
      ↥((K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space))
    (haxis : ∀ t, (axis t : E) = bArc ⟨t, hsub t.property⟩)
    (htimes : ∀ j : Bool, (s j).centroid ℝ id = (bArc (if j then δ else γ) : E)) :
    ∃ map : ↥(signedTubeDiamond ×ˢ Icc (γ : ℝ) (δ : ℝ)) ≃ₜ
      ((M reg).barycentricDualBlock {(v : E)}).space,
      map.IsFinitePL ∧
      (∀ j (x : signedTubeDiamond),
        (map ⟨(x, if j then (δ : ℝ) else (γ : ℝ)), x.property,
          by cases j <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) =
            G j (signedTubeDiamondReflection (eta j) x)) ∧
      (∀ t : Icc (γ : ℝ) (δ : ℝ),
        (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
      ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (γ : ℝ) (δ : ℝ))),
        (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
          (map x : E) ∈ ((M reg).barycentricDualBlock {(v : E)}).space ∩
            {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0} := by
  exact exists_original_canonical_interior_block_map_of_axis_superset
    hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
    hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs hdisj G hG eta hQ hcenter
    bArc hbArc inter_subset_right γ δ hγδ hsub axis haxis htimes

open Classical in
/-- Construct a vertex block from its actual local axis and ordered incident joints.
The whole marked curve need not allow a global interval parameter. -/
theorem exists_original_local_interior_block_map
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id) :
    let Z := (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space
    let D := ((M reg).barycentricDualBlock {(v : E)}).space
    ∃ (b : I ≃ₜ Z) (map : ↥(signedTubeDiamond ×ˢ I) ≃ₜ D),
      b.IsFinitePL ∧
      (b ⟨0, le_rfl, zero_le_one⟩ : E) = (s false).centroid ℝ id ∧
      (b ⟨1, zero_le_one, le_rfl⟩ : E) = (s true).centroid ℝ id ∧
      map.IsFinitePL ∧
      (∀ j (x : signedTubeDiamond),
        (map ⟨(x, if j then (1 : ℝ) else 0), x.property,
          by cases j <;> simp⟩ : E) = G j (signedTubeDiamondReflection (eta j) x)) ∧
      (∀ t : I,
        (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = b t) ∧
      (∀ eps delta (x : ↥(signedTubeDiamond ×ˢ I)),
        (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
          (map x : E) ∈ D ∩ {z | ∀ i : Fin 2,
            if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0}) ∧
      (∀ x : ↥(signedTubeDiamond ×ˢ I),
        (x : P2 × ℝ).1 = (0, 0) ↔ (map x : E) ∈ Z) ∧
      ∀ i (x : ↥(signedTubeDiamond ×ˢ I)),
        (x : P2 × ℝ).1 ∈ signedTubeSheet i ↔ (map x : E) ∈ (M (sheet i)).space := by
  classical
  obtain ⟨hZ, b, hb, hb0, hb1⟩ := exists_original_interior_axis_parameter
    hAC hAR S K H g hg hgPL M hMK reg fr arc sheet hreg hfr harc hsheet
    v (B v) (hB v).1 (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2 hregion
    s hs hcard hvs hdisj
  obtain ⟨map, hmap, hends, haxis, hquarters⟩ :=
    exists_original_canonical_interior_block_map_of_axis_superset
      hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB v hvFr hregion s hs hcard hvs hdisj G hG eta hQ hcenter
      b hb Subset.rfl ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
      zero_lt_one Subset.rfl b (fun _ => rfl) (by
        intro j
        cases j
        · exact hb0.symm
        · exact hb1.symm)
  obtain ⟨hSheet, hAxis⟩ := original_vertex_block_coordinate_marks S K
    (fun z => (g z : X)) M hMK reg arc sheet hreg harc hsheet v (B v)
    (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  refine ⟨b, map, hb, hb0, hb1, hmap, hends, haxis, hquarters, ?_, ?_⟩
  · exact signed_prism_coordinate_axis_preimage map
      (fun i z => B v (g z) i.castSucc) hquarters hAxis
  · intro i x
    exact (signed_prism_coordinate_sheet_preimage map
      (fun i z => B v (g z) i.castSucc) hquarters i x).trans
        (hSheet i (map x) (map x).property).symm

open Classical in
theorem exists_original_canonical_endpoint_block_map
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R)
    (G : signedTubeDiamond ≃ₜ (K.barycentricDualBlock s).space)
    (hG : G.IsFinitePL) (eta : Fin 2 → Bool)
    (hQ : ∀ eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G x : E) ∈ signedCoordinateSector (K.barycentricDualBlock s).space
          (fun i z => B v (g z) i.castSucc) eta eps delta)
    (hcenter : (G ⟨(0, 0), signedTubeRadius_subset_diamond 0 false
      (left_mem_segment ℝ _ _)⟩ : E) = s.centroid ℝ id)
    (bArc : I ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL)
    (γ δ : I) (hγδ : γ < δ) (hsub : Icc (γ : ℝ) (δ : ℝ) ⊆ I)
    (axis : Icc (γ : ℝ) (δ : ℝ) ≃ₜ
      ↥((K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space))
    (haxis : ∀ t, (axis t : E) = bArc ⟨t, hsub t.property⟩)
    (jointEnd : Bool)
    (htime : s.centroid ℝ id = (bArc (if jointEnd then δ else γ) : E)) :
    ∃ (foot : signedTubeDiamond ≃ₜ
        ↥((K.barycentricDualBlock {(v : E)}).space ∩ (M fr).space))
      (map : ↥(signedTubeDiamond ×ˢ Icc (γ : ℝ) (δ : ℝ)) ≃ₜ
        ((M reg).barycentricDualBlock {(v : E)}).space),
      foot.IsFinitePL ∧ map.IsFinitePL ∧
      (∀ j (x : signedTubeDiamond),
        (map ⟨(x, if j then (δ : ℝ) else (γ : ℝ)), x.property,
          by cases j <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) =
            if j = jointEnd then (G (signedTubeDiamondReflection eta x) : E) else foot x) ∧
      (∀ t : Icc (γ : ℝ) (δ : ℝ),
        (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc ⟨t, hsub t.property⟩) ∧
      ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (γ : ℝ) (δ : ℝ))),
        (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
          (map x : E) ∈ ((M reg).barycentricDualBlock {(v : E)}).space ∩
            {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0} := by
  classical
  obtain ⟨foot, α, β, hlt, hsub', reverseEnds, map, hfoot, hmap, hEnd, hAxis, hMem⟩ :=
    exists_original_endpoint_block_map_of_joint_map hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard v hvs hregion hvFr
      G hG eta hQ hcenter bArc hbArc
  obtain ⟨_, hAxisEq⟩ := original_vertex_block_coordinate_marks S K (fun z => (g z : X))
    M hMK reg arc sheet hreg harc hsheet v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have hZD : (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space ⊆
      ((M reg).barycentricDualBlock {(v : E)}).space :=
    fun _ hz => (hAxisEq.symm.subset hz).1
  have hExact := signed_prism_coordinate_axis_preimage map
    (fun i z => B v (g z) i.castSucc) hMem hAxisEq
  obtain ⟨hα, hβ⟩ := prescribed_prism_interval_eq bArc hZD hlt.le hγδ.le
    hsub' hsub map hExact hAxis axis haxis
  have hα' : α = γ := Subtype.ext hα
  have hβ' : β = δ := Subtype.ext hβ
  subst α
  subst β
  let aligned := (signedTubeDiamondReflection eta).trans G
  have hAlignedCenter : (aligned ⟨(0, 0), signedTubeRadius_subset_diamond 0 false
      (left_mem_segment ℝ _ _)⟩ : E) = bArc (if jointEnd then δ else γ) := by
    change (G (signedTubeDiamondReflection eta _) : E) = _
    have hz : signedTubeDiamondReflection eta ⟨(0, 0),
        signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ =
      ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ :=
        Subtype.ext (signedTubeReflection_zero eta)
    rw [hz, hcenter]
    exact htime
  have hJointEnd : ∀ x : signedTubeDiamond,
      (map ⟨(x, if !reverseEnds then (δ : ℝ) else (γ : ℝ)), x.property,
        by cases reverseEnds <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) = aligned x := by
    intro x
    have hh := hEnd (!reverseEnds) x
    cases reverseEnds <;> exact hh
  have hEndTime := prescribed_prism_end_time bArc hγδ.le hsub map aligned (!reverseEnds)
    (if jointEnd then δ else γ) hJointEnd hAlignedCenter hAxis
  have hJoint : (!reverseEnds) = jointEnd := by
    cases reverseEnds with
    | false =>
        cases jointEnd with
        | false => exact (hγδ.ne (Subtype.ext hEndTime.symm)).elim
        | true => rfl
    | true =>
        cases jointEnd with
        | false => rfl
        | true => exact (hγδ.ne (Subtype.ext hEndTime)).elim
  subst jointEnd
  refine ⟨foot, map, hfoot, hmap, ?_, hAxis, hMem⟩
  intro j x
  have hh := hEnd j x
  cases reverseEnds <;> cases j <;> exact hh

end Original

end PoincareMT.M76.Dehn
end
