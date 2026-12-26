import MyMathProject.TopologyPilot.HKSphere
import MyMathProject.TopologyPilot.HKDiskFibre

/-! Cutting a smaller concentric disk out of an embedded spanning disk.
The outer annulus stays inside a prescribed open set around its boundary. -/
noncomputable section
namespace HKCap
open Set Topology Metric HKDisk
abbrev I := unitInterval

def shrink (s : I) (p : disk) : disk :=
  ⟨(s:ℝ) • p.val, by
    constructor
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans p.property.1
    · simp [p.property.2]⟩

theorem continuous_shrink : Continuous (fun q : I × disk => shrink q.1 q.2) := by
  unfold shrink
  exact Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) _

theorem shrink_one (p : disk) : shrink 1 p = p := by ext; simp [shrink]

theorem shrink_inside {s : I} (hs : s < 1) (p : disk) : shrink s p ∉ rim := by
  intro h
  have he : ‖(s:ℝ) • p.val‖ = 1 := h.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1] at he
  exact (lt_of_le_of_lt (mul_le_of_le_one_right s.property.1 p.property.1)
    (show (s:ℝ) < 1 from hs)).ne he

theorem embed_shrink {s : I} (hs : 0 < s) : IsEmbedding (shrink s) := by
  have hz : (s:ℝ) ≠ 0 := ne_of_gt hs
  have h := (Homeomorph.smulOfNeZero (s:ℝ) hz (α:=E)).isEmbedding.comp
    (show IsEmbedding (Subtype.val : disk → E) from IsEmbedding.subtypeVal)
  exact IsEmbedding.of_comp (continuous_shrink.comp (continuous_const.prodMk continuous_id))
    continuous_subtype_val h

variable {M : Type} [TopologicalSpace M] {D : disk → M}

omit [TopologicalSpace M] in
theorem inner_avoids (inj : Function.Injective D) {s : I} (hs : s < 1) (p : disk) :
    D (shrink s p) ∉ D '' rim := by
  rintro ⟨z,hz,eq⟩
  exact shrink_inside hs p (inj eq ▸ hz)

def radial (s : I) (t : I) : I :=
  ⟨s.val + (1-s.val) * t.val, by
    have h := t.property
    have k := s.property
    constructor
    · exact add_nonneg k.1 (mul_nonneg (sub_nonneg.mpr k.2) h.1)
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr k.2) h.2]⟩

theorem radial_zero (s : I) : radial s 0 = s := by ext; simp [radial]
theorem radial_one (s : I) : radial s 1 = 1 := by ext; simp [radial]

theorem radial_cont (s : I) : Continuous (radial s) := by
  unfold radial
  fun_prop

theorem annulus {f : I × Circle → M} (hf : Continuous f) {S : Set M}
    (hs : IsOpen S) (he : ∀ z, f (1,z) ∈ S) :
    ∃ s : I, 0 < s ∧ s < 1 ∧ ∀ t z, f (radial s t,z) ∈ S := by
  have sub : ({1} : Set I) ×ˢ (univ : Set Circle) ⊆ f ⁻¹' S := by
    rintro ⟨u,z⟩ ⟨hu,_⟩
    change u = 1 at hu
    exact hu.symm ▸ he z
  obtain ⟨U,V,op,_,hu,hv,b⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hs.preimage hf) sub
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp op 1 (hu (mem_singleton _))
  obtain ⟨a,ha,hb'⟩ := exists_between (show max 0 (1-ε) < (1:ℝ) from
    max_lt zero_lt_one (by linarith))
  have a0 := (max_lt_iff.mp ha).1
  let s : I := ⟨a,a0.le,hb'.le⟩
  refine ⟨s,a0,hb',fun t z => b ⟨hb ?_,hv (mem_univ z)⟩⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_of_nonpos]
  · have h := mul_nonneg (sub_nonneg.mpr hb'.le) t.property.1
    change -(a + (1-a) * t.val - 1) < ε
    linarith [(max_lt_iff.mp ha).2]
  · exact sub_nonpos.mpr (radial s t).property.2

end HKCap