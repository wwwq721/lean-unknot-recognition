import MyMathProject.TopologyPilot.HKDiskCollar

/-! Any ambient isotopy on a compact surface extends over a two-sided
    product neighborhood. The time parameter fades continuously to zero
    toward either edge of the collar. -/

noncomputable section
namespace HKDisk.Motion

open Set Metric

variable {X : Type} [TopologicalSpace X] (m : Motion X) (a : ℝ) {d : ℝ}

def cutoff (hd : 0 < d) (s : ℝ) : unitInterval :=
  ⟨max ((d - dist s a) / d) 0, le_max_right _ _,
    max_le ((div_le_one hd).mpr (sub_le_self _ dist_nonneg)) zero_le_one⟩

theorem cutoff_cont (hd : 0 < d) : Continuous (cutoff a hd) :=
  ((continuous_const.sub (continuous_id.dist continuous_const)).div_const d
    |>.max continuous_const).subtype_mk _

theorem cutoff_here (hd : 0 < d) : cutoff a hd a = 1 := by
  apply Subtype.ext
  simp [cutoff, div_self hd.ne']

theorem cutoff_far (hd : 0 < d) {s : ℝ} (hs : d ≤ dist s a) : cutoff a hd s = 0 := by
  apply Subtype.ext
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hd.le)

theorem collar_cont (hd : 0 < d) :
    Continuous (fun p : unitInterval × X × ℝ =>
      (m.run (p.1 * cutoff a hd p.2.2) p.2.1, p.2.2)) := by
  exact (m.cont.comp ((continuous_fst.mul ((cutoff_cont a hd).comp
    continuous_snd.snd)).prodMk continuous_snd.fst)).prodMk continuous_snd.snd

def collar (hd : 0 < d) : Motion (X × ℝ) where
  run t :=
    { toFun x := (m.run (t * cutoff a hd x.2) x.1, x.2)
      invFun x := ((m.run (t * cutoff a hd x.2)).symm x.1, x.2)
      left_inv x := Prod.ext ((m.run _).symm_apply_apply _) rfl
      right_inv x := Prod.ext ((m.run _).apply_symm_apply _) rfl
      continuous_toFun := (m.collar_cont a hd).comp
        ((continuous_const (y := t)).prodMk continuous_id)
      continuous_invFun := (m.inverse.collar_cont a hd).comp
        ((continuous_const (y := t)).prodMk continuous_id) }
  cont := m.collar_cont a hd
  rev := m.inverse.collar_cont a hd
  start := by
    apply Homeomorph.ext
    intro x
    change (m.run (0 * cutoff a hd x.2) x.1, x.2) = x
    simp [m.start]

/-- No prescribed collar width is necessary: compactness gives a uniform
    width inside the coordinate domain. -/
theorem ambient_level [CompactSpace X] (e : OpenPartialHomeomorph (X × ℝ) E)
    (sub : ∀ x, (x, a) ∈ e.source) (K : Set X) :
    Ambient ((fun x => e (x, a)) '' K) ((fun x => e (x, a)) '' (m.run 1 '' K)) := by
  have h : univ ×ˢ ({a} : Set ℝ) ⊆ e.source := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    change s = a at hs
    subst s
    exact sub x
  obtain ⟨U, V, _, op, hU, hV, box⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton e.open_source h
  obtain ⟨d, hd, inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (hV (mem_singleton a)))
  let C : Set (X × ℝ) := univ ×ˢ closedBall a d
  have support : C ⊆ e.source := (prod_mono hU inc).trans box
  have fixed (t : unitInterval) (p : X × ℝ) (hp : p ∉ C) : (m.collar a hd).run t p = p := by
    have hs : d < dist p.2 a := by simpa [C, mem_closedBall] using hp
    change (m.run (t * cutoff a hd p.2) p.1, p.2) = p
    simp [cutoff_far a hd hs.le, m.start]
  let level (x : X) := (x, a)
  have hs : level '' K ⊆ e.source := by rintro _ ⟨x, _, rfl⟩; exact sub x
  have result := (m.collar a hd).ambient e
    (isCompact_univ.prod (isCompact_closedBall a d)) support fixed hs
  have im : (m.collar a hd).run 1 '' (level '' K) = level '' (m.run 1 '' K) := by
    rw [image_image, image_image]
    apply image_congr
    intro x _
    change (m.run (1 * cutoff a hd a) x, a) = (m.run 1 x, a)
    rw [cutoff_here, one_mul]
  rw [im, image_image, image_image] at result
  exact result

end HKDisk.Motion

