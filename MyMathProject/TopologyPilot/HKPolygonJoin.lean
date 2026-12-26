import MyMathProject.TopologyPilot.HKPolygonFan

/-! # Joining two disks along a single marked side

The side used for the join is split in half. Its midpoint becomes the
common centre of two complementary circular sectors. All other sides are
mapped linearly in angular coordinates, so the result has the prescribed
numbering and parametrization even at the ends of the join.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology Triangle

private theorem mark_double (m b : ℝ) : mark (2 * m + 2) (2 * b) = mark (m + 1) b := by
  unfold mark
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem split_last {m : ℝ} (hm : 0 < m) :
    ∃ H : Disk ≃ₜ Triangle,
      (∀ b, 0 ≤ b → b ≤ m → (H (mark (m + 1) b)).val = (b / m, 1)) ∧
      (∀ r : unitInterval, H (mark (m + 1) (m + (1 - r) / 2)) = sector (1,r)) ∧
      (∀ r : unitInterval, H (mark (m + 1) (m + (1 + r) / 2)) = sector (0,r)) := by
  obtain ⟨H,hb,hd,hv⟩ := chart_sides (by positivity : 0 < 2 * m) (2 * m)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro b hb0 hbm
    have h := hb (2 * b) (by positivity) (by linarith)
    rw [add_comm (2 * m + 2), mark_period (by positivity), mark_double,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  · intro r
    rw [← mark_double, show 2 * (m + (1 - r) / 2) = 2 * m + (1 - r) by ring, hd]
  · intro r
    rw [← mark_double, show 2 * (m + (1 + r) / 2) = 2 * m + 1 + r by ring, hv]

/-- The first m sides of the left disk and the first n of the right disk
survive. The final sides coincide in opposite directions. -/
structure Joined (m n : ℝ) (A B : Disk → Disk) : Prop where
  continuous_left : Continuous A
  continuous_right : Continuous B
  injective_left : Injective A
  injective_right : Injective B
  covers : ∀ z, (∃ x, A x = z) ∨ ∃ y, B y = z
  left_marks : ∀ b, 0 ≤ b → b ≤ m → A (mark (m+1) b) = mark (m+n) b
  right_marks : ∀ b, 0 ≤ b → b ≤ n → B (mark (n+1) b) = mark (m+n) (m+b)
  seam : ∀ t : unitInterval, A (mark (m+1) (m+t)) = B (mark (n+1) (n+(1-t)))
  cross : ∀ x y, A x = B y → ∃ t : unitInterval,
    x = mark (m+1) (m+t) ∧ y = mark (n+1) (n+(1-t))

theorem exists_join {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    ∃ A B, Joined m n A B := by
  let c := m / (m + n)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := (div_lt_one (by positivity : 0 < m + n)).mpr (by linarith)
  obtain ⟨L, lb, ld, lv⟩ := split_last hm
  obtain ⟨R, rb, rd, rv⟩ := split_last hn
  obtain ⟨A, ca, ha⟩ := make_fan 0 c
  obtain ⟨B, cb, hb⟩ := make_fan c (1-c)
  have ia := ha.injective le_rfl hc hc' (by linarith)
  have ib := hb.injective hc.le (by linarith) (by linarith) (by linarith)
  refine ⟨A ∘ L, B ∘ R, ca.comp L.continuous, cb.comp R.continuous,
    ia.comp L.injective, ib.comp R.injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases fans_cover hc hc' ha hb z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨L.symm x, by simp⟩
    · exact Or.inr ⟨R.symm y, by simp⟩
  · intro b h0 hbm
    let u : unitInterval := ⟨b / m, div_nonneg h0 hm.le, (div_le_one hm).mpr hbm⟩
    have hL : L (mark (m + 1) b) = sector (u,1) := by
      apply Subtype.ext
      rw [lb b h0 hbm]
      simp [sector,u]
    rw [comp_apply, hL, ha, mark, zero_add]
    congr 1
    change m / (m + n) * (b / m) = _
    field_simp
  · intro b h0 hbn
    let u : unitInterval := ⟨b / n, div_nonneg h0 hn.le, (div_le_one hn).mpr hbn⟩
    have hR : R (mark (n + 1) b) = sector (u,1) := by
      apply Subtype.ext
      rw [rb b h0 hbn]
      simp [sector,u]
    rw [comp_apply, hR, hb, mark]
    congr 1
    change m / (m + n) + (1 - m / (m + n)) * (b / n) = _
    field_simp
    ring
  · intro t
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · let r : unitInterval := ⟨1 - 2 * t, by constructor <;> linarith [t.2.1]⟩
      have ht : (t : ℝ) = (1 - r) / 2 := by dsimp [r]; ring
      have ht' : 1 - (t : ℝ) = (1 + r) / 2 := by dsimp [r]; ring
      rw [comp_apply, comp_apply, ht', ht, ld, rv, fans_inner ha hb]
    · let r : unitInterval := ⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩
      have ht : (t : ℝ) = (1 + r) / 2 := by dsimp [r]; ring
      have ht' : 1 - (t : ℝ) = (1 - r) / 2 := by dsimp [r]; ring
      rw [comp_apply, comp_apply, ht', ht, lv, rd, fans_outer ha hb]
  · intro x y h
    obtain ⟨r, ⟨hx,hy⟩ | ⟨hx,hy⟩⟩ := fans_cross hc hc' ha hb (x := L x) (y := R y) h
    · let t : unitInterval := ⟨(1 - r) / 2, by constructor <;> linarith [r.2.1, r.2.2]⟩
      have ht : 1 - (t : ℝ) = (1 + r) / 2 := by dsimp [t]; ring
      exact ⟨t, L.injective (hx.trans (ld r).symm),
        R.injective (by rw [hy, ht, rv])⟩
    · let t : unitInterval := ⟨(1 + r) / 2, by constructor <;> linarith [r.2.1, r.2.2]⟩
      have ht : 1 - (t : ℝ) = (1 - r) / 2 := by dsimp [t]; ring
      exact ⟨t, L.injective (hx.trans (lv r).symm),
        R.injective (by rw [hy, ht, rd])⟩

end HKPolygon
