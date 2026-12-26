import MyMathProject.TopologyPilot.HKDiskSphereLift
import MyMathProject.TopologyPilot.HKDiskLine

/-!
# Extending a section across the point omitted by a Euclidean chart

A rank-one field constant outside a compact portion of a three-dimensional
chart admits a global section. On a surrounding two-sphere, the second
coordinate of the initial section gives a nonzero complex function. Extend
that function across the ball and divide it out before gluing.
-/

noncomputable section
namespace HKDisk.Line

open Set Topology Metric

variable {B : Type} [TopologicalSpace B] {v : B → W} {R : ℂ}

/-- Correct a section to a prescribed constant vector on a closed
    two-sphere, while remaining in the same line at every point. -/
theorem fix_boundary [NormalSpace B] {i : S₂ → B} (hi : IsClosedEmbedding i)
    (nr : R ≠ 0) (bd : ∀ z, v (i z) = (0,R)) (s : C(B,W))
    (hs : ∀ x, s x ≠ 0 ∧ ∃ c : ℂ, s x = c • v x) :
    ∃ g : C(B,W), (∀ x, g x ≠ 0 ∧ ∃ c : ℂ, g x = c • v x) ∧
      ∀ z, g (i z) = (0,R) := by
  let f : C(S₂,ℂ) := ⟨fun z => (s (i z)).2, (s.continuous.comp hi.continuous).snd⟩
  have first (z : S₂) : (s (i z)).1 = 0 := by
    obtain ⟨c,hc⟩ := (hs (i z)).2
    simp [hc,bd]
  have nz (z : S₂) : f z ≠ 0 := fun h => (hs (i z)).1 (Prod.ext (first z) h)
  obtain ⟨m,hm,hmf⟩ := extend_sphere hi f nz
  let g : C(B,W) := ⟨fun x => (R / m x) • s x,
    (continuous_const.div₀ m.continuous hm).smul s.continuous⟩
  refine ⟨g, fun x => ?_, fun z => ?_⟩
  · obtain ⟨h,c,hc⟩ := hs x
    refine ⟨smul_ne_zero (div_ne_zero nr (hm x)) h, (R / m x) * c, ?_⟩
    change (R / m x) • s x = _
    rw [hc,smul_smul]
  · apply Prod.ext
    · change (R / m (i z)) * (s (i z)).1 = 0
      rw [first, mul_zero]
    · change (R / m (i z)) * f z = R
      rw [hmf, div_mul_cancel₀ _ (nz z)]

/-- Paste a section on a closed ball with a constant section outside.
    The common boundary is parameterized by an embedded two-sphere. -/
theorem paste_section {K U : Set B} [NormalSpace K] (ck : IsClosed K) (ou : IsOpen U)
    (uk : U ⊆ K) {i : S₂ → K} (hi : IsClosedEmbedding i)
    (bd : ∀ x : K, x ∈ range i ↔ (x : B) ∉ U)
    (nr : R ≠ 0) (outside : ∀ y ∉ U, v y = (0,R)) (s : C(K,W))
    (hs : ∀ x, s x ≠ 0 ∧ ∃ c : ℂ, s x = c • v x) :
    ∃ g : C(B,W), ∀ x, g x ≠ 0 ∧ ∃ c : ℂ, g x = c • v x := by
  classical
  obtain ⟨t,ht,edge⟩ := fix_boundary (v := fun x : K => v x) hi nr
    (fun z => outside _ ((bd _).mp (mem_range_self z))) s hs
  let g (x : B) := if h : x ∈ K then t ⟨x,h⟩ else (0,R)
  have inside (x : K) : g x = t x := by simp [g, x.property]
  have out (x : B) (hx : x ∉ U) : g x = (0,R) := by
    by_cases h : x ∈ K
    · let y : K := ⟨x,h⟩
      obtain ⟨z,hz⟩ := (bd y).mpr hx
      exact (inside y).trans ((congrArg t hz.symm).trans (edge z))
    · simp [g,h]
  have cg : Continuous g := by
    have cover : K ∪ Uᶜ = univ := eq_univ_of_forall fun x => or_iff_not_imp_left.mpr
      (fun h => fun hu => h (uk hu))
    rw [← continuousOn_univ, ← cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ck ou.isClosed_compl
    · exact continuousOn_iff_continuous_domRestrict.mpr
        (t.continuous.congr fun x => (inside x).symm)
    · exact continuousOn_const.congr fun x hx => out x hx
  refine ⟨⟨g,cg⟩, fun x => ?_⟩
  change g x ≠ 0 ∧ ∃ c : ℂ, g x = c • v x
  by_cases hx : x ∈ K
  · rw [show g x = t ⟨x,hx⟩ from inside ⟨x,hx⟩]
    exact ht ⟨x,hx⟩
  · have h : x ∉ U := fun hu => hx (uk hu)
    rw [out x h, outside x h]
    exact ⟨fun bad => nr (congrArg Prod.snd bad), 1, (one_smul ℂ _).symm⟩

end HKDisk.Line

