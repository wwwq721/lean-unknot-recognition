import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# A nonvanishing section by continuation along a contraction

Work with complex lines in two dimensions. The chosen vector on each
line need not be continuous. Only the rank-one operator has to vary
continuously. On a compact family the existence of a nonvanishing
section is locally constant along the homotopy parameter.
-/

noncomputable section
namespace HKDisk.Line

open Set Topology Filter ComplexConjugate

abbrev W := ℂ × ℂ

/-- Rank-one Hermitian operator. Normalization is unnecessary. -/
def collapse (a q : W) : W := (conj a.1 * q.1 + conj a.2 * q.2) • a

theorem continuous_collapse : Continuous (fun p : W × W => collapse p.1 p.2) := by
  unfold collapse
  fun_prop

theorem collapse_smul (a q : W) (c : ℂ) :
    collapse a (c • q) = c • collapse a q := by
  unfold collapse
  rw [smul_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 1
  ring

theorem collapse_self {a : W} (h : a ≠ 0) : collapse a a ≠ 0 := by
  apply smul_ne_zero _ h
  have pos : 0 < ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 := by
    by_cases p : a.1 = 0
    · have q : a.2 ≠ 0 := fun q => h (Prod.ext p q)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr q) _)
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr p) _) (sq_nonneg _)
  rw [Complex.conj_mul', Complex.conj_mul']
  simpa only [Complex.ofReal_add, Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr pos.ne'

/-- There is a vector that survives projection onto both successive lines. -/
def Step (a b : W) : Prop := ∃ z : W, collapse b (collapse a z) ≠ 0

theorem Step.refl {a : W} (h : a ≠ 0) : Step a a := by
  refine ⟨a, ?_⟩
  have c : conj a.1 * a.1 + conj a.2 * a.2 ≠ 0 :=
    fun hc => collapse_self h (by rw [collapse, hc, zero_smul])
  change collapse a ((conj a.1 * a.1 + conj a.2 * a.2) • a) ≠ 0
  rw [collapse_smul]
  exact smul_ne_zero c (collapse_self h)

theorem Step.advance {a b q : W} (h : Step a b) (hq : collapse a q ≠ 0) :
    collapse b (collapse a q) ≠ 0 := by
  obtain ⟨z, hz⟩ := h
  have nb : collapse b a ≠ 0 := by
    intro hb
    change collapse b ((conj a.1 * z.1 + conj a.2 * z.2) • a) ≠ 0 at hz
    exact hz (by rw [collapse_smul, hb, smul_zero])
  have c : conj a.1 * q.1 + conj a.2 * q.2 ≠ 0 :=
    fun hc => hq (by rw [collapse, hc, zero_smul])
  change collapse b ((conj a.1 * q.1 + conj a.2 * q.2) • a) ≠ 0
  rw [collapse_smul]
  exact smul_ne_zero c nb

variable {B : Type} [TopologicalSpace B] {v : B → W}

theorem open_step (cont : Continuous (fun p : B × W => collapse (v p.1) p.2)) :
    IsOpen {p : B × B | Step (v p.1) (v p.2)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨z, hz⟩
  have c : Continuous (fun q : B × B => collapse (v q.2) (collapse (v q.1) z)) :=
    cont.comp (continuous_snd.prodMk (cont.comp (continuous_fst.prodMk continuous_const)))
  exact Filter.mem_of_superset ((isOpen_ne_fun c continuous_const).mem_nhds hz)
    fun _ h => ⟨z, h⟩

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- A compact family of lines can be trivialized whenever the underlying
    map contracts through the space over which the operators are defined. -/
theorem nonvanishing (cont : Continuous (fun p : B × W => collapse (v p.1) p.2))
    (nz : ∀ y, v y ≠ 0) (H : C(unitInterval × K,B)) (b : B) (const : ∀ x, H (0,x) = b) :
    ∃ s : C(K,W), ∀ x, s x ≠ 0 ∧ ∃ c : ℂ, s x = c • v (H (1,x)) := by
  let Good (t : unitInterval) := ∃ q : C(K,W), ∀ x, collapse (v (H (t,x))) (q x) ≠ 0
  have diag (t : unitInterval) (q : C(K,W)) :
      Continuous (fun x => collapse (v (H (t,x))) (q x)) :=
    cont.comp ((H.continuous.comp (continuous_const.prodMk continuous_id)).prodMk q.continuous)
  have move (s t : unitInterval) (step : ∀ x, Step (v (H (s,x))) (v (H (t,x)))) :
      Good s → Good t := by
    rintro ⟨q, hq⟩
    exact ⟨⟨_, diag s q⟩, fun x => (step x).advance (hq x)⟩
  have near (s : unitInterval) : ∀ᶠ t in 𝓝 s, Good s ↔ Good t := by
    let U := {p : unitInterval × K | Step (v (H (s,p.2))) (v (H p)) ∧
      Step (v (H p)) (v (H (s,p.2)))}
    have cs : Continuous (fun p : unitInterval × K => H (s,p.2)) :=
      H.continuous.comp (continuous_const.prodMk continuous_snd)
    have op : IsOpen U := ((open_step cont).preimage (cs.prodMk H.continuous)).inter
      ((open_step cont).preimage (H.continuous.prodMk cs))
    have inc : ({s} : Set unitInterval) ×ˢ (univ : Set K) ⊆ U := by
      rintro ⟨t,x⟩ ⟨ht, _⟩
      change t = s at ht
      subst t
      exact ⟨Step.refl (nz _), Step.refl (nz _)⟩
    obtain ⟨u, w, ou, _, hs, hw, box⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ op inc
    filter_upwards [ou.mem_nhds (hs (mem_singleton s))] with t ht
    have ok (x : K) : (t,x) ∈ U := box ⟨ht, hw (mem_univ x)⟩
    exact ⟨move s t (fun x => (ok x).1), move t s (fun x => (ok x).2)⟩
  have cl : IsClopen {t | Good t} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
    · intro s hs
      exact (near s).mono fun _ h => mt h.mpr hs
    · intro s hs
      exact (near s).mono fun _ h => h.mp hs
  have g0 : Good 0 := by
    refine ⟨ContinuousMap.const K (v b), fun x => ?_⟩
    rw [const]
    exact collapse_self (nz b)
  have g1 : Good 1 := by
    change (1 : unitInterval) ∈ {t | Good t}
    rw [cl.eq_univ ⟨0, g0⟩]
    exact mem_univ _
  obtain ⟨q, hq⟩ := g1
  exact ⟨⟨_, diag 1 q⟩, fun x => ⟨hq x, _, rfl⟩⟩

/-- On any compact subset of three-space, contract by scalar multiplication. -/
theorem nonvanishing_on {v : E → W}
    (cont : Continuous (fun p : E × W => collapse (v p.1) p.2))
    (nz : ∀ y, v y ≠ 0) {A : Set E} (compact : IsCompact A) :
    ∃ s : C(A,W), ∀ x, s x ≠ 0 ∧ ∃ c : ℂ, s x = c • v x := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp compact
  let H : C(unitInterval × A,E) := ⟨fun p => (p.1 : ℝ) • (p.2 : E), by fun_prop⟩
  simpa [H] using nonvanishing cont nz H 0 (by intro x; simp [H])

end HKDisk.Line

