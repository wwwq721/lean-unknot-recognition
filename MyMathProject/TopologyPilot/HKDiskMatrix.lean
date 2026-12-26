import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Determinant

/-! An invertible linear map takes the standard circle to an ellipse.
    Transvections have a path from the identity. A diagonal path can start
    at a sign matrix because changing coordinate signs preserves the circle. -/

noncomputable section
namespace HKDisk

open Set Matrix WithLp

/-- Conjugation uses a fixed ambient homeomorphism, with no orientation
    assumption on that homeomorphism. -/
theorem Ambient.conj {K L : Set E} (h : Ambient K L) (e : E ≃ₜ E) :
    Ambient (e '' K) (e '' L) := by
  obtain ⟨F, c, d, a, b⟩ := h
  let G (t : unitInterval) := (e.symm.trans (F t)).trans e
  have k : Continuous (fun p : unitInterval × E => (p.1, e.symm p.2)) :=
    continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  refine ⟨G, e.continuous.comp (c.comp k), e.continuous.comp (d.comp k), ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    change e (F 0 (e.symm x)) = x
    simp [a]
  · rw [← b, image_image, image_image]
    apply image_congr
    intro x _
    change e (F 1 (e.symm (e x))) = e (F 1 x)
    rw [e.symm_apply_apply]

namespace Mat

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def act (A : M) (x : E) : E := toLp 2 (A *ᵥ x.ofLp)

theorem mul (A B : M) (x : E) : act (A * B) x = act A (act B x) := by
  simp [act, mulVec_mulVec]

@[simp] theorem one (x : E) : act 1 x = x := by
  simp [act]

theorem cont {A : unitInterval → M}
    (h : ∀ i j, Continuous (fun t => A t i j)) :
    Continuous (fun p : unitInterval × E => act (A p.1) p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  change Continuous (fun p : unitInterval × E => ∑ j, A p.1 i j * p.2 j)
  exact continuous_finsetSum _ fun j _ =>
    ((h i j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd)

/-- A witness includes the linear homeomorphism for use in products. -/
def Reached (A : M) : Prop :=
  ∃ e : E ≃ₜ E, (∀ x, e x = act A x) ∧ Ambient standard (e '' standard)

theorem prod {A B : M} (a : Reached A) (b : Reached B) : Reached (A * B) := by
  obtain ⟨e, he, ha⟩ := a
  obtain ⟨f, hf, hb⟩ := b
  refine ⟨f.trans e, fun x => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, he, hf, mul]
  · have g := ha.trans (hb.conj e)
    rw [image_image] at g
    exact g

theorem path (A B : unitInterval → M)
    (c : ∀ i j, Continuous (fun t => A t i j))
    (d : ∀ i j, Continuous (fun t => B t i j))
    (ba : ∀ t, B t * A t = 1) (ab : ∀ t, A t * B t = 1)
    (b0 : act (B 0) '' standard = standard) : Reached (A 1) := by
  let H (t : unitInterval) : E ≃ₜ E :=
    { toFun := act (A t)
      invFun := act (B t)
      left_inv := fun x => by rw [← mul, ba, one]
      right_inv := fun x => by rw [← mul, ab, one]
      continuous_toFun := (cont c).comp ((continuous_const (y := t)).prodMk continuous_id)
      continuous_invFun := (cont d).comp ((continuous_const (y := t)).prodMk continuous_id) }
  let F (t : unitInterval) := (H 0).symm.trans (H t)
  refine ⟨H 1, fun _ => rfl, F, ?_, ?_, ?_, ?_⟩
  · exact (cont c).comp (continuous_fst.prodMk ((H 0).symm.continuous.comp continuous_snd))
  · exact (H 0).continuous.comp (cont d)
  · apply Homeomorph.ext
    intro x
    exact (H 0).apply_symm_apply x
  · change (H 1 ∘ act (B 0)) '' standard = H 1 '' standard
    exact (show (H 1 ∘ act (B 0)) '' standard = H 1 '' (act (B 0) '' standard) by
      rw [image_image]; rfl).trans (by rw [b0])

theorem transvec (s : TransvectionStruct (Fin 3) ℝ) : Reached s.toMatrix := by
  let u (t : unitInterval) : TransvectionStruct (Fin 3) ℝ :=
    ⟨s.i, s.j, s.hij, (t : ℝ) * s.c⟩
  have h : (u 1).toMatrix = s.toMatrix := by simp [u, TransvectionStruct.toMatrix]
  rw [← h]
  refine path (fun t => (u t).toMatrix) (fun t => (u t).inv.toMatrix) ?_ ?_
    (fun t => (u t).inv_mul) (fun t => (u t).mul_inv) ?_
  · intro i j
    by_cases h : s.i = i ∧ s.j = j <;>
      simp only [u, TransvectionStruct.toMatrix, transvection, Matrix.add_apply,
        Matrix.single_apply, h, and_self, ↓reduceIte] <;> fun_prop
  · intro i j
    by_cases h : s.i = i ∧ s.j = j <;>
      simp only [u, TransvectionStruct.toMatrix, TransvectionStruct.inv, transvection,
        Matrix.add_apply, Matrix.single_apply, h, and_self, ↓reduceIte] <;> fun_prop
  · simp [u, TransvectionStruct.inv, TransvectionStruct.toMatrix]

theorem signs (D : Fin 3 → ℝ) (hd : ∀ i, D i = 1 ∨ D i = -1) :
    act (diagonal D) '' standard = standard := by
  have maps : MapsTo (act (diagonal D)) standard standard := by
    intro x hx
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ hx.1
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq x]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change ‖(diagonal D *ᵥ x.ofLp) i‖ ^ 2 = _
      rw [mulVec_diagonal]
      rcases hd i with h | h <;> simp [h]
    · change (diagonal D *ᵥ x.ofLp) 2 = 0
      rw [mulVec_diagonal, hx.2, mul_zero]
  refine Subset.antisymm maps.image_subset ?_
  intro x hx
  have inv : diagonal D * diagonal D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases hd i with h | h <;> simp [h]
  exact ⟨_, maps hx, by rw [← mul, inv, one]⟩

theorem diag (D : Fin 3 → ℝ) (hdet : (diagonal D).det ≠ 0) : Reached (diagonal D) := by
  have hn (i : Fin 3) : D i ≠ 0 := by
    intro hi
    apply hdet
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  let w (t : unitInterval) (i : Fin 3) : ℝ :=
    (if 0 < D i then 1 else -1) * (1 - (t : ℝ)) + (t : ℝ) * D i
  have c (i : Fin 3) : Continuous (fun t => w t i) := by
    unfold w
    exact (continuous_const.mul (continuous_const.sub continuous_subtype_val)).add
      (continuous_subtype_val.mul continuous_const)
  have nz (t : unitInterval) (i : Fin 3) : w t i ≠ 0 := by
    rcases t.property.1.eq_or_lt with ht | ht
    · unfold w
      by_cases h : 0 < D i <;> simp [← ht, h]
    · have h1 := sub_nonneg.mpr t.property.2
      unfold w
      rcases (hn i).lt_or_gt with h | h
      · rw [ite_eq_right (not_lt.mpr h.le)]
        exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h1)
          (mul_neg_of_pos_of_neg ht h)).ne
      · rw [ite_eq_left h, one_mul]
        exact (add_pos_of_nonneg_of_pos h1 (mul_pos ht h)).ne'
  have e : diagonal (w 1) = diagonal D := by simp [w]
  rw [← e]
  refine path (fun t => diagonal (w t)) (fun t => diagonal (fun i => (w t i)⁻¹))
    ?_ ?_ ?_ ?_ ?_
  · intro i j
    by_cases h : i = j
    · subst j
      simpa using c i
    · simp [h]
      exact continuous_const
  · intro i j
    by_cases h : i = j
    · subst j
      simpa using! (c i).inv₀ (fun t => nz t i)
    · simp [h]
      exact continuous_const
  · intro t
    simp [diagonal_mul_diagonal, nz]
  · intro t
    simp [diagonal_mul_diagonal, nz]
  · apply signs
    intro i
    by_cases h : 0 < D i <;> simp [w, h]

theorem linear (A : E ≃L[ℝ] E) : Ambient standard (A '' standard) := by
  let v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let T := LinearMap.toMatrix v v A.toLinearEquiv.toLinearMap
  have det : T.det ≠ 0 := (A.toLinearEquiv.isUnit_det v v).ne_zero
  have reach : Reached T :=
    diagonal_transvection_induction_of_det_ne_zero Reached T det diag transvec
      (fun _ _ _ _ a b => prod a b)
  obtain ⟨e, he, h⟩ := reach
  have eq : (e : E → E) = A := by
    funext x
    rw [he]
    change T.toEuclideanLin x = A x
    rw [toEuclideanLin_eq_toLin_orthonormal]
    change (Matrix.toLin v v (LinearMap.toMatrix v v A.toLinearEquiv.toLinearMap)) x = A x
    rw [Matrix.toLin_toMatrix]
    rfl
  rw [eq] at h
  exact h

end Mat
end HKDisk

