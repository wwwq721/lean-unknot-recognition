import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-!
# The Euler bound from two incidence maps

The vertex and face differences have orthogonal images. The first has
kernel at most one-dimensional, the second has zero kernel if there is
a boundary edge and the dual graph is connected. Sylvester's rank
inequality gives V - E + F ≤ 1 without assuming surface classification.
-/

noncomputable section
namespace HKRank
open Module

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
abbrev B := ZMod 2

theorem le_one (primal : (V → B) →ₗ[B] (E → B))
    (dual : (F → B) →ₗ[B] (E → B))
    (hp : ∀ c, primal c = 0 → ∀ u v, c u = c v)
    (hd : ∀ c, dual c = 0 → c = 0)
    (orthogonal : ∀ c d, (∑ e, dual d e * primal c e) = 0) :
    Fintype.card V + Fintype.card F ≤ Fintype.card E + 1 := by
  classical
  let A := LinearMap.toMatrix' primal
  let D := LinearMap.toMatrix' dual
  have orth : D.transpose * A = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      A, D, LinearMap.toMatrix'_apply]
    exact orthogonal _ _
  have h := Matrix.rank_mul_ge D.transpose A
  rw [orth, Matrix.rank_zero, zero_add, Matrix.rank_transpose] at h
  have eA : A.mulVecLin = primal := by
    apply LinearMap.ext
    intro c
    exact LinearMap.toMatrix'_mulVec primal c
  have eD : D.mulVecLin = dual := by
    apply LinearMap.ext
    intro c
    exact LinearMap.toMatrix'_mulVec dual c
  have hinj : Function.Injective dual := by
    intro v w he
    exact sub_eq_zero.mp (hd _ (by rw [map_sub, he,sub_self]))
  rw [Matrix.rank, Matrix.rank, eD, eA, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi] at h
  have ha := LinearMap.finrank_range_add_finrank_ker primal
  rw [Module.finrank_pi] at ha
  have hker : finrank B (LinearMap.ker primal) ≤ 1 := by
    cases isEmpty_or_nonempty V with
    | inl hv =>
      have hz : Fintype.card V = 0 := Fintype.card_eq_zero
      omega
    | inr hv =>
      let v := Classical.choice hv
      let ev : LinearMap.ker primal →ₗ[B] B :=
        (LinearMap.proj v).comp (LinearMap.ker primal).subtype
      have hi : Function.Injective ev := by
        intro c d eq
        apply Subtype.ext
        funext u
        exact (hp _ c.property u v).trans (eq.trans (hp _ d.property v u))
      simpa using LinearMap.finrank_le_finrank_of_injective hi
  omega

end HKRank
