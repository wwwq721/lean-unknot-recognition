import MyMathProject.TopologyPilot.HKBoundary
import MyMathProject.TopologyPilot.HKConnect
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Descent to a basic compressing-disk vector

The algebraic minimization here is independent of any topological
normalization theorem. It singles out exactly where one must exclude
a closed positive summand or a boundary-parallel disc in a least-weight
compression. See Lackenby, Algorithms in 3-manifold theory, 6.6–6.10.
-/
namespace HKDescent
open HKTile HKFinite HKSearch HKBoundary

variable {t : ℕ} {P : Triangulation t} {x y z : Vec t}

/-- The number of intersections with the *global* 1-skeleton. -/
def weight (P : Triangulation t) (x : Vec t) : ℕ := eval (vertexCoeff P) x

theorem weight_add (P : Triangulation t) (x y : Vec t) :
    weight P (x + y) = weight P x + weight P y := by
  simp [weight, eval, mul_add, Finset.sum_add_distrib]

theorem some_hit (h : x ≠ 0) : ∃ e : Edge t, 0 < eval (edgeCoeff e) x := by
  obtain ⟨⟨i,j⟩, hj⟩ := Function.ne_iff.mp h
  have hex : ∀ k : Fin 7, ∃ a b : Fin 4, a < b ∧ edgePiece k a b = 1 := by decide
  obtain ⟨a,b,ha,hb⟩ := hex j
  let e : Edge t := ⟨i,⟨⟨a,b⟩,ha⟩⟩
  refine ⟨e,lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun c => edgeCoeff e c * x c)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j)))⟩
  simpa only [edgeCoeff, e, ite_true, hb, one_mul] using Nat.pos_of_ne_zero hj

theorem weight_pos (h : Admissible P x) : 0 < weight P x := by
  obtain ⟨e,he⟩ := some_hit h.2.2
  obtain ⟨f,hf,heq⟩ := (edgeReps_transversal P e).exists
  rw [edge_weight_eq h.1 heq] at he
  rw [weight,eval_vertex]
  exact lt_of_lt_of_le he (Finset.single_le_sum (f := fun g => eval (edgeCoeff g) x)
    (fun _ _ => Nat.zero_le _) hf)

theorem diff_admissible (hx : Admissible P x) (hy : Admissible P y) (hl : y < x) :
    ∃ z, Admissible P z ∧ y + z = x := by
  obtain ⟨z,hz⟩ := exists_add_of_le hl.le
  subst x
  refine ⟨z,⟨(rows_iff P z).mp (solves.right ((rows_iff P y).mpr hy.1)
    ((rows_iff _ _).mpr hx.1)),compat_mono hx.2.1 le_add_self,?_⟩,rfl⟩
  exact fun h => hl.ne (by rw [h, add_zero])

theorem weight_lt (hx : Admissible P x) (hy : Admissible P y) (hl : y < x) :
    weight P y < weight P x := by
  obtain ⟨z,hz,rfl⟩ := diff_admissible hx hy hl
  rw [weight_add]
  exact Nat.lt_add_of_pos_right (weight_pos hz)

/-- A positive Euler characteristic forces a positive basic summand.
No component oracle or choice of an a priori search bound is required. -/
theorem positive_basic (hx : Admissible P x) (hp : 0 < cellEuler P x) :
    ∃ y ≤ x, Basic P y ∧ 0 < cellEuler P y := by
  obtain ⟨w, hw, ⟨had, hc⟩, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT
      (fun y => Admissible P y ∧ 0 < cellEuler P y) x ⟨hx,hp⟩
  refine ⟨w,hw,⟨had,?_⟩,hc⟩
  rintro ⟨u,v,hu,hv,rfl⟩
  have h := Admissible.euler_add hu hv had
  have : 0 < cellEuler P u ∨ 0 < cellEuler P v := by omega
  rcases this with h1 | h2
  · exact (lt_add_of_pos_right u (pos_of_ne_zero hv.2.2)).not_ge
      (hmin ⟨hu,h1⟩ le_self_add)
  · exact (lt_add_of_pos_left v (pos_of_ne_zero hu.2.2)).not_ge
      (hmin ⟨hv,h2⟩ le_add_self)

/-- Numerical description of a connected disc with nonzero boundary class.
The connectedness hypothesis is used only when giving this a topological meaning. -/
def DiscData (P : Triangulation t) (x : Vec t) : Prop :=
  0 < boundary P x ∧ cellEuler P x = 1 ∧ ¬ Coboundary P x

/-- Positive connected summands with no boundary include 2-spheres.
Boundary-parallel discs have a mod-two coboundary. -/
def Exceptional (P : Triangulation t) (x : Vec t) : Prop :=
  boundary P x = 0 ∨ Coboundary P x

/-- Local upper bound applicable to a connected surface with boundary. -/
def Bound (P : Triangulation t) : Prop :=
  ∀ y, Basic P y → 0 < boundary P y → cellEuler P y ≤ 1

/-- Only *proper* positive basic summands in this normal sum must be checked. -/
def Clean (P : Triangulation t) (x : Vec t) : Prop :=
  ∀ y, y < x → Basic P y → 0 < cellEuler P y → ¬ Exceptional P y

theorem clean_extract (hb : Bound P) (hx : Admissible P x) (hd : DiscData P x)
    (h : Clean P x) :
    ∃ y ≤ x, Basic P y ∧ DiscData P y := by
  obtain ⟨y,hl,hy,hp⟩ := positive_basic hx (by rw [hd.2.1]; decide)
  refine ⟨y,hl,hy,?_⟩
  rcases hl.eq_or_lt with he | hl
  · exact he.symm ▸ hd
  · have hn := h y hl hy hp
    have hu : 0 < boundary P y := Nat.pos_of_ne_zero (fun h0 => hn (.inl h0))
    have ub := hb y hy hu
    exact ⟨hu,by omega,fun h0 => hn (.inr h0)⟩

/-- Least-weight descent. The admissible class may specify, for example,
an isotopy class of a compression or the set of all normal compressions. -/
theorem least_is_basic {D : Vec t → Prop} (hb : Bound P) (hx : Admissible P x)
    (hd : DiscData P x) (h : Clean P x)
    (hreal : ∀ y, Basic P y → DiscData P y → D y)
    (least : ∀ y, D y → weight P x ≤ weight P y) : Basic P x := by
  obtain ⟨y,hl,hy,hg⟩ := clean_extract hb hx hd h
  rcases hl.eq_or_lt with eq | lt
  · exact eq ▸ hy
  · exact ((weight_lt hx hy.1 lt).not_ge (least y (hreal y hy hg))).elim

/-- Exact specification for pairings satisfying the Euler upper bound for
connected surfaces with nonempty boundary. -/
theorem clean_iff (hb : Bound P) :
    HKBoundary.recognize P = true ↔
      ∃ x, Admissible P x ∧ DiscData P x ∧ Clean P x := by
  rw [HKBoundary.recognize_iff]
  constructor
  · rintro ⟨v,hv,hd⟩
    refine ⟨v,hv.1,hd,?_⟩
    intro y hl hy _ _
    exact hl.ne ((HKSearch.basic_iff.mp hv).1.2.2 _ ((rows_iff _ _).mpr hy.1.1)
      hl.le hy.1.2.2)
  · rintro ⟨x,hx,hd,h⟩
    obtain ⟨y,_,hy,he⟩ := clean_extract hb hx hd h
    exact ⟨y,hy,he⟩

end HKDescent
