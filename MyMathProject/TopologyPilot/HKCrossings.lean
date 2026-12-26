import MyMathProject.TopologyPilot.HKDegree

/-!
# Local meridian crossings determine the parity of circle degree

A trace subdivides a real parameter interval. Each ordinary interval has
one angle in (0,2π), while a crossing has a continuous angle passing
from one side of zero to the other, and exactly one preimage of 1.
Opposite orientations count equally modulo two. There is no winding
number assumption in the definition of a trace.
-/
noncomputable section
namespace HKCrossings
open Real Set HKDegree HKDisk.Tube
abbrev τ : ℝ := 2 * π
theorem tau_pos : 0 < τ := by unfold τ; positivity

def contacts (f : C(Circle,Circle)) (a b : ℝ) : Set ℝ :=
  {t | t ∈ Ico a b ∧ f (Circle.exp t) = 1}

def LiftOn (f : C(Circle,Circle)) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc a b) ∧ ∀ t ∈ Icc a b, Circle.exp (g t) = f (Circle.exp t)

inductive Trace (f : C(Circle,Circle)) : ℝ → ℝ → ℕ → Prop where
  | clear {a b : ℝ} (lt : a < b) (g : ℝ → ℝ) (lift : LiftOn f a b g)
      (angle : ∀ t ∈ Icc a b, g t ∈ Ioo 0 τ) : Trace f a b 0
  | cross {a b : ℝ} (lt : a < b) (g : ℝ → ℝ) (lift : LiftOn f a b g)
      (sides : (g a ∈ Ioo (-τ) 0 ∧ g b ∈ Ioo 0 τ) ∨
               (g a ∈ Ioo 0 τ ∧ g b ∈ Ioo (-τ) 0))
      (single : ∃ t, contacts f a b = {t}) : Trace f a b 1
  | join {a b c : ℝ} {m n : ℕ} : Trace f a b m → Trace f b c n → Trace f a c (m+n)

variable {f : C(Circle,Circle)} {a b : ℝ} {n : ℕ}

theorem Trace.lt (h : Trace f a b n) : a < b := by
  induction h with
  | clear h _ _ _ | cross h _ _ _ _ => exact h
  | join _ _ ih jk => exact ih.trans jk

theorem no_exp {x : ℝ} (h : x ∈ Ioo 0 τ) : Circle.exp x ≠ 1 := by
  intro he
  have eq : Circle.exp x = Circle.exp 0 := by rw [he,Circle.exp_zero]
  obtain ⟨z,hz⟩ := Circle.exp_eq_exp.mp eq
  change x = 0 + (z:ℝ) * τ at hz
  rcases le_or_gt z 0 with h0 | h1
  · have hz' : (z:ℝ) ≤ 0 := by exact_mod_cast h0
    linarith [h.1,mul_nonpos_of_nonpos_of_nonneg hz' tau_pos.le]
  · have hz' : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
    linarith [h.2,mul_le_mul_of_nonneg_right hz' tau_pos.le]

theorem Trace.count (h : Trace f a b n) :
    (contacts f a b).Finite ∧ (contacts f a b).ncard = n := by
  induction h with
  | @clear a b _ g lift ang =>
    have hz : contacts f a b = ∅ := by
      ext t
      refine iff_of_false ?_ (by simp)
      rintro ⟨ht,he⟩
      have hi : t ∈ Icc a b := Ico_subset_Icc_self ht
      exact no_exp (ang _ hi) ((lift.2 _ hi).trans he)
    simp [hz]
  | cross _ _ _ _ single =>
    obtain ⟨t,ht⟩ := single
    simp [ht]
  | @join a b c m n ab bc il ir =>
    have eq : contacts f a c = contacts f a b ∪ contacts f b c := by
      ext t
      simp only [contacts,mem_ofPred_eq,mem_Ico,mem_union]
      have i := ab.lt
      have j := bc.lt
      rcases lt_or_ge t b with ht|ht
      · constructor
        · exact fun h => .inl ⟨⟨h.1.1,ht⟩,h.2⟩
        · rintro (h|h)
          · exact ⟨⟨h.1.1,ht.trans j⟩,h.2⟩
          · exact (ht.not_ge h.1.1).elim
      · constructor
        · exact fun h => .inr ⟨⟨ht,h.1.2⟩,h.2⟩
        · rintro (h|h)
          · exact (ht.not_gt h.1.2).elim
          · exact ⟨⟨i.le.trans ht,h.1.2⟩,h.2⟩
    have d : Disjoint (contacts f a b) (contacts f b c) := by
      exact Set.disjoint_left.mpr fun _ hx hy => hx.1.2.not_ge hy.1.1
    rw [eq,ncard_union_eq d il.1 ir.1,il.2,ir.2]
    exact ⟨il.1.union ir.1,rfl⟩

theorem global_lift {p : ℤ} (h : ContinuousMap.Homotopic f (power p)) :
    ∃ L : C(ℝ,ℝ), (∀ t, Circle.exp (L t) = f (Circle.exp t)) ∧
      ∀ t, L (t+τ) = L t + (p:ℝ)*τ := by
  obtain ⟨D⟩ := h.symm
  let H : C(unitInterval × Circle,Circle) := ⟨fun x => D x / x.2 ^ p, by fun_prop⟩
  let k : C(Circle,ℝ) := ContinuousMap.const Circle 0
  have hz (z : Circle) : H (0,z) = Circle.exp (k z) := by
    change D (0,z) / z ^ p = Circle.exp 0
    rw [D.apply_zero,Circle.exp_zero]
    exact div_self' _
  let U := Circle.isCoveringMap_exp.liftHomotopy H k hz
  let A : C(Circle,ℝ) := ⟨fun z => U (1,z), U.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  refine ⟨⟨fun t => A (Circle.exp t) + p*t,by fun_prop⟩,?_,?_⟩
  · intro t
    have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H k hz) (1,Circle.exp t)
    change Circle.exp (A (Circle.exp t)) = D (1,Circle.exp t) / Circle.exp t ^ p at h
    change Circle.exp (A (Circle.exp t) + (p:ℝ)*t) = _
    rw [Circle.exp_add,h,D.apply_one,Circle.exp_intCast_mul,div_mul_cancel]
  · intro t
    change A (Circle.exp (t+τ)) + (p:ℝ)*(t+τ) = A (Circle.exp t) + (p:ℝ)*t + (p:ℝ)*τ
    rw [Circle.exp_add,Circle.exp_two_pi,mul_one]
    ring

def level (x : ℝ) := ⌊x / τ⌋

theorem shift (x : ℝ) (m : ℤ) : level (x + (m:ℝ)*τ) = level x + m := by
  unfold level
  rw [add_div,mul_div_cancel_right₀ _ tau_pos.ne',Int.floor_add_intCast]

theorem pos_level {x : ℝ} (h : x ∈ Ioo 0 τ) : level x = 0 := by
  exact Int.floor_eq_zero_iff.mpr
    ⟨(div_pos h.1 tau_pos).le,(div_lt_one tau_pos).mpr h.2⟩

theorem neg_level {x : ℝ} (h : x ∈ Ioo (-τ) 0) : level x = -1 := by
  have hh : x + ((1:ℤ):ℝ)*τ ∈ Ioo 0 τ := by
    constructor <;> push_cast <;> linarith [h.1,h.2]
  have k := pos_level hh
  rw [shift] at k
  omega

theorem diff {g : ℝ → ℝ} (ab : a < b) (hg : LiftOn f a b g)
    (L : C(ℝ,ℝ)) (hL : ∀ t, Circle.exp (L t) = f (Circle.exp t)) :
    level (L b) - level (L a) = level (g b) - level (g a) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr ab.le
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp ((hL a).trans (hg.2 a ha).symm)
  have h : (Icc a b).EqOn L (fun t => g t + (m:ℝ)*τ) := by
    apply Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
      L.continuous.continuousOn (hg.1.add continuousOn_const) _ ha hm
    intro t ht
    change Circle.exp (L t) = Circle.exp (g t + (m:ℝ)*τ)
    rw [hL,Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one,hg.2 t ht]
  rw [h ha,h (right_mem_Icc.mpr ab.le),shift,shift]
  omega

theorem Trace.parity (h : Trace f a b n) (L : C(ℝ,ℝ))
    (hL : ∀ t, Circle.exp (L t) = f (Circle.exp t)) :
    (level (L b) - level (L a)) % 2 = (n:ℤ) % 2 := by
  induction h with
  | clear lt g h k =>
    rw [diff lt h L hL,pos_level (k _ (left_mem_Icc.mpr lt.le)),
      pos_level (k _ (right_mem_Icc.mpr lt.le))]
    norm_num
  | cross lt g h sides _ =>
    rw [diff lt h L hL]
    rcases sides with h | h
    · rw [neg_level h.1,pos_level h.2]; norm_num
    · rw [pos_level h.1,neg_level h.2]; norm_num
  | join _ _ i j => omega

theorem parity {p : ℤ} (w : ContinuousMap.Homotopic f (power p))
    (h : Trace f a (a+τ) n) : p % 2 = (n:ℤ) % 2 := by
  obtain ⟨L,hL,j⟩ := global_lift w
  have eq := h.parity L hL
  rw [j,shift,add_sub_cancel_left] at eq
  exact eq

end HKCrossings