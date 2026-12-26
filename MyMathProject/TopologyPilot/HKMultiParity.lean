import MyMathProject.TopologyPilot.HKMulti

/-!
# A finite compatibility test for exceptional positive summands

Burton, *Maximal admissible faces and asymptotic bounds for the normal
surface solution space*, §2 and Lemma 3.7 (https://arxiv.org/abs/1004.2605),
explains quadrilateral compatibility on admissible faces. Here a further
obstruction comes from the innermost triangular layers. A positive summand
that cannot share its support with any odd summand is irrelevant to the
least-weight exclusion whenever the original surface has odd boundary.
-/

namespace HKMultiParity
open HKTile HKSearch HKFinite HKBoundary HKConnect HKRecognized HKDescent
open HKPeriods HKMulti

variable {t : ℕ} {P : Triangulation t} {x y z : Vec t}

/-- Necessary conditions on two basic vectors occurring below a connected
odd vector. Their joint support respects the quadrilateral constraint and
contains no triangular basic vector. -/
def Share (P : Triangulation t) (y z : Vec t) : Prop :=
  compatible (y + z) ∧ ∀ u ∈ basics P, Pure u → ¬ u ≤ y ⊔ z

instance (P : Triangulation t) (y z : Vec t) : Decidable (Share P y z) := by
  unfold Share
  infer_instance

/-- Only positive basic vectors that can coexist with an odd one need to
pass the boundary test. -/
def check (P : Triangulation t) : Bool :=
  decide (∀ y ∈ basics P, 0 < row (eulerCoeff P) y →
    ∀ z ∈ basics P, HKBoundary.odd P z = true → Share P y z →
      0 < boundary P y ∧ HKBoundary.odd P y = true)

theorem check_iff : check P = true ↔ ∀ y, Basic P y → 0 < cellEuler P y →
    ∀ z, Basic P z → ¬ Coboundary P z → Share P y z →
      0 < boundary P y ∧ ¬ Coboundary P y := by
  simp only [check,decide_eq_true_eq,mem_basics,odd_iff_not_coboundary]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [row,dot_euler_eq_twice hy.1.1]
  exact imp_congr_left (by omega)

theorem of_multi (pass : HKMulti.check P = true) : check P = true := by
  rw [check_iff]
  intro y hy hp z _ _ share
  exact (HKMulti.check_iff.mp pass y hy hp).resolve_left
    (fun h => share.2 y (mem_basics.mpr hy) h le_sup_left)

/-- The parity of a normal sum is obtained by adding the two corner colourings. -/
theorem coboundary_add (hy : Coboundary P y) (hz : Coboundary P z) :
    Coboundary P (y + z) := by
  change Paintable P (actual y) at hy
  change Paintable P (actual z) at hz
  change Paintable P (actual (y+z))
  have eq : actual (y+z) = fun e => actual y e ^^ actual z e := by
    funext e
    simp only [actual,eval,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    have parity (a b : ℕ) :
        decide ((a+b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha,hb] <;> omega
    exact parity _ _
  rw [eq]
  exact hy.xor hz

/-- An odd surface has an odd basic summand, of possibly nonpositive Euler
characteristic. This summand is independent of the positive one. -/
theorem odd_basic (hx : Admissible P x) (odd : ¬ Coboundary P x) :
    ∃ z ≤ x, Basic P z ∧ ¬ Coboundary P z := by
  obtain ⟨w,hw,⟨ha,ho⟩,hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT
      (fun z => Admissible P z ∧ ¬ Coboundary P z) x ⟨hx,odd⟩
  refine ⟨w,hw,⟨ha,?_⟩,ho⟩
  rintro ⟨u,v,hu,hv,rfl⟩
  apply ho
  apply coboundary_add
  · by_contra h
    exact (lt_add_of_pos_right u (pos_of_ne_zero hv.2.2)).not_ge
      (hmin ⟨hu,h⟩ le_self_add)
  · by_contra h
    exact (lt_add_of_pos_left v (pos_of_ne_zero hu.2.2)).not_ge
      (hmin ⟨hv,h⟩ le_add_self)

theorem share_of_le (hx : Admissible P x) (joined : Joined hx.2.1 hx.1)
    (odd : ¬ Coboundary P x) (hy : y ≤ x) (hz : z ≤ x) : Share P y z := by
  constructor
  · apply compat_mono (x:=x+x) _ (add_le_add hy hz)
    intro i j k hj hk h₁ h₂
    apply hx.2.1 i j k hj hk
    · exact fun h => h₁ (by simp [h])
    · exact fun h => h₂ (by simp [h])
  · intro u hu pure le
    have ha := (mem_basics.mp hu).1
    have eq := connected_pure pure ha.1 ha.2.2 (le.trans (sup_le hy hz)) hx.2.1 hx.1 joined
    exact odd ((show Pure x from eq.symm ▸ pure).coboundary hx.1)

theorem positive_summand (pass : check P = true) (hx : Admissible P x)
    (joined : Joined hx.2.1 hx.1) (odd : ¬ Coboundary P x)
    (le : y ≤ x) (hy : Basic P y) (hp : 0 < cellEuler P y) :
    0 < boundary P y ∧ ¬ Coboundary P y := by
  obtain ⟨z,hz,hb,ho⟩ := odd_basic hx odd
  exact check_iff.mp pass y hy hp z hb ho (share_of_le hx joined odd le hz)

theorem clean (pass : check P = true) (hx : Admissible P x)
    (joined : Joined hx.2.1 hx.1) (odd : ¬ Coboundary P x) : Clean P x := by
  intro y lt hy hp he
  obtain ⟨hb,hn⟩ := positive_summand pass hx joined odd lt.le hy hp
  exact he.elim hb.ne' hn

theorem correct (O : Orientation P) (pass : check P = true) :
    HKBoundary.recognize P = true ↔ HKEfficient.Normal P := by
  refine ⟨HKEfficient.normal_of_accept,?_⟩
  rintro ⟨x,hx,joined,hp,ho⟩
  have hn := (odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr ho)
  obtain ⟨y,le,hy,he⟩ := positive_basic hx hp
  obtain ⟨hb,odd⟩ := positive_summand pass hx joined hn le hy he
  have hu := HKEuler.bound O y hy hb
  exact (HKBoundary.recognize_iff P).mpr ⟨y,hy,hb,by omega,odd⟩

open HKHaken HKCriterion HKPresentation HKDisk.Tube HKSpace
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}

theorem exclusion (C : Chart P e r) {m : Marking P}
    (ind : Detects m) (periods : PeriodLaw C m) (pass : check P = true) : Exclusion C := by
  intro x hx _
  obtain ⟨a,data,_,joined,_⟩ := candidate_data ind periods hx
  exact clean pass a joined data.2.2

theorem negative (C : Chart P e r) (m : Marking P)
    (ind : Detects m) (periods : PeriodLaw C m)
    (dehn : Dehn e r) (reg : Normalize C)
    (pass : check P = true) (result : HKBoundary.recognize P = false) :
    ¬ Unknot (e '' core) :=
  HKHaken.negative C m ind periods dehn reg (.inl (exclusion C ind periods pass)) result

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 7000 in
/-- The free tetrahedron has positive quadrilateral discs, but no odd
basic vector. It distinguishes the two sufficient tests. -/
theorem strict : HKMulti.check HKExamples.ball = false ∧ check HKExamples.ball = true := by
  decide +kernel

end HKMultiParity
