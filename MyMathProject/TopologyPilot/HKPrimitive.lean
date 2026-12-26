import MyMathProject.TopologyPilot.HKCrossings
import MyMathProject.TopologyPilot.HKDiskPhase

/-!
# Primitivity of a longitudinal simple curve

The classical torus statement is part of Martelli, *Geometric topology*,
Proposition 6.3.2. We use only the case (p, pk) needed for compression.
The rotation argument adapts G. Kós's winding-number proof for square
roots (https://math.stackexchange.com/a/1654497) and its d-th root version
(https://math.stackexchange.com/questions/1791902).

All curves here are continuous. The argument uses homotopies of complex
phases, so neither Jordan separation nor rectifiability is required.
-/

noncomputable section
namespace HKPrimitive
open HKDisk.Tube HKCrossings Set

/-- Correcting a power by a continuous argument preserves its degree. -/
private theorem twist {p : ℤ} {f : C(Circle,Circle)} (a : C(Circle,ℝ))
    (h : ∀ z, Circle.exp (a z) * z ^ p = f z) :
    ContinuousMap.Homotopic f (power p) := by
  refine ⟨{
    toFun := fun x => Circle.exp ((1 - (x.1 : ℝ)) * a x.2) * x.2 ^ p
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    simpa using h z
  · intro z
    simp [power]

/-- Choose the real argument with the prescribed winding removed. -/
private theorem argument {p : ℤ} {f : C(Circle,Circle)}
    (w : ContinuousMap.Homotopic f (power p)) :
    ∃ a : C(Circle,ℝ), ∀ z, Circle.exp (a z) * z ^ p = f z := by
  obtain ⟨q,a,ha⟩ := argument_after_power f
  have eq (z : Circle) : Circle.exp (a z) * z ^ q = f z := by
    rw [ha,div_mul_cancel]
  have h : q = p := HKDegree.unique ((twist a eq).symm.trans w)
  subst q
  exact ⟨a,eq⟩

private theorem nontrivial_root {p : ℤ} (hp : 1 < p) :
    ∃ ξ : Circle, ξ ≠ 1 ∧ ξ ^ p = 1 := by
  have large : (1 : ℝ) < p := by exact_mod_cast hp
  have pos := zero_lt_one.trans large
  refine ⟨Circle.exp (τ / p),no_exp ⟨div_pos tau_pos pos,div_lt_self tau_pos large⟩,?_⟩
  rw [← Circle.exp_intCast_mul,mul_div_cancel₀ _ pos.ne',Circle.exp_two_pi]

private theorem shrink_ne {x y : ℂ} (nx : x ≠ 0) (h : ‖y‖ ≤ ‖x‖) (ne : x ≠ y)
    (s : unitInterval) : x - (s : ℝ) • y ≠ 0 := by
  apply sub_ne_zero.mpr
  rcases s.property.2.eq_or_lt with e | lt
  · rwa [e,one_smul]
  have small : ‖(s : ℝ) • y‖ < ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact (mul_le_mul_of_nonneg_left h s.property.1).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr nx) lt)
  exact fun eq => small.ne (congrArg norm eq.symm)

/-- A loop of winding one intersects every rotation of itself about zero.
If the curves were disjoint, move the center of winding along the rotated
loop from a nearest point to a farthest one. Shrinking either term of the
difference then equates degree one and degree zero. -/
theorem rotation_meets (f : C(Circle,ℂ)) (nz : ∀ z, f z ≠ 0)
    (w : ContinuousMap.Homotopic
      (⟨fun z => phase (f z),continuous_phase f.continuous nz⟩ : C(Circle,Circle)) (power 1))
    (ξ : Circle) : ∃ z v : Circle, f z = (ξ : ℂ) * f v := by
  by_contra! dis
  let g : C(Circle,ℂ) := ⟨fun z => (ξ : ℂ) * f z,continuous_const.mul f.continuous⟩
  have ng (z : Circle) : g z ≠ 0 := mul_ne_zero ξ.coe_ne_zero (nz z)
  have normg (z : Circle) : ‖g z‖ = ‖f z‖ := by
    change ‖(ξ : ℂ) * f z‖ = _
    rw [norm_mul,Circle.norm_coe,one_mul]
  have diff (z v : Circle) : f z - g v ≠ 0 := sub_ne_zero.mpr (dis z v)
  let M (v : Circle) : C(Circle,Circle) :=
    ⟨fun z => phase (f z - g v),continuous_phase (f.continuous.sub continuous_const)
      (fun z => diff z v)⟩
  obtain ⟨l,_,hl⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.norm.continuousOn
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
  have left (z : Circle) : ‖g l‖ ≤ ‖f z‖ := (normg l).trans_le (hl (mem_univ z))
  have right (z : Circle) : ‖f z‖ ≤ ‖g r‖ := (hr (mem_univ z)).trans_eq (normg r).symm
  have first : ContinuousMap.Homotopic (power 1) (M l) := by
    refine w.symm.trans ⟨{
      toFun := fun x => phase (f x.2 - (x.1 : ℝ) • g l)
      continuous_toFun := continuous_phase (by fun_prop)
        (fun x => shrink_ne (nz x.2) (left x.2) (dis x.2 l) x.1)
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro z
      simp
    · intro z
      simp [M]
  let path := PathConnectedSpace.somePath l r
  have middle : ContinuousMap.Homotopic (M l) (M r) := by
    refine ⟨{
      toFun := fun x => phase (f x.2 - g (path x.1))
      continuous_toFun := continuous_phase (by fun_prop) (fun x => diff x.2 (path x.1))
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro z
      simp [M]
    · intro z
      simp [M]
  let c := ContinuousMap.const Circle (phase (-g r))
  have last : ContinuousMap.Homotopic c (M r) := by
    refine ⟨{
      toFun := fun x => phase ((x.1 : ℝ) • f x.2 - g r)
      continuous_toFun := continuous_phase (by fun_prop) ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      exact sub_ne_zero.mpr (sub_ne_zero.mp (shrink_ne (ng r) (right x.2)
        (dis x.2 r).symm x.1)).symm
    · intro z
      simp [c]
    · intro z
      simp [M]
  let back := PathConnectedSpace.somePath (phase (-g r)) 1
  have zero : ContinuousMap.Homotopic c (power 0) := by
    refine ⟨⟨⟨fun x => back x.1,back.continuous.comp continuous_fst⟩,fun _ => back.source,?_⟩⟩
    intro z
    change back 1 = z ^ (0 : ℤ)
    rw [back.target,zpow_zero]
  exact one_ne_zero (HKDegree.unique (((first.trans middle).trans last.symm).trans zero))

/-- For an embedded loop on a cylinder the angular degree, if nonzero,
is a unit. The radius records the height in the cylinder. -/
theorem cylinder {u : C(Circle,Circle)} {p : ℤ} (v : C(Circle,ℝ))
    (inj : Function.Injective (fun z => (u z,v z))) (hp : p ≠ 0)
    (w : ContinuousMap.Homotopic u (power p)) : p = 1 ∨ p = -1 := by
  by_contra! bad
  obtain ⟨ξ,nξ,hξ⟩ : ∃ ξ : Circle, ξ ≠ 1 ∧ ξ ^ p = 1 := by
    by_cases h : 1 < p
    · exact nontrivial_root h
    obtain ⟨ξ,nξ,hξ⟩ := nontrivial_root (show 1 < -p by omega)
    exact ⟨ξ,nξ,by simpa using hξ⟩
  obtain ⟨a,ha⟩ := argument w
  let b : C(Circle,ℝ) := ⟨fun z => a z / p,a.continuous.div_const _⟩
  let y : C(Circle,Circle) := ⟨fun z => Circle.exp (b z) * z,by fun_prop⟩
  have yp (z : Circle) : y z ^ p = u z := by
    have rp : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    change (Circle.exp (a z / p) * z) ^ p = u z
    rw [mul_zpow,← Circle.exp_intCast_mul,mul_div_cancel₀ _ rp,ha]
  let f : C(Circle,ℂ) := ⟨fun z => Real.exp (v z) • (y z : ℂ),by fun_prop⟩
  have nf (z : Circle) : ‖f z‖ = Real.exp (v z) := by
    change ‖Real.exp (v z) • (y z : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Circle.norm_coe,mul_one]
  have nz (z : Circle) : f z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [nf]; exact (Real.exp_pos _).ne')
  have ph (z : Circle) : phase (f z) = y z := by
    apply Circle.ext
    rw [phase_coe (nz z),nf]
    change (Real.exp (v z))⁻¹ • (Real.exp (v z) • (y z : ℂ)) = (y z : ℂ)
    rw [inv_smul_smul₀ (Real.exp_pos _).ne']
  obtain ⟨z,t,ht⟩ := rotation_meets f nz (twist b (fun z => by
    change Circle.exp (b z) * z ^ (1 : ℤ) = phase (f z)
    rw [zpow_one,ph]
    rfl)) ξ
  have same : v z = v t := by
    apply Real.exp_injective
    rw [← nf,← nf,ht,norm_mul,Circle.norm_coe,one_mul]
  have rot : y z = ξ * y t := by
    rw [← ph,← ph,ht,mul_comm,phase_turn (nz t),mul_comm]
  have eq : u z = u t := by
    rw [← yp,← yp,rot,mul_zpow,hξ,one_mul]
  have e : z = t := inj (Prod.ext eq same)
  rw [e] at rot
  exact nξ (mul_right_cancel (rot.symm.trans (one_mul _).symm))

/-- Untwist the meridian by k turns, lift that coordinate to a real
height and apply the cylinder theorem. Both orientations are allowed. -/
theorem longitudinal {γ : C(Circle,T)} {p k : ℤ}
    (simple : Function.Injective γ) (hp : p ≠ 0)
    (w : ContinuousMap.Homotopic γ (model p (p * k))) : p = 1 ∨ p = -1 := by
  let u : C(Circle,Circle) := ⟨fun z => (γ z).1,γ.continuous.fst⟩
  let y : C(Circle,Circle) := ⟨fun z => (γ z).2,γ.continuous.snd⟩
  have wu : ContinuousMap.Homotopic u (power p) :=
    (ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(T,Circle))).comp w
  have wy : ContinuousMap.Homotopic y (power (p*k)) :=
    (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(T,Circle))).comp w
  obtain ⟨a,ha⟩ := argument wu
  obtain ⟨b,hb⟩ := argument wy
  let v : C(Circle,ℝ) := ⟨fun z => b z - k * a z,by fun_prop⟩
  have recover (z : Circle) : Circle.exp (v z) * u z ^ k = y z := by
    change Circle.exp (b z - (k : ℝ) * a z) * u z ^ k = y z
    rw [Circle.exp_sub,Circle.exp_intCast_mul,← ha,mul_zpow,← zpow_mul,
      ← mul_assoc,div_mul_cancel,hb]
  apply cylinder v _ hp wu
  intro z t h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply simple
  refine Prod.ext h₁ ?_
  change y z = y t
  rw [← recover,← recover,h₁,h₂]

end HKPrimitive
