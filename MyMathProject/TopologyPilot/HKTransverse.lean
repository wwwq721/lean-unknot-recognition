import MyMathProject.TopologyPilot.HKTorusCount

/-! Local transverse crossings suffice. No input lists the intervals,
counts the preimages, or gives their order or orientation. -/
noncomputable section
namespace HKTransverse
open Set HKCrossings HKDisk.Tube HKTorusCount Real

def leftArc := Ioo (-τ) (0:ℝ)
def rightArc := Ioo (0:ℝ) τ

def Transverse (f : C(Circle,Circle)) : Prop :=
  ∀ t : ℝ, f (Circle.exp t) = 1 →
    ∃ (u v : ℝ) (g : ℝ → ℝ), u < t ∧ t < v ∧ LiftOn f u v g ∧ g t = 0 ∧
      ((MapsTo g (Ioo u t) leftArc ∧ MapsTo g (Ioo t v) rightArc) ∨
       (MapsTo g (Ioo u t) rightArc ∧ MapsTo g (Ioo t v) leftArc))

theorem no_left {a : ℝ} (h : a ∈ leftArc) : Circle.exp a ≠ 1 := by
  intro e
  apply no_exp (x := -a) ⟨neg_pos.mpr h.2,neg_lt.mp h.1⟩
  simp [Circle.exp_neg,e]

variable {f : C(Circle,Circle)} {a b : ℝ}

theorem split_out (hf : Transverse f) {t : ℝ} (ht : f (Circle.exp t) = 1)
    (ha : a < t) (hb : t < b) :
    ∃ l r : ℝ, a < l ∧ l < t ∧ t < r ∧ r < b ∧
      f (Circle.exp l) ≠ 1 ∧ f (Circle.exp r) ≠ 1 ∧ Trace f l r 1 := by
  obtain ⟨u,v,g,hu,hv,hg,_,s⟩ := hf t ht
  obtain ⟨l,hl,lt⟩ := exists_between (max_lt ha hu)
  obtain ⟨r,rt,hr⟩ := exists_between (lt_min hb hv)
  obtain ⟨al,ul⟩ := max_lt_iff.mp hl
  obtain ⟨rb,rv⟩ := lt_min_iff.mp hr
  have ne (x : ℝ) (hx : x ∈ Icc l r) (hn : x ≠ t) : f (Circle.exp x) ≠ 1 := by
    have ux := ul.trans_le hx.1
    have xv := hx.2.trans_lt rv
    rw [← hg.2 x ⟨ux.le,xv.le⟩]
    rcases s with s|s <;> rcases hn.lt_or_gt with p|p
    · exact no_left (s.1 ⟨ux,p⟩)
    · exact no_exp (s.2 ⟨p,xv⟩)
    · exact no_exp (s.1 ⟨ux,p⟩)
    · exact no_left (s.2 ⟨p,xv⟩)
  have lr := lt.trans rt
  refine ⟨l,r,al,lt,rt,rb,ne l (left_mem_Icc.mpr lr.le) lt.ne,
    ne r (right_mem_Icc.mpr lr.le) rt.ne',Trace.cross lr g ?_ ?_ ?_⟩
  · have sub := Icc_subset_Icc ul.le rv.le
    exact ⟨hg.1.mono sub,fun x hx => hg.2 x (sub hx)⟩
  · rcases s with s|s
    · exact .inl ⟨s.1 ⟨ul,lt⟩,s.2 ⟨rt,rv⟩⟩
    · exact .inr ⟨s.1 ⟨ul,lt⟩,s.2 ⟨rt,rv⟩⟩
  · refine ⟨t,?_⟩
    ext x
    constructor
    · rintro ⟨hx,he⟩
      exact mem_singleton_iff.mpr (by_contra (fun hn => ne x (Ico_subset_Icc_self hx) hn he))
    · rintro rfl
      exact ⟨⟨lt.le,rt⟩,ht⟩

theorem choose_start (hf : Transverse f) : ∃ a : ℝ, f (Circle.exp a) ≠ 1 := by
  by_cases h : f (Circle.exp 0) = 1
  · obtain ⟨l,_,_,_,_,_,h,_,_⟩ := split_out hf h (neg_one_lt_zero) zero_lt_one
    exact ⟨l,h⟩
  · exact ⟨0,h⟩

theorem clear_interval (lt : a < b) (h : ∀ t ∈ Icc a b, f (Circle.exp t) ≠ 1) :
    Trace f a b 0 := by
  obtain ⟨p,hp⟩ := power_homotopy f
  obtain ⟨L,hL,_⟩ := global_lift hp
  let m := HKCrossings.level (L a)
  let g := fun t => L t - (m : ℝ)*τ
  have cg : Continuous g := L.continuous.sub continuous_const
  have he (t : ℝ) : Circle.exp (g t) = f (Circle.exp t) := by
    rw [show g t = _ from rfl,Circle.exp_sub,hL,Circle.exp_int_mul_two_pi,div_one]
  have nz (t : ℝ) (k : t ∈ Icc a b) : g t ≠ 0 ∧ g t ≠ τ := by
    constructor <;> intro eq <;> apply h t k <;> rw [←he,eq]
    · exact Circle.exp_zero
    · exact Circle.exp_two_pi
  have ha := left_mem_Icc.mpr lt.le
  have low : 0 < g a := by
    have hd : (m : ℝ) ≤ L a / τ := Int.floor_le _
    exact lt_of_le_of_ne (sub_nonneg.mpr ((le_div_iff₀ tau_pos).mp hd)) (nz a ha).1.symm
  have high : g a < τ := by
    have hd : L a / τ < (m:ℝ) + 1 := Int.lt_floor_add_one _
    unfold g
    linarith [(div_lt_iff₀ tau_pos).mp hd]
  refine Trace.clear lt g ⟨cg.continuousOn,fun t _ => he t⟩ ?_
  intro t ht
  constructor
  · by_contra! hle
    obtain ⟨w,hw,eq⟩ := isPreconnected_Icc.intermediate_value ht ha cg.continuousOn
      (show (0:ℝ) ∈ Icc (g t) (g a) from ⟨hle,low.le⟩)
    exact (nz w hw).1 eq
  · by_contra! hle
    obtain ⟨w,hw,eq⟩ := isPreconnected_Icc.intermediate_value ha ht cg.continuousOn
      (show τ ∈ Icc (g a) (g t) from ⟨high.le,hle⟩)
    exact (nz w hw).2 eq

theorem intervals {a b : ℝ} (hf : Transverse f) (lt : a < b) (ha : f (Circle.exp a) ≠ 1)
    (hb : f (Circle.exp b) ≠ 1) (fin : (contacts f a b).Finite) :
    ∃ n, Trace f a b n := by
  by_cases h : (contacts f a b).Nonempty
  · obtain ⟨t,⟨at',tb⟩,ht⟩ := h
    have at'' : a < t := at'.lt_of_ne (fun h => ha (h.symm ▸ ht))
    obtain ⟨l,r,al,lt',tr,rb,hl,hr,d⟩ := split_out hf ht at'' tb
    have sl : contacts f a l ⊂ contacts f a b := by
      refine ⟨fun _ h => ⟨⟨h.1.1,h.1.2.trans (lt'.trans tb)⟩,h.2⟩,?_⟩
      intro sub
      exact lt'.not_ge (sub (show t ∈ contacts f a b from ⟨⟨at',tb⟩,ht⟩)).1.2.le
    have sr : contacts f r b ⊂ contacts f a b := by
      refine ⟨fun _ h => ⟨⟨(at''.trans tr).le.trans h.1.1,h.1.2⟩,h.2⟩,?_⟩
      intro sub
      exact tr.not_ge (sub (show t ∈ contacts f a b from ⟨⟨at',tb⟩,ht⟩)).1.1
    obtain ⟨m,u⟩ := intervals hf al ha hl (fin.subset sl.1)
    obtain ⟨n,v⟩ := intervals hf rb hr hb (fin.subset sr.1)
    exact ⟨_,Trace.join (Trace.join u d) v⟩
  · refine ⟨0,clear_interval lt ?_⟩
    intro t ht he
    rcases ht.2.eq_or_lt with e | k
    · exact hb (e ▸ he)
    · exact h ⟨t,⟨ht.1,k⟩,he⟩
termination_by (contacts f a b).ncard
decreasing_by
  · exact ncard_lt_ncard sl fin
  · exact ncard_lt_ncard sr fin

end HKTransverse