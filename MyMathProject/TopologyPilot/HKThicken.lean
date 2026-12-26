import MyMathProject.TopologyPilot.HKThickenRing

/-!
# From a relative disk product to an ambient chart

The central disk is allowed to meet the wall of the exterior. An open
strip on the wall pulls back to an open angular neighborhood in the tube.
Its part inside the tube is filled by the added ring. On the other side,
the original strip is already relatively open in the exterior.
-/
noncomputable section
namespace HKThicken
open Set Metric Topology HKRim HKSpace HKDisk.Tube HKExterior

variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {P F : Z → S3} {A : Z → T}

def angular (q : X) : T := (q.1,phase q.2)

theorem recover (q : X) (hr : 0 < r) (h : ‖q.2‖ = r) :
    atRadius r (angular q) = q := by
  have hn : q.2 ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ hr.ne')
  refine Prod.ext rfl ?_
  change r • (phase q.2 : ℂ) = q.2
  rw [phase_coe hn,h,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

/-- Project to the wall on a tube region where the complex coordinate
cannot vanish. Only relative openness on the wall is needed. -/
theorem angular_open (hr : 0 < r) (he : solid r ⊆ e.source) {U : Set S3}
    (op : IsOpen ((Subtype.val : Wall e r → S3) ⁻¹' U)) :
    IsOpen ({q : X | r / 2 < ‖q.2‖} ∩ (e ∘ atRadius r ∘ angular) ⁻¹' U) := by
  let S : Set X := {q : X | r / 2 < ‖q.2‖}
  have ca : ContinuousOn angular S := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have c : Continuous (fun q : S => q.val) := continuous_subtype_val
    exact c.fst.prodMk (continuous_phase c.snd
      (fun q => norm_pos_iff.mp ((half_pos hr).trans q.property)))
  have cs : Continuous (shellCoord hr he) := (shellHomeo hr he).continuous
  have cg : ContinuousOn (shellCoord hr he ∘ angular) S := cs.comp_continuousOn ca
  have os : IsOpen S := isOpen_lt continuous_const continuous_snd.norm
  exact cg.isOpen_inter_preimage os op

/-- Explicit preimage for a point reached by the added part of the product.
The square radius is 2 minus the normal radius divided by r. -/
theorem sweep (hr : 0 < r) (he : solid r ⊆ e.source)
    (ha : ∀ x ∈ ringSet, e (atRadius r (A x)) = P (foot x))
    {q : X} (hq : q ∈ inside r) (ho : r / 2 < ‖q.2‖)
    (hw : e (atRadius r (angular q)) ∈ P '' (sphere 0 1 ×ˢ Ioo (-1) 1)) :
    e q ∈ ray e r A '' ringSet := by
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,hvt⟩ := hw
  have hn : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hv
  let s := 2 - ‖q.2‖ / r
  have h₁ : ‖q.2‖ / r < 1 := (div_lt_iff₀ hr).mpr (by simpa using (inside_iff q).mp hq)
  have h₂ : (1 : ℝ) / 2 < ‖q.2‖ / r := (lt_div_iff₀ hr).mpr (by linarith)
  have hs : 1 ≤ s := by unfold s; linarith
  have hu : s ≤ 3/2 := by unfold s; linarith
  have hpos := one_pos.trans_le hs
  let x : Z := (s • v,t)
  have hx : ‖x.1‖ = s := by
    change ‖s • v‖ = s
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hn,mul_one]
  have hxmem : x ∈ ringSet := by
    refine ⟨hs.trans hx.ge,?_,Ioo_subset_Icc_self ht⟩
    rw [mem_closedBall,dist_zero_right,hx]
    exact hu
  have hf : foot x = (v,t) := by
    refine Prod.ext ?_ rfl
    change ‖x.1‖⁻¹ • (s • v) = v
    rw [hx,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  have hang : A x = angular q := by
    apply lvl_inj hr
    apply e.injOn (he (level_mem hr.le (A x))) (he (level_mem hr.le (angular q)))
    rw [ha x hxmem,hf]
    exact hvt
  have hrad : rad r x = ‖q.2‖ := by
    rw [rad,hx]
    unfold s
    rw [sub_sub_cancel,div_mul_cancel₀ _ hr.ne']
  refine ⟨x,hxmem,?_⟩
  rw [ray,hrad,hang,recover q ((half_pos hr).trans ho) rfl]

/-- Near a point of the open strip on the wall, every point on the tube
side of the wall belongs to the image of the extended product. -/
theorem outer_neighborhood (hr : 0 < r) (he : solid r ⊆ e.source)
    (ha : ∀ x ∈ ringSet, e (atRadius r (A x)) = P (foot x))
    (hf : EqOn F (ray e r A) ringSet)
    (wallop : IsOpen ((Subtype.val : Wall e r → S3) ⁻¹'
      (P '' (sphere 0 1 ×ˢ Ioo (-1) 1))))
    {y : S3} (hy : y ∈ frontier (exterior e r))
    (hw : y ∈ P '' (sphere 0 1 ×ˢ Ioo (-1) 1)) :
    ∃ U : Set S3, IsOpen U ∧ y ∈ U ∧ U ⊆ exterior e r ∪ F '' bigBox := by
  rw [front hr he] at hy
  obtain ⟨p,hp,rfl⟩ := hy
  have hn := (wall_iff _).mp hp
  let D := {q : X | r / 2 < ‖q.2‖} ∩
    (e ∘ atRadius r ∘ angular) ⁻¹' (P '' (sphere 0 1 ×ˢ Ioo (-1) 1))
  have od : IsOpen D := angular_open hr he wallop
  have pmem : p ∈ D := by
    refine ⟨(half_lt_self hr).trans_eq hn.symm,?_⟩
    change e (atRadius r (angular p)) ∈ P '' (sphere 0 1 ×ˢ Ioo (-1) 1)
    rwa [recover p hr hn]
  refine ⟨e '' (e.source ∩ D),e.isOpen_image_of_subset_source
    (e.open_source.inter od) inter_subset_left,
    ⟨p,⟨he ((solid_iff p).mpr hn.le),pmem⟩,rfl⟩,?_⟩
  rintro _ ⟨q,⟨hs,hq⟩,rfl⟩
  by_cases hi : q ∈ inside r
  · obtain ⟨x,hx,eq⟩ := sweep hr he ha hi hq.1 hq.2
    exact Or.inr ⟨x,Or.inr hx,(hf hx).trans eq⟩
  · left
    rintro ⟨u,hu,eq⟩
    have us := he ((solid_iff u).mpr ((inside_iff u).mp hu).le)
    exact hi (e.injOn us hs eq ▸ hu)

theorem extend (hr : 0 < r) (he : solid r ⊆ e.source) (P : V × ℝ → S3)
    (cp : ContinuousOn P ((closedBall 0 1 : Set V) ×ˢ Icc (-1) 1))
    (inj : InjOn P ((closedBall 0 1 : Set V) ×ˢ Icc (-1) 1))
    (sub : MapsTo P ((closedBall 0 1 : Set V) ×ˢ Icc (-1) 1) (exterior e r))
    (proper : ∀ z ∈ ((closedBall 0 1 : Set V) ×ˢ Icc (-1) 1),
      P z ∈ frontier (exterior e r) ↔ z.1 ∈ sphere 0 1)
    (op : IsOpen ((Subtype.val : exterior e r → S3) ⁻¹'
      (P '' ((closedBall 0 1 : Set V) ×ˢ Ioo (-1) 1))))
    (wallop : IsOpen ((Subtype.val : Wall e r → S3) ⁻¹'
      (P '' ((sphere 0 1 : Set V) ×ˢ Ioo (-1) 1)))) :
    ∃ a : OpenPartialHomeomorph (V × ℝ) S3,
      ∀ z ∈ closedBall (0 : V) 1, (z,(0 : ℝ)) ∈ a.source ∧ a (z,0) = P (z,0) := by
  obtain ⟨A,ca,ha⟩ := angles hr he cp proper
  obtain ⟨F,cf,fi,hb,hf⟩ := glue hr he cp inj sub ca ha
  obtain ⟨a,hc⟩ := compactChart compact_big cf fi
  obtain ⟨W,ow,eq⟩ := isOpen_induced_iff.mp op
  have localW {y : S3} (hy : y ∈ exterior e r) :
      y ∈ W ↔ y ∈ P '' ((closedBall 0 1 : Set V) ×ˢ Ioo (-1) 1) :=
    Set.ext_iff.mp eq ⟨y,hy⟩
  have inner : W ∩ exterior e r ⊆ F '' bigBox := by
    rintro y ⟨hy,h⟩
    obtain ⟨x,⟨hx,ht⟩,rfl⟩ := (localW h).mp hy
    have hbox : x ∈ box := ⟨hx,Ioo_subset_Icc_self ht⟩
    exact ⟨x,Or.inl hbox,hb hbox⟩
  refine ⟨a,?_⟩
  intro z hz
  have ht : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hz' : (z,(0 : ℝ)) ∈ box := ⟨hz,Ioo_subset_Icc_self ht⟩
  have hy := sub hz'
  have hw : P (z,0) ∈ W := (localW hy).mpr ⟨(z,0),⟨hz,ht⟩,rfl⟩
  have hyi : F (z,0) ∈ interior (F '' bigBox) := by
    rw [hb hz']
    by_cases h : P (z,0) ∈ frontier (exterior e r)
    · have hs := (proper _ hz').mp h
      obtain ⟨U,ou,hu,hU⟩ := outer_neighborhood hr he ha hf wallop h ⟨(z,0),⟨hs,ht⟩,rfl⟩
      refine mem_interior.mpr ⟨W ∩ U,?_,ow.inter ou,hw,hu⟩
      rintro y ⟨yw,yu⟩
      exact (hU yu).elim (fun hext => inner ⟨yw,hext⟩) id
    · have hi : P (z,0) ∈ interior (exterior e r) := by
        by_contra hn
        exact h ⟨subset_closure hy,hn⟩
      exact mem_interior.mpr ⟨W ∩ interior (exterior e r),
        fun _ h' => inner ⟨h'.1,interior_subset h'.2⟩,ow.inter isOpen_interior,hw,hi⟩
  obtain ⟨hs,hval⟩ := hc (z,0) (center_interior hz) hyi
  exact ⟨hs,hval.trans (hb hz')⟩

end HKThicken
end