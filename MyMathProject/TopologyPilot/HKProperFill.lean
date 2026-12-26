import MyMathProject.TopologyPilot.HKLongitude

/-!
# A proper filling with an embedded outer annulus

Start with a continuous filling outside the tube of radius R. On the
first half of the parameter interval run that filling twice as fast.
On the second half attach the graph at strictly decreasing radii, from
R to any r with 0 < r < R. Every point of the open outer annulus has a unique preimage
even among points of the entire filling. We make no embeddedness claim
for the inner half. This is the input for a fixed-boundary Dehn lemma.
-/

noncomputable section
namespace HKProperFill

open Set Metric Topology HKDisk HKDisk.Tube HKExterior HKLongitude HKSpace

abbrev P := unitInterval × Circle

variable {M : Type} [TopologicalSpace M] {e : OpenPartialHomeomorph X M}
  {r R : ℝ} {g : C(Circle,T)}

/-- The circle at time zero is collapsed. The collar is separated from
    every other sheet of the map, not just injective as a restriction. -/
def Collared (g : C(Circle,T)) (e : OpenPartialHomeomorph X M) (r : ℝ) : Prop :=
  ∃ F : C(P,M), (∀ z, F (0,z) = F (0,1)) ∧
    (∀ p, F p ∈ exterior e r) ∧ (∀ z, F (1,z) = e (atRadius r (g z))) ∧
    (∀ p : P, p.1 < 1 → F p ∈ interior (exterior e r)) ∧
    ∀ p q : P, 1 / 2 < (p.1 : ℝ) → F p = F q → p = q

private def fast (t : unitInterval) : unitInterval :=
  ⟨min (2 * (t : ℝ)) 1,
    le_min (mul_nonneg (by norm_num) t.property.1) zero_le_one, min_le_right _ _⟩

private def radius (r R : ℝ) (t : unitInterval) : ℝ :=
  r + (1 - max (1 / 2) (t : ℝ)) * (2 * (R - r))

private theorem radius_bounds (big : r < R) (t : unitInterval) :
    r ≤ radius r R t ∧ radius r R t ≤ R := by
  have le : max (1 / 2) (t : ℝ) ≤ 1 := max_le (by norm_num) t.property.2
  have pos : 0 < 2 * (R - r) := mul_pos (by norm_num) (sub_pos.mpr big)
  rw [radius]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr le) pos.le), ?_⟩
  have h : 1 - max (1 / 2) (t : ℝ) ≤ 1 / 2 := by
    linarith [le_max_left (1 / 2 : ℝ) (t : ℝ)]
  linarith [mul_le_mul_of_nonneg_right h pos.le]

private theorem radius_interior (big : r < R) {t : unitInterval} (ht : t < 1) :
    r < radius r R t := by
  have le : max (1 / 2) (t : ℝ) < 1 := max_lt (by norm_num) ht
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr le)
    (mul_pos (by norm_num) (sub_pos.mpr big)))

private theorem radius_outer (big : r < R) {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    radius r R t < R := by
  rw [radius, max_eq_right ht.le]
  have h : 1 - (t : ℝ) < 1 / 2 := by linarith
  have pos : 0 < 2 * (R - r) := mul_pos (by norm_num) (sub_pos.mpr big)
  linarith [mul_lt_mul_of_pos_right h pos]

private def radial (g : C(Circle,T)) (r R : ℝ) (p : P) : X :=
  atRadius (radius r R p.1) (g p.2)

private theorem norm_radial (hr : 0 < r) (big : r < R) (g : C(Circle,T)) (p : P) :
    ‖(radial g r R p).2‖ = radius r R p.1 := by
  have nn := hr.le.trans (radius_bounds big p.1).1
  change ‖radius r R p.1 • ((g p.2).2 : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg nn]

private theorem radial_source (hr : 0 < r) (big : r < R) (he : solid R ⊆ e.source)
    (g : C(Circle,T)) (p : P) : radial g r R p ∈ e.source :=
  he (solid_norm.mpr ((norm_radial hr big g p).le.trans (radius_bounds big p.1).2))

private theorem radial_inj (hr : 0 < r) (big : r < R) (simple : Function.Injective g)
    {p q : P} (hp : 1 / 2 < (p.1 : ℝ)) (hq : 1 / 2 < (q.1 : ℝ))
    (eq : radial g r R p = radial g r R q) : p = q := by
  have same : radius r R p.1 = radius r R q.1 := by
    rw [← norm_radial hr big g p, ← norm_radial hr big g q, eq]
  have time : p.1 = q.1 := by
    rw [radius, radius, max_eq_right hp.le, max_eq_right hq.le] at same
    have pos : 0 < 2 * (R - r) := mul_pos (by norm_num) (sub_pos.mpr big)
    exact Subtype.ext (sub_right_injective (mul_right_cancel₀ pos.ne' (add_left_cancel same)))
  have rn := hr.trans_le (radius_bounds big p.1).1
  refine Prod.ext time (simple (Prod.ext (congrArg (Prod.fst : X → Circle) eq) (Circle.ext ?_)))
  have snd := congrArg Prod.snd eq
  change radius r R p.1 • ((g p.2).2 : ℂ) = radius r R q.1 • ((g q.2).2 : ℂ) at snd
  rw [← same] at snd
  exact smul_right_injective ℂ rn.ne' snd

private def extend (D : C(P,M)) (e : OpenPartialHomeomorph X M)
    (r R : ℝ) (g : C(Circle,T)) (p : P) : M :=
  if (p.1 : ℝ) ≤ 1 / 2 then D (fast p.1,p.2) else e (radial g r R p)

private theorem continuous_extend (hr : 0 < r) (big : r < R) (he : solid R ⊆ e.source)
    {D : C(P,M)} (edge : ∀ z, D (1,z) = e (atRadius R (g z))) :
    Continuous (extend D e r R g) := by
  have c1 : Continuous (fun p : P => D (fast p.1,p.2)) := by unfold fast; fun_prop
  have c2 : Continuous (fun p : P => e (radial g r R p)) :=
    e.continuousOn.comp_continuous (by unfold radial atRadius radius; fun_prop)
      (radial_source hr big he g)
  refine c1.if_le c2 continuous_fst.subtype_val continuous_const ?_
  intro p hp
  change (p.1 : ℝ) = 1 / 2 at hp
  have k : fast p.1 = 1 := Subtype.ext (by norm_num [fast,hp])
  have ρ : radius r R p.1 = R := by rw [radius,hp,max_self]; ring
  rw [k,edge,radial,ρ]

private theorem outer_unique (hr : 0 < r) (big : r < R) (he : solid R ⊆ e.source)
    (simple : Function.Injective g) {D : C(P,M)} (out : ∀ p, D p ∈ exterior e R)
    (p q : P) (hp : 1 / 2 < (p.1 : ℝ))
    (eq : extend D e r R g p = extend D e r R g q) : p = q := by
  have hx : radial g r R p ∈ inside R :=
    (inside_iff _).mpr ((norm_radial hr big g p).trans_lt (radius_outer big hp))
  rw [extend, ite_eq_right hp.not_ge, extend] at eq
  split at eq
  · exact False.elim (out _ ⟨_,hx,eq⟩)
  · rename_i notle
    exact radial_inj hr big simple hp (lt_of_not_ge notle)
      (e.injOn (radial_source hr big he g p) (radial_source hr big he g q) eq)

private theorem before_edge [T2Space M] (hr : 0 < r) (big : r < R) (he : solid R ⊆ e.source)
    (g : C(Circle,T)) {D : C(P,M)} (out : ∀ p, D p ∈ exterior e R)
    (p : P) (ht : p.1 < 1) : extend D e r R g p ∈ interior (exterior e r) := by
  have incl : solid r ⊆ inside R :=
    fun x h => (inside_iff x).mpr ((solid_norm.mp h).trans_lt big)
  have sub : solid r ⊆ e.source := fun _ h =>
    he (solid_norm.mpr ((solid_norm.mp h).trans big.le))
  have closed : IsClosed (e '' solid r) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (e.continuousOn.mono sub)).isClosed
  have small : (e '' solid r)ᶜ ⊆ exterior e r :=
    compl_subset_compl.mpr (image_mono (prod_mono subset_rfl ball_subset_closedBall))
  apply interior_maximal small closed.isOpen_compl
  unfold extend
  split
  · exact fun h => out _ (image_mono incl h)
  · rintro ⟨x,hx,h⟩
    have eq := e.injOn (sub hx) (radial_source hr big he g p) h
    exact (radius_interior big ht).not_ge (by
      rw [← norm_radial hr big g p, ← eq]
      exact solid_norm.mp hx)

/-- Attach an embedded collar between any two distinct positive radii. -/
theorem of_bounds_between [T2Space M] (hr : 0 < r) (big : r < R) (he : solid R ⊆ e.source)
    (simple : Function.Injective g) (b : Bounds g e R) : Collared g e r := by
  obtain ⟨D,h0,out,edge⟩ := b
  have f1 (z : Circle) : extend D e r R g (1,z) = e (atRadius r (g z)) := by
    have eq : radius r R 1 = r := by norm_num [radius]
    norm_num [extend,radial,eq]
  have inner := before_edge hr big he g out
  refine ⟨⟨_,continuous_extend hr big he edge⟩, ?_, ?_, f1, inner, outer_unique hr big he simple out⟩
  · intro z
    have eq : fast 0 = 0 := Subtype.ext (by norm_num [fast])
    change extend D e r R g (0,z) = extend D e r R g (0,1)
    simpa [extend,eq] using h0 z
  · rintro ⟨t,z⟩
    rcases lt_or_eq_of_le (show t ≤ 1 from t.property.2) with lt | eq
    · exact interior_subset (inner (t,z) lt)
    · subst t
      change extend D e r R g (1,z) ∈ _
      rw [f1]
      exact wall_outside hr
        (fun _ h => he (solid_norm.mpr ((solid_norm.mp h).trans big.le))) _

/-- Specialization to the original half-radius construction. -/
theorem of_bounds [T2Space M] (hr : 0 < r) (he : solid r ⊆ e.source)
    (simple : Function.Injective g) (b : Bounds g e r) : Collared g e (r / 2) :=
  of_bounds_between (half_pos hr) (half_lt_self hr) he simple b

theorem Collared.bounds (c : Collared g e r) : Bounds g e r := by
  obtain ⟨F,h0,out,h1,_,_⟩ := c
  exact ⟨F,h0,out,h1⟩

/-- A closed subannulus of the separated collar is embedded. -/
theorem collar_embedding [T2Space M] {F : C(P,M)}
    (unique : ∀ p q : P, 1 / 2 < (p.1 : ℝ) → F p = F q → p = q)
    {a : ℝ} (ha : 1 / 2 < a) :
    IsClosedEmbedding (fun p : {p : P | a ≤ (p.1 : ℝ)} => F p) := by
  have closed : IsClosed {p : P | a ≤ (p.1 : ℝ)} :=
    isClosed_le continuous_const continuous_fst.subtype_val
  let _ : CompactSpace {p : P | a ≤ (p.1 : ℝ)} :=
    isCompact_iff_compactSpace.mp closed.isCompact
  exact (F.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun p q h => Subtype.ext (unique p q (ha.trans_le p.property) h))

theorem existence {e : OpenPartialHomeomorph X S3} (hr : 0 < r)
    (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    ∃ k : ℤ, Function.Injective (sectionCurve k) ∧ Essential (sectionCurve k) ∧
      Collared (sectionCurve k) e (r / 2) := by
  obtain ⟨k,inj,ess,b⟩ := HKLongitude.existence hr he h
  exact ⟨k,inj,ess,of_bounds hr he inj b⟩

/-- Compactness of the solid tube and openness of the chart supply the
    larger radius internally. The resulting collar ends at the given radius. -/
theorem existence_same {e : OpenPartialHomeomorph X S3} (hr : 0 < r)
    (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    ∃ k : ℤ, Function.Injective (sectionCurve k) ∧ Essential (sectionCurve k) ∧
      Collared (sectionCurve k) e r := by
  obtain ⟨R,big,subR,_⟩ := room_beyond hr he
  obtain ⟨k,inj,ess,b⟩ := HKLongitude.existence (hr.trans big) subR h
  exact ⟨k,inj,ess,of_bounds_between hr big subR inj b⟩

end HKProperFill

