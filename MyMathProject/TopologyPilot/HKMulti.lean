import MyMathProject.TopologyPilot.HKMultiLayer
import MyMathProject.TopologyPilot.HKMarkedHaken

/-!
# Geometric exclusion of triangular normal surfaces

Move each triangle linearly to the vertex it surrounds. The displacement
depends on the triangle, so the domain of the homotopy is the normal
surface. Ordered face identifications respect this map, and any point
lying on a free face stays on that face. The construction works even when
only some corners of a tetrahedron carry triangles.
-/
noncomputable section
namespace HKMulti
open HKTile HKTile.Straight HKTile.Word HKSearch HKRecognized
open HKPolygon HKIncidence unitInterval Set Topology
open scoped Classical

variable {t : ℕ} {P : Triangulation t} {x : Vec t}

/-- Vertex surrounded by a triangle. Only the triangle cases will be used. -/
def tip (d : Discs x) : Vertex := (template d.1.2).a

theorem Pure.tip_arc (h : Pure x) {f : Face t} {u : Vertex} (a : Arcs x f u) :
    tip (host a) = u := by
  have fact : ∀ (k : Fin 7) (i j : Vertex),
      k.val < 4 → arcPiece k i j = 1 → (template k).a = j := by decide
  exact fact _ _ _ (h.triangle (host a)) (arc_spec a).2

/-- In each tetrahedron the homotopy is straight-line interpolation. -/
def move (s : I) (p : Discs x × Disk) : Fin t × Tetra :=
  ((put x p).1, ⟨fun v => (1 - (s : ℝ)) * (put x p).2.val v +
      (s : ℝ) * edgeAt (tip p.1) (tip p.1) 0 v, by
    have h := (put x p).2.property
    have k := simplex_edgeAt (tip p.1) (tip p.1) le_rfl zero_le_one
    refine ⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (h.1 v))
      (mul_nonneg s.property.1 (k.1 v)),?_⟩
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h.2,k.2]
    ring⟩)

theorem continuous_move (hc : compatible x) :
    Continuous fun z : I × (Discs x × Disk) => move z.1 z.2 := by
  have cp := (put_closedEmbedding hc).continuous.comp
    (continuous_snd : Continuous (Prod.snd : I × (Discs x × Disk) → _))
  have cs := continuous_subtype_val.comp
    (continuous_fst : Continuous (Prod.fst : I × (Discs x × Disk) → _))
  apply cp.fst.prodMk
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have ct : Continuous (fun d : Discs x => edgeAt (tip d) (tip d) 0 v) :=
    continuous_of_discreteTopology
  exact ((continuous_const.sub cs).mul ((continuous_apply v).comp
    (continuous_subtype_val.comp cp.snd))).add (cs.mul (ct.comp continuous_snd.fst))

theorem Pure.move_face (h : Pure x) (s : I) (p : Discs x × Disk) (v : Vertex)
    (hv : (put x p).2.val v = 0) : (move s p).2.val v = 0 := by
  obtain ⟨u,a,ha⟩ := exists_arc p (p.1.1.1,v) rfl hv
  have ne : v ≠ tip p.1 := by
    rw [← ha,h.tip_arc a]
    exact (arc_ne (arc_spec a).2).symm
  simp [move,edgeAt,ne,hv]

variable (h : Pure x) (hc : compatible x) (hm : Matches P x)

include h in
theorem tip_along (j : Half P x) (r : I) :
    tip (along hc hm j r).1 = (halfArc (orderedPair hc hm) j).2.1 := by
  rw [(along_geometry hc hm j r).1]
  exact h.tip_arc _

include h in
theorem move_match (s : I) (e : Interior P x) (r : I) :
    FaceMap (P.pairs.get e.1)
      (move s (along hc hm (.inl (.inl e)) r)) (move s (along hc hm (.inr e) r)) := by
  have a := along_match hc hm e r
  refine ⟨a.1,a.2.1,h.move_face s _ _ a.2.2.1,?_⟩
  intro v
  simp only [move,a.2.2.2,tip_along h hc hm,halfArc,firstArc,edgeAt,
    Equiv.apply_eq_iff_eq]

include h in
theorem move_along (s : I) (j : Half P x) (r : I) :
    Quot.mk (Link P) (move s (along hc hm j r)) =
      Quot.mk (Link P) (move s (along hc hm (.inl (label j)) r)) := by
  cases j with
  | inl => rfl
  | inr e =>
    exact (Quot.sound (r := Link P) ⟨_,List.get_mem P.pairs e.1,move_match h hc hm s e r⟩).symm

include h in
theorem move_respects (s : I) :
    Descent.Respect (HKPolygon.Gluing (words hc hm)) (Link P) (move s) := by
  rintro p q ⟨e,r,hp,hq⟩
  obtain ⟨i,hi,rfl⟩ := mem_along hc hm p e r hp
  obtain ⟨j,hj,rfl⟩ := mem_along hc hm q e r hq
  rw [move_along h hc hm s i r,move_along h hc hm s j r,hi,hj]

def retract (s : I) : Surface hc hm → Ambient P :=
  Descent.descend (move_respects h hc hm s)

theorem continuous_retract :
    Continuous fun z : I × Surface hc hm => retract h hc hm z.1 z.2 := by
  apply (isQuotientMap_quot_mk (r := HKPolygon.Gluing (words hc hm))).continuous_lift_prod_right
  exact continuous_quot_mk.comp (continuous_move hc)

theorem start (a : Surface hc hm) : retract h hc hm 0 a = embed hc hm a := by
  induction a using Quot.inductionOn with
  | _ p =>
    change Quot.mk (Link P) (move 0 p) = Quot.mk (Link P) (put x p)
    refine congrArg (Quot.mk (Link P)) (Prod.ext rfl (Subtype.ext ?_))
    funext i
    simp [move]

theorem finish (a : Surface hc hm) :
    retract h hc hm 1 a ∈ HKTile.Straight.vertices P := by
  induction a using Quot.inductionOn with
  | _ p =>
    refine ⟨p.1.1.1,tip p.1,?_⟩
    change vertexPoint P p.1.1.1 (tip p.1) = Quot.mk (Link P) (move 1 p)
    refine congrArg (Quot.mk (Link P)) (Prod.ext rfl (Subtype.ext ?_))
    funext i
    simp [move]

theorem stays (s : I) (a : Surface hc hm)
    (ha : embed hc hm a ∈ HKTile.Straight.boundary P) :
    retract h hc hm s a ∈ HKTile.Straight.boundary P := by
  induction a using Quot.inductionOn with
  | _ p =>
    obtain ⟨b,hb,v,hv,hf⟩ := ha
    obtain ⟨q,hq,he⟩ := (saturated hc hm).lift (a := put x p) (b := b) hb.symm p rfl
    subst b
    rw [he]
    exact ⟨move s q,rfl,v,hv,h.move_face s q v hf⟩

end HKMulti
end

noncomputable section
namespace HKMulti
open HKTile HKTile.Straight HKSearch HKRecognized HKDisk.Tube HKSpace HKExterior
open HKHaken HKCriterion HKPresentation Set Topology unitInterval

variable {t : ℕ} {P : Triangulation t} {x : Vec t}
    {e : OpenPartialHomeomorph X S3} {r : ℝ}

/-- Every torus loop carried by a triangular normal surface is null-homotopic
on the boundary torus itself. The loop need not be simple. -/
theorem null_loop (C : Chart P e r) (h : Pure x) (hc : compatible x) (hm : Matches P x)
    {γ : C(Circle,T)} (sub : e '' (atRadius r '' range γ) ⊆ piece C hc hm) :
    ContinuousMap.Homotopic γ (model 0 0) := by
  have level (z : Circle) := C.source (level_mem C.positive.le (γ z))
  have lift (z : Circle) : ∃ a : Surface hc hm,
      into C (embed hc hm a) = e (atRadius r (γ z)) :=
    sub ⟨_,⟨_,mem_range_self z,rfl⟩,rfl⟩
  choose y eq using lift
  have cy : Continuous y := by
    apply ((emb_into C).comp (embed_closedEmbedding hc hm).isEmbedding).continuous_iff.mpr
    rw [show (into C ∘ embed hc hm) ∘ y = fun z => e (atRadius r (γ z)) from funext eq]
    exact e.continuousOn.comp_continuous (by unfold atRadius; fun_prop) level
  have wall_y (z : Circle) : embed hc hm (y z) ∈ HKTile.Straight.boundary P := by
    apply (C.faces _).mp
    change into C _ ∈ _
    rw [eq]
    exact ⟨_,(wall_iff _).mpr (by simp [atRadius,abs_of_pos C.positive]),rfl⟩
  let f (b : I × Circle) := retract h hc hm b.1 (y b.2)
  have cf : Continuous f :=
    (continuous_retract h hc hm).comp (continuous_fst.prodMk (cy.comp continuous_snd))
  have wall_f (b : I × Circle) : into C (f b) ∈ e.target ∧ ‖(e.symm (into C (f b))).2‖ = r := by
    obtain ⟨v,hv,hv'⟩ := (C.faces (f b)).mpr (stays h hc hm b.1 _ (wall_y b.2))
    change e v = into C _ at hv'
    have val := (wall_iff _).mp hv
    have src := C.source ((solid_iff _).mpr val.le)
    rw [← hv',e.left_inv src]
    exact ⟨e.map_source src,val⟩
  let g (a : HKTile.Straight.Ambient P) : T :=
    ((e.symm (into C a)).1,phase (e.symm (into C a)).2)
  let G (b : I × Circle) := g (f b)
  have cg : Continuous G := by
    have cp := e.symm.continuousOn.comp_continuous ((emb_into C).continuous.comp cf)
      (fun b => (wall_f b).1)
    exact cp.fst.prodMk (continuous_phase cp.snd
      (fun b => norm_ne_zero_iff.mp (by rw [(wall_f b).2]; exact C.positive.ne')))
  have vf : (HKTile.Straight.vertices P).Finite := by
    refine (finite_range (fun a : Fin t × Vertex => vertexPoint P a.1 a.2)).subset ?_
    rintro _ ⟨i,v,rfl⟩
    exact ⟨(i,v),rfl⟩
  have same (z : Circle) : G (1,z) = G (1,1) := by
    have endmap : Continuous fun u : Circle => G (1,u) :=
      cg.comp (continuous_const.prodMk continuous_id)
    exact isPreconnected_univ.constant_of_mapsTo (vf.image g).isDiscrete endmap.continuousOn
      (fun u _ => ⟨_,finish h hc hm (y u),rfl⟩) (mem_univ z) (mem_univ 1)
  let b := ContinuousMap.const Circle (G (1,1))
  have hb : ContinuousMap.Homotopic γ b := by
    refine ⟨⟨⟨G,cg⟩,?_,same⟩⟩
    intro z
    change g (retract h hc hm 0 (y z)) = γ z
    unfold g
    rw [start,eq,e.left_inv (level z)]
    refine Prod.ext rfl (Circle.ext ?_)
    have hr : ‖(atRadius r (γ z)).2‖ = r := by simp [atRadius,abs_of_pos C.positive]
    rw [phase_coe (norm_ne_zero_iff.mp (hr.symm ▸ C.positive.ne')),hr]
    simp [atRadius,C.positive.ne']
  let path := PathConnectedSpace.somePath (G (1,1)) ((1,1) : T)
  refine hb.trans ⟨⟨⟨fun a => path a.1,path.continuous.comp continuous_fst⟩,
    fun _ => path.source,?_⟩⟩
  intro z
  change path 1 = (z^(0 : ℤ),z^(0 : ℤ))
  rw [zpow_zero,path.target]

/-- Even a single essential loop on the wall suffices. No slope or marking
appears in this property of the normal surface. -/
def Carries (C : Chart P e r) (x : Vec t) : Prop :=
  ∃ a : Admissible P x, Joined a.2.1 a.1 ∧ 0 < cellEuler P x ∧
    ∃ γ : C(Circle,T), Essential γ ∧ e '' (atRadius r '' range γ) ⊆ piece C a.2.1 a.1

theorem carries_of_candidate (C : Chart P e r) (hx : Candidate C x) : Carries C x := by
  obtain ⟨k,a,hj,_,hs,γ,_,he,w⟩ := hx
  refine ⟨a,hj,by rw [hs]; decide,γ,
    (HKPeriods.essential_iff w).mpr (.inl one_ne_zero),?_⟩
  rw [← he]
  exact inter_subset_left

theorem not_pure (C : Chart P e r) (hx : Carries C x) : ¬ Pure x := by
  obtain ⟨a,_,_,_,ess,sub⟩ := hx
  exact fun h => ess (null_loop C h a.2.1 a.1 sub)

theorem no_triangles_only (C : Chart P e r) (hx : Candidate C x) : ¬ Pure x :=
  not_pure C (carries_of_candidate C hx)

/-- Supply the original least-weight hypothesis from the finite test.
The argument applies to every connected candidate, regardless of weight. -/
theorem exclusion (C : Chart P e r) (pass : check P = true) : Exclusion C := by
  rintro x ⟨_,a,hj,_⟩ _
  exact clean pass a.2.1 a.1 hj

/-- A passing finite test promotes any such surface to a basic certificate. -/
theorem accept (C : Chart P e r) (pass : check P = true) (hx : Carries C x) :
    HKBoundary.recognize P = true := by
  have hq := not_pure C hx
  obtain ⟨a,j,s,_⟩ := hx
  exact (positive_iff C.orient pass).mpr ⟨x,a,j,s,hq⟩

theorem no_essential (C : Chart P e r) (pass : check P = true)
    (result : HKBoundary.recognize P = false) : ¬ ∃ x, Carries C x := by
  rintro ⟨x,hx⟩
  have h := accept C pass hx
  simp [result] at h

theorem no_longitude (C : Chart P e r) (pass : check P = true)
    (result : HKBoundary.recognize P = false) : ¬ ∃ x, Candidate C x := by
  rintro ⟨x,hx⟩
  exact no_essential C pass result ⟨x,carries_of_candidate C hx⟩

/-- No prescribed longitude has to survive a normalisation. It suffices to
obtain some connected positive normal surface carrying an essential loop. -/
def NormalizeAny (C : Chart P e r) : Prop :=
  (∃ k, Embedded e r (HKLongitude.sectionCurve k)) → ∃ x, Carries C x

theorem normalize_any (C : Chart P e r) (reg : Normalize C) : NormalizeAny C := by
  rintro ⟨k,hk⟩
  obtain ⟨x,hx⟩ := reg k hk
  exact ⟨x,carries_of_candidate C ⟨k,hx⟩⟩

theorem negative (C : Chart P e r) (dehn : Dehn e r) (reg : NormalizeAny C)
    (pass : check P = true) (result : HKBoundary.recognize P = false) :
    ¬ Unknot (e '' core) :=
  fun h => no_essential C pass result (reg (longitude_embedded C.positive C.source dehn h))

theorem checked (C : Chart P e r) (m : HKPeriods.Marking P)
    (periods : PeriodLaw C m) (flat : Flat C) (classify : TorusClassification)
    (dehn : Dehn e r) (reg : NormalizeAny C) (pass : check P = true) :
    HKBoundary.recognize P = true ↔ Unknot (e '' core) := by
  refine ⟨HKCriterion.sound C m periods flat classify,fun h => ?_⟩
  obtain ⟨x,hx⟩ := reg (longitude_embedded C.positive C.source dehn h)
  exact accept C pass hx

end HKMulti
end
