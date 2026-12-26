import MyMathProject.TopologyPilot.HKMarkedHaken

/-!
# Haken recognition — local entry point

* HKStar.no_longitude and HKStar.negative give a stronger negative result
  when the finite auxiliary test passes. See HKStar.b5 for an application.
* HKEmbedded.general and HKEmbedded.correct concern the normal disk search.
* HKEmbedded.examples checks the specified one- and eight-tetrahedron pairings.
* HKHaken.conditional gives the unmarked criterion with geometric hypotheses.
* HKMarkedHaken.conditional uses a meridian and local transversality.
* HKBoundary.recognize P uses no marked edges. HKSearch.recognize P m
  uses a list of marked edges. P describes the triangulated exterior.
  Neither executable parses a knot diagram.
-/

/-!
Vertex links contract on the boundary. To handle self-identifications we
descend a single permutation-equivariant homotopy on the whole simplex.
At time one it collapses all corners with barycentric weight at least 2/3.
-/
noncomputable section
namespace HKStar
open HKTile HKTile.Straight unitInterval Set Topology
variable {t : ℕ} {P : Triangulation t}

def part (s : I) (p : Tetra) (i : Vertex) : ℝ :=
  (s : ℝ) * max 0 (3 * p.val i - 1)

def total (s : I) (p : Tetra) := ∑ i : Vertex, part s p i
def scale (s : I) (p : Tetra) := max 1 (total s p)
theorem scale_pos (s : I) (p : Tetra) : 0 < scale s p :=
  zero_lt_one.trans_le (le_max_left _ _)

def deform (s : I) (p : Tetra) : Tetra :=
  ⟨fun i => (part s p i + (scale s p - total s p) * p.val i) / scale s p, by
    constructor
    · exact fun i => div_nonneg (add_nonneg (mul_nonneg s.property.1 (le_max_left _ _))
        (mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (p.property.1 i))) (scale_pos s p).le
    · rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,p.property.2,mul_one,
        show ∑ i : Vertex, part s p i = total s p from rfl,add_sub_cancel,
        div_self (scale_pos s p).ne']⟩

theorem continuous_deform : Continuous fun z : I × Tetra => deform z.1 z.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h (i : Vertex) : Continuous fun z : I × Tetra => part z.1 z.2 i := by
    have hpi : Continuous fun z : I × Tetra => z.2.val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_const.max
      ((continuous_const.mul hpi).sub continuous_const))
  have k : Continuous fun z : I × Tetra => total z.1 z.2 := by
    exact continuous_finsetSum _ fun i _ => h i
  have l : Continuous fun z : I × Tetra => scale z.1 z.2 := continuous_const.max k
  exact ((h i).add ((l.sub k).mul ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_snd)))).div l (fun z => (scale_pos _ _).ne')

theorem starting (p : Tetra) : deform 0 p = p := by
  apply Subtype.ext
  funext i
  simp [deform,scale,total,part]

theorem face (s : I) (p : Tetra) {i : Vertex} (h : p.val i = 0) :
    (deform s p).val i = 0 := by
  norm_num [deform,part,h]

theorem commutes (s : I) {p q : Tetra} (e : Equiv.Perm Vertex)
    (h : ∀ i, q.val (e i) = p.val i) (i : Vertex) :
    (deform s q).val (e i) = (deform s p).val i := by
  have eq : total s q = total s p := by
    unfold total
    rw [← Equiv.sum_comp e (part s q)]
    simp only [part,h]
  simp only [deform,scale,eq,part,h]

theorem apex (p : Tetra) (i : Vertex) (h : 2/3 ≤ p.val i) :
    (deform 1 p).val = edgeAt i i 0 := by
  have hi : 1 ≤ part 1 p i := by
    change 1 ≤ (1 : ℝ) * max 0 (3 * p.val i - 1)
    rw [one_mul]
    exact le_max_of_le_right (by linarith)
  have zero (j : Vertex) (hne : j ≠ i) : part 1 p j = 0 := by
    have le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j,i} : Finset Vertex)) (fun k _ _ => p.property.1 k)
    rw [Finset.sum_pair hne,p.property.2] at le
    simp [part,max_eq_left (show 3 * p.val j - 1 ≤ 0 by linarith)]
  have ht : total 1 p = part 1 p i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ => zero j)
  have hp : 0 < part 1 p i := by linarith
  funext j
  simp only [deform,scale,ht,max_eq_right hi,sub_self,zero_mul,add_zero,edgeAt]
  by_cases hj : j = i
  · subst j
    simp [hp.ne']
  · simp [zero _ hj,hj]

def shift (s : I) (p : Fin t × Tetra) : Fin t × Tetra := (p.1,deform s p.2)

def deformQ (P : Triangulation t) (s : I) : Ambient P → Ambient P :=
  Quot.lift (fun p => Quot.mk (Link P) (shift s p)) (by
    rintro a b ⟨g,hg,h⟩
    exact Quot.sound ⟨g,hg,h.1,h.2.1,face _ _ h.2.2.1,commutes s g.perm h.2.2.2⟩)

theorem continuous_deformQ (P : Triangulation t) :
    Continuous fun z : I × Ambient P => deformQ P z.1 z.2 := by
  apply (isQuotientMap_quot_mk (r := Link P)).continuous_lift_prod_right
  exact continuous_quot_mk.comp (continuous_snd.fst.prodMk
    (continuous_deform.comp (continuous_fst.prodMk continuous_snd.snd)))

theorem start (p : Ambient P) : deformQ P 0 p = p := by
  induction p using Quot.inductionOn with
  | _ p => change Quot.mk (Link P) (p.1,deform 0 p.2) = _; rw [starting]

theorem stays (s : I) {p : Ambient P} (h : p ∈ boundary P) :
    deformQ P s p ∈ boundary P := by
  obtain ⟨q,rfl,i,hi,hz⟩ := h
  exact ⟨shift s q,rfl,i,hi,face _ _ hz⟩

end HKStar
end

noncomputable section
namespace HKStar
open HKTile HKTile.Straight HKPolygon unitInterval Set
variable {t : ℕ} {P : Triangulation t}

theorem triangle_info (d : Discs (triangleCoeff t)) :
    d.1.2.val < 4 ∧ d.2.val = 0 := by
  have h := d.2.isLt
  unfold triangleCoeff at h
  split_ifs at h <;> omega

theorem small_depth (d : Discs (triangleCoeff t)) (i : Vertex) :
    depth d i = if side d.1.2 i then 1/8 else 7/8 := by
  obtain ⟨ht,hz⟩ := triangle_info d
  unfold depth level fraction
  rw [ite_eq_left ht,hz]
  simp only [triangleCoeff,ite_eq_left ht]
  split <;> norm_num

theorem link_corner (d : Discs (triangleCoeff t)) (i j : Vertex)
    (hi : side d.1.2 i = true) (hj : side d.1.2 j = false) : 2/3 ≤ shifted d i j i := by
  have ne : i ≠ j := fun h => by subst j; simp_all
  have hzero : before d i j = 0 := by
    unfold before
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro a h
    obtain ⟨ha,lt⟩ := Finset.mem_filter.mp h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    rw [small_depth,small_depth,hi] at lt
    cases hs : side e.1.2 i <;> rw [hs] at lt <;> norm_num at lt
  let k : Fin 7 := ⟨j.val,by omega⟩
  let e : Discs (triangleCoeff t) := ⟨(d.1.1,k),⟨0,by simp [triangleCoeff,k]⟩⟩
  have ej : side e.1.2 j = true := by simp [e,k,side]
  have ei : side e.1.2 i = false := by
    have nm : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp [e,k,side,nm]
  have lt : depth e j < depth d j := by
    rw [small_depth,small_depth,ej,hj]
    norm_num
  have hl := before_lt (d := e) (e := d) rfl
    (show edgePiece e.1.2 j i = 1 by simp [edgePiece,ej,ei]) lt
  have lb : (1 : ℝ) ≤ before d j i := by exact_mod_cast (show 1 ≤ before d j i by omega)
  have up : offset d i j ≤ 1/3 := by
    unfold offset
    rw [hzero, Nat.cast_zero]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  simp [shifted,edgeAt,ne]
  linarith

theorem near (d : Discs (triangleCoeff t)) (z : Disk) :
    ∃ i, 2/3 ≤ place d z i := by
  have ht := (triangle_info d).1
  obtain ⟨ha,hb,hc,hd⟩ := template_sides d.1.2
  rw [decide_eq_false (by omega)] at hb
  have ab := link_corner d _ _ ha hb
  have ac := link_corner d _ _ ha hc
  have ad := link_corner d _ _ ha hd
  refine ⟨(template d.1.2).a,?_⟩
  obtain ⟨p,hp⟩ := (triangleToTile d ht).surjective (chart d z)
  rw [place,← hp,draw_triangle]
  have g := triWeights_good p
  unfold triAt mix
  linarith [mul_le_mul_of_nonneg_left ab g.a,mul_le_mul_of_nonneg_left ac g.b,
    mul_le_mul_of_nonneg_left ad g.c,mul_le_mul_of_nonneg_left ad g.d,g.sum]

theorem collapse (hc : compatible (triangleCoeff t)) (hm : Matches P (triangleCoeff t))
    {y : Ambient P} (hy : y ∈ range (embed hc hm)) : deformQ P 1 y ∈ vertices P := by
  obtain ⟨z,rfl⟩ := hy
  induction z using Quot.inductionOn with
  | _ a =>
    obtain ⟨i,h⟩ := near a.1 a.2
    refine ⟨a.1.1.1,i,congrArg (Quot.mk (Link P)) (Prod.ext rfl (Subtype.ext ?_))⟩
    exact (apex (put _ a).2 i h).symm

end HKStar
end

/-!
The boundary homotopy for a vertex link rules out longitudinal degree one.
No geometric parity law, marked edges, or classification of torus curves
is needed for this obstruction.
-/
noncomputable section
namespace HKStar
open HKTile HKTile.Straight HKDisk.Tube HKPresentation HKExterior HKSpace
open HKHaken HKCriterion HKSearch Set Topology unitInterval
variable {t : ℕ} {P : Triangulation t} {e : OpenPartialHomeomorph X S3}
    {r : ℝ} {C : Chart P e r}

theorem zero_degree (C : Chart P e r)
    (hc : compatible (triangleCoeff t)) (hm : Matches P (triangleCoeff t))
    {γ : C(Circle,T)} {p q : ℤ}
    (he : piece C hc hm ∩ e '' wall r = e '' (atRadius r '' range γ))
    (w : ContinuousMap.Homotopic γ (model p q)) : p = 0 := by
  have level (z : Circle) : atRadius r (γ z) ∈ e.source := by
    refine C.source ((solid_iff _).mpr ?_)
    simp [atRadius,abs_of_pos C.positive]
  have inside (z : Circle) : e (atRadius r (γ z)) ∈ piece C hc hm ∩ e '' wall r := by
    rw [he]
    exact ⟨_,⟨_,mem_range_self _,rfl⟩,rfl⟩
  have lift (z : Circle) : ∃ a : HKTile.Straight.Ambient P,
      a ∈ range (embed hc hm) ∧ into C a = e (atRadius r (γ z)) := by
    obtain ⟨a,h⟩ := (inside z).1
    exact ⟨_,mem_range_self a,h⟩
  choose y in_link eq using lift
  have cy : Continuous y := by
    apply (emb_into C).isInducing.continuous_iff.mpr
    rw [show into C ∘ y = fun z => e (atRadius r (γ z)) from funext eq]
    exact e.continuousOn.comp_continuous (by unfold atRadius; fun_prop) level
  have bywall (z : Circle) : y z ∈ HKTile.Straight.boundary P := by
    apply (C.faces _).mp
    change into C _ ∈ _
    rw [eq]
    exact (inside z).2
  let g (a : HKTile.Straight.Ambient P) := (e.symm (into C a)).1
  let f (b : I × Circle) := deformQ P b.1 (y b.2)
  have cf : Continuous f := (continuous_deformQ P).comp (continuous_fst.prodMk
    (cy.comp continuous_snd))
  have tgt (b : I × Circle) : into C (f b) ∈ e.target := by
    obtain ⟨v,hv,h⟩ := (C.faces (f b)).mpr (stays b.1 (bywall b.2))
    change e v = into C _ at h
    rw [← h]
    exact e.map_source (C.source ((solid_iff _).mpr ((wall_iff v).mp hv).le))
  let G (b : I × Circle) := g (f b)
  have cg : Continuous G :=
    (e.symm.continuousOn.comp_continuous ((emb_into C).continuous.comp cf) tgt).fst
  have vf : (vertices P).Finite := by
    refine (finite_range (fun a : Fin t × Vertex => vertexPoint P a.1 a.2)).subset ?_
    rintro _ ⟨i,v,rfl⟩
    exact ⟨(i,v),rfl⟩
  have same (z : Circle) : G (1,z) = G (1,1) := by
    have endmap : Continuous fun u : Circle => G (1,u) :=
      cg.comp (continuous_const.prodMk continuous_id)
    exact isPreconnected_univ.constant_of_mapsTo (vf.image g).isDiscrete endmap.continuousOn
      (fun u _ => ⟨_,collapse hc hm (in_link u),rfl⟩) (mem_univ z) (mem_univ 1)
  let π₁ : C(T,Circle) := ContinuousMap.fst
  let b := ContinuousMap.const Circle (G (1,1))
  have hw : ContinuousMap.Homotopic (power p) (π₁.comp γ) :=
    (ContinuousMap.Homotopic.refl π₁).comp w.symm
  have hb : ContinuousMap.Homotopic (π₁.comp γ) b := by
    refine ⟨⟨⟨G,cg⟩,?_,same⟩⟩
    intro z
    change (e.symm (into C (deformQ P 0 (y z)))).1 = (γ z).1
    rw [start,eq,e.left_inv (level z)]
    rfl
  let path := PathConnectedSpace.somePath (G (1,1)) (1 : Circle)
  have hz : ContinuousMap.Homotopic b (power 0) := by
    refine ⟨⟨⟨fun a => path a.1,path.continuous.comp continuous_fst⟩,fun _ => path.source,?_⟩⟩
    intro z
    change path 1 = z ^ (0 : ℤ)
    rw [zpow_zero,path.target]
  exact HKDegree.unique (hw.trans (hb.trans hz))

theorem no_link (C : Chart P e r) {x : Vec t} (h : Candidate C x) :
    ¬ triangleCoeff t ≤ x := by
  rintro hl
  obtain ⟨k,a,j,_,_,γ,_,he,w⟩ := h
  have eq := HKLayer.connected_link hl a.2.1 a.1 j
  subst x
  have bad := zero_degree C a.2.1 a.1 he w
  exact one_ne_zero bad

/-- Geometric exclusion of every connected normal longitudinal disk,
including those with arbitrarily large nonbasic coordinates. -/
theorem no_longitude (C : Chart P e r) (pass : HKEfficient.check P = true)
    (result : HKBoundary.recognize P = false) : ¬ ∃ x, Candidate C x := by
  rintro ⟨x,hx⟩
  have hl := no_link C hx
  obtain ⟨k,a,_,_,s,_⟩ := hx
  have yes := (HKEfficient.positive_iff C.orient pass).mpr ⟨x,a,by rw [s]; decide,hl⟩
  simp [result] at yes

/-- The negative branch requires no slopes supplied by the user. -/
theorem negative (C : Chart P e r) (dehn : Dehn e r) (reg : Normalize C)
    (pass : HKEfficient.check P = true) (result : HKBoundary.recognize P = false) :
    ¬ Unknot (e '' core) :=
  fun h => no_longitude C pass result (candidate_of_unknot C dehn reg h)

/-- On a triangulation passing the finite check, the unmarked positive
branch still needs the geometric interpretation of the boundary test.
Independence of the coordinate markings is not needed here. -/
theorem checked (C : Chart P e r) (m : HKPeriods.Marking P)
    (periods : PeriodLaw C m) (flat : Flat C) (classify : TorusClassification)
    (dehn : Dehn e r) (reg : Normalize C) (pass : HKEfficient.check P = true) :
    HKBoundary.recognize P = true ↔ Unknot (e '' core) := by
  refine ⟨HKCriterion.sound C m periods flat classify,fun h => ?_⟩
  cases hv : HKBoundary.recognize P with
  | true => rfl
  | false => exact (negative C dehn reg pass hv h).elim

theorem b5_no_longitude (C : Chart HKB5.P e r) : ¬ ∃ x, Candidate C x :=
  no_longitude C HKTests.b5Check HKB5.rejection.1

theorem b5 (C : Chart HKB5.P e r) (dehn : Dehn e r) (reg : Normalize C) :
    ¬ Unknot (e '' core) :=
  negative C dehn reg HKTests.b5Check HKB5.rejection.1

end HKStar
end

namespace HKPairings
open HKSpace HKDisk HKDisk.Tube HKTile HKSearch HKConnect HKRecognized
open HKPresentation HKCriterion HKMeridian HKExterior HKHaken HKMarkedHaken

/-- The 32 upper bounds work for all connected vectors, not just the basic ones. -/
theorem b5_link {x : Vec 8} (a : Admissible HKB5.P x) (j : Joined a.2.1 a.1)
    (s : 0 < cellEuler HKB5.P x) : x = triangleCoeff 8 :=
  HKLayer.connected_link
    (HKUpper.all_triangles HKB5.U_valid (fun i hi => ⟨_,_,HKB5.checked i hi⟩) a.1 s)
    a.2.1 a.1 j

/-- This rejection does not require the supplied edges to represent a meridian. -/
theorem b5_marked (m : List (Edge 8)) :
    HKSearch.recognize HKB5.P m = false ∧ ¬ HKMarked.Witness HKB5.P m := by
  have none : ¬ HKMarked.Witness HKB5.P m := by
    rintro ⟨x,a,j,_,s,h⟩
    rw [b5_link a j (by rw [s]; decide),HKMarked.link_hits] at h
    omega
  refine ⟨?_,none⟩
  cases h : HKSearch.recognize HKB5.P m with
  | false => rfl
  | true =>
    obtain ⟨x,b,u,s,o⟩ := HKSearch.recognize_iff.mp h
    exact (none ⟨x,b.1,basic_connected b _,u,s,o⟩).elim

variable {e : OpenPartialHomeomorph X S3} {r : ℝ}

/-- For the one-tetrahedron pairing, a marked positive result needs no Dehn
lemma or normalisation theorem. The geometric boundary conditions remain. -/
theorem solid_unknot {C : Chart HKExamples.solid e r}
    (mark : Marked C [HKExamples.a]) (tr : Crosses C)
    (flat : RegularDiscs C [HKExamples.a]) (classify : TorusClassification) :
    Unknot (e '' core) :=
  HKMarkedHaken.sound mark tr flat classify HKExamples.solid_test.2.2.2.1

end HKPairings

#check HKEmbedded.general
#check HKEmbedded.correct
#check HKMeridian.parity
#check HKMarkedHaken.conditional
#check HKHaken.conditional
#check HKStar.checked
#check HKStar.no_longitude
#check HKStar.b5
#check HKPairings.b5_marked
#check HKEmbedded.examples

-- Kernel computation on the small positive example and the free tetrahedron.
example : HKBoundary.recognize HKExamples.solid = true := HKTests.positive.1
example : HKBoundary.recognize HKExamples.ball = false := HKExamples.ball_test.2.2.2.2

-- The negative decision is obtained by replaying 32 integer certificates.
example : HKBoundary.recognize HKB5.P = false := HKB5.rejection.1