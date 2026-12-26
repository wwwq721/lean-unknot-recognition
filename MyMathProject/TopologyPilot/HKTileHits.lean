import MyMathProject.TopologyPilot.HKTileEmbedding
import Mathlib.Data.Set.Card

/-!
# Actual intersections of the embedded normal surface with open edges

The open edges are subsets of the ambient tetrahedral quotient. A chain of
face maps transports an ordered pair of endpoints without changing the
parameter. A coherent edge orientation rules out a return with reversed
endpoints. We count *points* of the intersection, including for edges whose
two endpoints are identified.

For the edge-weight convention see Burton, *Computational topology and
normal surfaces*, https://people.smp.uq.edu.au/BenjaminBurton/papers/burton12-gts.pdf.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}
open Set

abbrev InteriorParam := ↥(Set.Ioo (0 : ℝ) 1)

def localPoint (a : Edge t) (s : InteriorParam) : Fin t × Tetra :=
  (a.1,⟨edgeAt a.2.val.1 a.2.val.2 s,simplex_edgeAt _ _ s.property.1.le s.property.2.le⟩)

def edgePoint (P : Triangulation t) (a : Edge t) (s : InteriorParam) : Ambient P :=
  Quot.mk (Link P) (localPoint a s)

def carrier (P : Triangulation t) (a : Edge t) : Set (Ambient P) :=
  range (edgePoint P a)

/-- Track both the ordered endpoints and the affine parameter through gluing. -/
def Transports (P : Triangulation t) (p q : Fin t × Tetra) : Prop :=
  ∀ (u v : Vertex) (h : u ≠ v) (s : InteriorParam), p.2.val = edgeAt u v s →
    ∃ (i j : Vertex) (k : i ≠ j), q.2.val = edgeAt i j s ∧
      SameEdge P (localEdge p.1 u v h) (localEdge q.1 i j k) ∧
      ∀ O : Orientation P, O.forward p.1 u v = O.forward q.1 i j

theorem Transports.refl (P : Triangulation t) (p : Fin t × Tetra) : Transports P p p :=
  fun u v h _ he => ⟨u,v,h,he,.refl _,fun _ => rfl⟩

theorem Transports.trans {p q r : Fin t × Tetra}
    (hp : Transports P p q) (hq : Transports P q r) : Transports P p r := by
  intro u v h s he
  obtain ⟨i,j,k,h₁,h₂,h₃⟩ := hp u v h s he
  obtain ⟨b,c,d,h₄,h₅,h₆⟩ := hq i j k s h₁
  exact ⟨b,c,d,h₄,.trans _ _ _ h₂ h₅,fun O => (h₃ O).trans (h₆ O)⟩

theorem transport_link {p q : Fin t × Tetra} (h : Link P p q) :
    Transports P p q ∧ Transports P q p := by
  obtain ⟨g,hg,he⟩ := h
  constructor
  · intro u v huv s hs
    have hz := he.2.2.1
    rw [hs,edge_zero _ _ _ s.property] at hz
    refine ⟨g.perm u,g.perm v,g.perm.injective.ne huv,?_,?_,?_⟩
    · funext z
      obtain ⟨i,rfl⟩ := g.perm.surjective z
      rw [he.2.2.2,hs]
      simp [edgeAt]
    · rw [he.1,he.2.1]
      exact paired_edge g hg hz.1.symm hz.2.symm huv
    · rw [he.1,he.2.1]
      exact fun O => O.preserved g hg _ _ huv hz.1.symm hz.2.symm
  · intro u' v' huv' s hs
    obtain ⟨u,rfl⟩ := g.perm.surjective u'
    obtain ⟨v,rfl⟩ := g.perm.surjective v'
    have huv : u ≠ v := fun e => huv' (congrArg g.perm e)
    have hp : p.2.val = edgeAt u v s := by
      funext z
      rw [← he.2.2.2,hs]
      simp [edgeAt]
    have hz := he.2.2.1
    rw [hp,edge_zero _ _ _ s.property] at hz
    refine ⟨u,v,huv,hp,?_,?_⟩
    · rw [he.1,he.2.1]
      exact .symm _ _ (paired_edge g hg hz.1.symm hz.2.symm huv)
    · rw [he.1,he.2.1]
      exact fun O => (O.preserved g hg _ _ huv hz.1.symm hz.2.symm).symm

theorem transport_eq {p q : Fin t × Tetra} (h : Quot.mk (Link P) p = Quot.mk (Link P) q) :
    Transports P p q := by
  have e := Quot.eqvGen_exact h
  clear h
  suffices Transports P p q ∧ Transports P q p from this.1
  induction e with
  | rel _ _ h => exact transport_link h
  | refl => exact ⟨.refl _ _,.refl _ _⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ⟨ih.1.trans ik.1,ik.2.trans ih.2⟩

theorem edgeAt_pair {u v i j : Vertex} (hij : i ≠ j)
    (s r : InteriorParam) (h : edgeAt u v s = edgeAt i j r) :
    (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  have h₁ : i = u ∨ i = v := by
    by_contra! hn
    have hm := (edge_zero u v i s.property).mpr hn
    rw [h,edge_zero _ _ _ r.property] at hm
    exact hm.1 rfl
  have h₂ : j = u ∨ j = v := by
    by_contra! hn
    have hm := (edge_zero u v j s.property).mpr hn
    rw [h,edge_zero _ _ _ r.property] at hm
    exact hm.2 rfl
  grind

theorem local_standard (a : Edge t) (h : a.2.val.1 ≠ a.2.val.2) :
    localEdge a.1 a.2.val.1 a.2.val.2 h = a := by
  simp [localEdge,a.2.property]

theorem edgePoint_eq {a b : Edge t} {s r : InteriorParam}
    (h : edgePoint P a s = edgePoint P b r) : SameEdge P a b ∧
      (a = b → Orientation P → s = r) := by
  obtain ⟨i,j,k,hq,he,ho⟩ := transport_eq (P := P)
    (p := localPoint a s) (q := localPoint b r) h _ _ a.2.property.ne s rfl
  change edgeAt b.2.val.1 b.2.val.2 r = edgeAt i j s at hq
  change SameEdge P (localEdge a.1 _ _ _) (localEdge b.1 _ _ _) at he
  change ∀ O : Orientation P, O.forward a.1 _ _ = O.forward b.1 i j at ho
  rw [local_standard a] at he
  rcases edgeAt_pair k r s hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [local_standard b] at he
    refine ⟨he,fun _ _ => Subtype.ext ?_⟩
    have hz := congrFun hq b.2.val.2
    simpa [edgeAt,b.2.property.ne.symm] using hz.symm
  · rw [localEdge_swap,local_standard b] at he
    refine ⟨he,?_⟩
    rintro rfl O
    have hz := (ho O).symm.trans (O.reverse a.1 _ _ a.2.property.ne)
    cases hb : O.forward a.1 a.2.val.2 a.2.val.1 <;> simp [hb] at hz

theorem edgePoint_injective (O : Orientation P) (a : Edge t) :
    Function.Injective (edgePoint P a) :=
  fun _ _ h => (edgePoint_eq h).2 rfl O

theorem carrier_disjoint {a b : Edge t} (h : ¬ SameEdge P a b) :
    Disjoint (carrier P a) (carrier P b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s,rfl⟩ ⟨r,hr⟩
  exact h (edgePoint_eq hr.symm).1

/-- A point whose other barycentric coordinates vanish lies on the named
edge. The case u=v also describes a vertex. -/
theorem simplex_on_edge {p : Point} (hp : Simplex p) (u v : Vertex)
    (h : ∀ w, w ≠ u → w ≠ v → p w = 0) : p = edgeAt u v (p v) := by
  have hs : ∑ w ∈ ({u,v} : Finset Vertex), p w = 1 := by
    rw [← hp.2]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro w _ hw
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    exact h w hw.1 hw.2
  by_cases huv : u = v
  · subst v
    simp at hs
    funext w
    by_cases hw : w = u
    · simp [hw,edgeAt,hs]
    · simp [edgeAt,hw,h w hw hw]
  · simp [huv] at hs
    funext w
    by_cases hw : w = u
    · simp [edgeAt,hw,huv]
      linarith
    by_cases hv : w = v
    · simp [edgeAt,hv,Ne.symm huv]
    · simp [edgeAt,hw,hv,h w hw hv]

theorem initial_swap (d : Discs x) (u v : Vertex) (h : edgePiece d.1.2 u v = 1) :
    initial d v u = initial d u v := by
  rw [initial,depth_opposite h,edgeAt_flip]
  rfl

theorem corner_at (d : Discs x) (u v : Vertex) (h : edgePiece d.1.2 u v = 1) :
    ∃ z : HKPolygon.Disk, (chart d z).val = initial d u v ∧ place d z = shifted d u v := by
  obtain ⟨j,hj⟩ := boundaryFrame_covers _ _ _ h
  let a := boundaryFrame d.1.2 j
  let z := HKPolygon.mark (sideCount d.1.2) ((j.val : ℝ) + ((0 : I) : ℝ))
  have ho : (chart d z).val = initial d a.u a.v := by
    dsimp only [z]
    rw [chart_side d j.val j.isLt 0]
    exact arcAt_zero _ _ _ _
  have hn : place d z = shifted d a.u a.v := by
    dsimp only [z]
    rw [place_side d j.val j.isLt 0]
    funext w
    simp [segment,a]
  refine ⟨z,?_⟩
  rcases hj with ⟨hu,hv⟩|⟨hu,hv⟩ <;> subst u v
  · exact ⟨ho,hn⟩
  · rw [← initial_swap _ _ _ h,shifted_swap]
    exact ⟨ho,hn⟩

theorem placed_edge (d : Discs x) (z : HKPolygon.Disk) {u v : Vertex} {s : ℝ}
    (h : place d z = edgeAt u v s) :
    edgePiece d.1.2 u v = 1 ∧ place d z = shifted d u v := by
  have hf := simplex_on_edge (chart d z).property.1 u v (by
    intro w hu hv
    apply (place_zero _ _ _).mp
    rw [h]
    simp [edgeAt,hu,hv])
  have hm := (chart d z).property
  rw [hf,edgeAt_mem_iff] at hm
  obtain ⟨y,hy,hp⟩ := corner_at d u v hm.1
  have he : z = y := by
    apply (chart d).injective
    apply Subtype.ext
    rw [hy,initial,← hm.2]
    exact hf
  exact ⟨hm.1,he.symm ▸ hp⟩

def vertexPoint (P : Triangulation t) (i : Fin t) (v : Vertex) : Ambient P :=
  Quot.mk (Link P) (i,⟨edgeAt v v 0,simplex_edgeAt _ _ le_rfl zero_le_one⟩)

def vertices (P : Triangulation t) : Set (Ambient P) :=
  {p | ∃ (i : Fin t) (v : Vertex), vertexPoint P i v = p}

variable (hc : compatible x) (hm : Matches P x)

theorem range_lift (p : Fin t × Tetra) (h : Quot.mk (Link P) p ∈ range (embed hc hm)) :
    ∃ z, put x z = p := by
  obtain ⟨w,hw⟩ := h
  induction w using Quot.inductionOn with
  | _ y =>
    obtain ⟨z,hz,_⟩ := (saturated hc hm).lift (a := put x y) (b := p) hw y rfl
    exact ⟨z,hz⟩

theorem avoids_vertices : Disjoint (range (embed hc hm)) (vertices P) := by
  rw [Set.disjoint_left]
  rintro _ h ⟨i,v,rfl⟩
  obtain ⟨z,hz⟩ := range_lift hc hm
    (i,⟨edgeAt v v 0,simplex_edgeAt _ _ le_rfl zero_le_one⟩) h
  have h₁ : place z.1 z.2 = edgeAt v v 0 :=
    congrArg (fun w : Fin t × Tetra => w.2.val) hz
  exact edge_ne (placed_edge _ _ h₁).1 rfl

/-- An individual intersection at its actual point of the quotient. -/
def crossing (P : Triangulation t) (a : Edge t) (d : Cross x a) : Ambient P :=
  edgePoint P a ⟨offset (host d) a.2.val.1 a.2.val.2,offset_bounds _ _ _⟩

theorem crossing_injective (hc : compatible x) (O : Orientation P) (a : Edge t) :
    Function.Injective (crossing (x := x) P a) := by
  intro b c h
  have he : offset (host b) a.2.val.1 a.2.val.2 = offset (host c) a.2.val.1 a.2.val.2 :=
    congrArg Subtype.val (edgePoint_injective O a h)
  obtain ⟨ib,hb⟩ := cross_spec b
  obtain ⟨ic,hc'⟩ := cross_spec c
  have hi := ib.trans ic.symm
  rcases lt_trichotomy (depth (host b) a.2.val.1) (depth (host c) a.2.val.1) with lt|eq|lt
  · exact ((offset_lt hi hb hc' lt).ne he).elim
  · apply cross_host_injective a
    exact sheet_unique hc hi ((edgeAt_mem_iff _ _ _ _).mpr ⟨hb,rfl⟩)
      ((edgeAt_mem_iff _ _ _ _).mpr ⟨hc',eq⟩)
  · exact ((offset_lt hi.symm hc' hb lt).ne he.symm).elim

theorem carrier_eq_range (a : Edge t) :
    carrier P a ∩ range (embed hc hm) = range (crossing (x := x) P a) := by
  ext q
  constructor
  · rintro ⟨⟨s,rfl⟩,h⟩
    obtain ⟨z,hz⟩ := range_lift hc hm (localPoint a s) h
    have hi : z.1.1.1 = a.1 := congrArg (fun w : Fin t × Tetra => w.1) hz
    have he : place z.1 z.2 = edgeAt a.2.val.1 a.2.val.2 s :=
      congrArg (fun w : Fin t × Tetra => w.2.val) hz
    obtain ⟨hc',hs⟩ := placed_edge _ _ he
    let d : Cross x a := ⟨z.1.1,⟨0,by simp [edgeCoeff,hi,hc']⟩,z.1.2⟩
    refine ⟨d,congrArg (Quot.mk (Link P)) ?_⟩
    exact Prod.ext rfl (Subtype.ext (hs.symm.trans he))
  · rintro ⟨d,rfl⟩
    obtain ⟨hi,he⟩ := cross_spec d
    obtain ⟨z,_,hs⟩ := corner_at (host d) _ _ he
    refine ⟨⟨_,rfl⟩,Quot.mk _ (host d,z),?_⟩
    rw [embed_mk]
    exact congrArg (Quot.mk (Link P)) (Prod.ext hi (Subtype.ext hs))

theorem carrier_finite (a : Edge t) : (carrier P a ∩ range (embed hc hm)).Finite := by
  rw [carrier_eq_range]
  exact Set.finite_range _

theorem carrier_ncard (O : Orientation P) (a : Edge t) :
    (carrier P a ∩ range (embed hc hm)).ncard = eval (edgeCoeff a) x := by
  rw [carrier_eq_range,Set.ncard_range_of_injective (crossing_injective hc O a),
    Nat.card_eq_fintype_card]
  exact card_occurrences _ _

def carriers (P : Triangulation t) (m : List (Edge t)) : Set (Ambient P) :=
  {z | ∃ a ∈ m, z ∈ carrier P a}

@[simp] theorem carriers_nil (P : Triangulation t) : carriers P [] = ∅ := by
  ext
  simp [carriers]

theorem carriers_cons (P : Triangulation t) (a : Edge t) (m : List (Edge t)) :
    carriers P (a::m) = carrier P a ∪ carriers P m := by
  ext
  simp [carriers,or_and_right,exists_or]

theorem carriers_finite (m : List (Edge t)) :
    (carriers P m ∩ range (embed hc hm)).Finite := by
  induction m with
  | nil => simp
  | cons a m ih =>
    rw [carriers_cons,Set.union_inter_distrib_right]
    exact (carrier_finite hc hm a).union ih

theorem carriers_ncard (O : Orientation P) (m : List (Edge t))
    (h : m.Pairwise fun a b => ¬ SameEdge P a b) :
    (carriers P m ∩ range (embed hc hm)).ncard = eval (meridianCoeff m) x := by
  rw [eval_meridian]
  induction m with
  | nil => simp
  | cons a m ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    have hd : Disjoint (carrier P a) (carriers P m) := by
      rw [Set.disjoint_left]
      rintro z hz ⟨b,hb,hz'⟩
      exact Set.disjoint_left.mp (carrier_disjoint (ha b hb)) hz hz'
    rw [carriers_cons,Set.union_inter_distrib_right,
      Set.ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
        (carrier_finite hc hm a) (carriers_finite hc hm m),
      carrier_ncard hc hm O a,ih ht,List.map_cons,List.sum_cons]

end
end HKTile.Straight
