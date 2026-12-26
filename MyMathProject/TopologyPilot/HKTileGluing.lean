import MyMathProject.TopologyPilot.HKTileGeometry
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Piecewise linear gluing on the normal arcs and their incident edges

The marks on an oriented edge give a finite ordered graph in the unit square.
Joining consecutive marks constructs a homeomorphism. The graph construction
uses the actual intersection points, and so does not depend on a choice of
parameterization or a naming of the arcs.
-/

namespace HKTile
noncomputable section
open unitInterval

namespace PL

abbrev Nodes := Finset (ℝ × ℝ)

structure Regular (K : Nodes) : Prop where
  zero : ((0,0) : ℝ × ℝ) ∈ K
  one : ((1,1) : ℝ × ℝ) ∈ K
  bounds : ∀ p ∈ K, p.1 ∈ I ∧ p.2 ∈ I
  order : ∀ p ∈ K, ∀ q ∈ K, p.1 < q.1 ↔ p.2 < q.2

def blend (a b r : ℝ) := (1-r)*a + r*b

theorem blend_bounds {a b r : ℝ} (h : a ≤ b) (hr : r ∈ I) :
    a ≤ blend a b r ∧ blend a b r ≤ b := by
  unfold blend
  constructor
  · nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]

def Gap (K : Nodes) (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ ∀ a ∈ K, ¬ (p.1 < a.1 ∧ a.1 < q.1)

/-- A finite union of the closed straight segments between consecutive nodes.
Including a zero-length segment at a node handles degenerate subdivisions. -/
def Graph (K : Nodes) (x y : ℝ) : Prop :=
  ∃ p ∈ K, ∃ q ∈ K, Gap K p q ∧
    ∃ r ∈ I, x = blend p.1 q.1 r ∧ y = blend p.2 q.2 r

variable {K : Nodes}

theorem graph_node {p : ℝ × ℝ} (hp : p ∈ K) : Graph K p.1 p.2 := by
  refine ⟨p,hp,p,hp,⟨le_rfl,fun _ _ h => h.1.not_ge h.2.le⟩,
    0,unitInterval.zero_mem,?_⟩
  simp [blend]

theorem Regular.le (h : Regular K) {p q : ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K) :
    p.1 ≤ q.1 ↔ p.2 ≤ q.2 := by
  rw [← not_lt, ← not_lt, h.order q hq p hp]

theorem Regular.eq (h : Regular K) {p q : ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (he : p.1 = q.1) : p = q := by
  exact Prod.ext he (le_antisymm ((h.le hp hq).mp he.le) ((h.le hq hp).mp he.ge))

theorem Regular.exists_graph (h : Regular K) {x : ℝ} (hx : x ∈ I) :
    ∃ y ∈ I, Graph K x y := by
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (K.filter fun a => a.1 ≤ x)
    Prod.fst ⟨(0,0),Finset.mem_filter.mpr ⟨h.zero,hx.1⟩⟩
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image (K.filter fun a => x ≤ a.1)
    Prod.fst ⟨(1,1),Finset.mem_filter.mpr ⟨h.one,hx.2⟩⟩
  obtain ⟨hp',hpx⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq',hxq⟩ := Finset.mem_filter.mp hq
  have hgap : Gap K p q := by
    refine ⟨hpx.trans hxq, ?_⟩
    rintro a ha ⟨h₁,h₂⟩
    rcases le_total a.1 x with hle|hle
    · exact h₁.not_ge (hmax a (Finset.mem_filter.mpr ⟨ha,hle⟩))
    · exact h₂.not_ge (hmin a (Finset.mem_filter.mpr ⟨ha,hle⟩))
  rcases hgap.1.eq_or_lt with he|hlt
  · have hx' := le_antisymm (hxq.trans he.ge) hpx
    rw [hx']
    exact ⟨p.2,(h.bounds _ hp').2,graph_node hp'⟩
  let r := (x - p.1) / (q.1 - p.1)
  have hr : r ∈ I := ⟨div_nonneg (sub_nonneg.mpr hpx) (sub_nonneg.mpr hlt.le),
    (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
  have hy := blend_bounds ((h.le hp' hq').mp hgap.1) hr
  refine ⟨blend p.2 q.2 r, ⟨(h.bounds _ hp').2.1.trans hy.1,
    hy.2.trans (h.bounds _ hq').2.2⟩, p,hp',q,hq',hgap,r,hr,?_,rfl⟩
  have hr' : r * (q.1 - p.1) = x - p.1 := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  unfold blend
  linarith

theorem Regular.graph_lt (h : Regular K) {x y x' y' : ℝ}
    (h₁ : Graph K x y) (h₂ : Graph K x' y') (hxx : x < x') : y < y' := by
  obtain ⟨a,ha,b,hb,hgap,r,hr,rfl,rfl⟩ := h₁
  obtain ⟨c,hc,d,hd,hgap',s,hs,rfl,rfl⟩ := h₂
  have hx := blend_bounds hgap.1 hr
  have hx' := blend_bounds hgap'.1 hs
  have hab := (h.le ha hb).mp hgap.1
  have hcd := (h.le hc hd).mp hgap'.1
  have hy := blend_bounds hab hr
  have hy' := blend_bounds hcd hs
  rcases lt_trichotomy b.1 c.1 with hlt|he|hgt
  · exact hy.2.trans_lt (((h.order _ hb _ hc).mp hlt).trans_le hy'.1)
  · have e := h.eq hb hc he
    subst c
    rcases lt_or_eq_of_le hx.2 with hleft|hleft
    · have hr' : r < 1 := lt_of_le_of_ne hr.2 (by intro he; simp [blend,he] at hleft)
      have h₁ : a.1 < b.1 := hx.1.trans_lt hleft
      have hp := mul_pos (sub_pos.mpr hr') (sub_pos.mpr ((h.order _ ha _ hb).mp h₁))
      apply lt_of_lt_of_le _ hy'.1
      unfold blend
      linarith
    · have hright := hleft.symm.trans_lt hxx
      have hs' : 0 < s := lt_of_le_of_ne hs.1 (by intro he; simp [blend,←he] at hright)
      have h₁ : b.1 < d.1 := hright.trans_le hx'.2
      have hp := mul_pos hs' (sub_pos.mpr ((h.order _ hb _ hd).mp h₁))
      apply lt_of_le_of_lt hy.2
      unfold blend
      linarith
  · have had := hx.1.trans_lt (hxx.trans_le hx'.2)
    have e₁ : a = c := h.eq ha hc (le_antisymm
      (not_lt.mp (fun hh => hgap'.2 a ha ⟨hh,had⟩))
      (not_lt.mp (fun hh => hgap.2 c hc ⟨hh,hgt⟩)))
    have e₂ : b = d := h.eq hb hd (le_antisymm
      (not_lt.mp (fun hh => hgap.2 d hd ⟨had,hh⟩))
      (not_lt.mp (fun hh => hgap'.2 b hb ⟨hgt,hh⟩)))
    subst c d
    have hrs : r < s := by
      by_contra! hle
      have hp := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hgap.1)
      unfold blend at hxx
      linarith
    have hp := mul_pos (sub_pos.mpr hrs) (sub_pos.mpr ((h.order _ ha _ hb).mp had))
    unfold blend
    linarith

def reverse (K : Nodes) : Nodes := K.image Prod.swap

theorem Regular.reverse_good (h : Regular K) : Regular (reverse K) := by
  refine ⟨Finset.mem_image.mpr ⟨_,h.zero,rfl⟩, Finset.mem_image.mpr ⟨_,h.one,rfl⟩,?_,?_⟩
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (h.bounds _ hp).symm
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact (h.order _ hp _ hq).symm

theorem Regular.graph_swap (h : Regular K) {x y : ℝ} (hg : Graph K x y) :
    Graph (reverse K) y x := by
  obtain ⟨a,ha,b,hb,hgap,r,hr,hx,hy⟩ := hg
  refine ⟨a.swap, Finset.mem_image.mpr ⟨_,ha,rfl⟩,
    b.swap, Finset.mem_image.mpr ⟨_,hb,rfl⟩, ⟨(h.le ha hb).mp hgap.1, ?_⟩,r,hr,hy,hx⟩
  rintro z hz ⟨h₁,h₂⟩
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
  exact hgap.2 c hc ⟨(h.order _ ha _ hc).mpr h₁,(h.order _ hc _ hb).mpr h₂⟩

@[simp] theorem reverse_reverse : reverse (reverse K) = K := by
  simp [reverse, Finset.image_image, Function.comp_def]

theorem Regular.graph_unique (h : Regular K) {x y z : ℝ} (hy : Graph K x y)
    (hz : Graph K x z) : y = z := by
  rcases lt_trichotomy y z with hlt|he|hgt
  · exact (lt_irrefl x (h.reverse_good.graph_lt (h.graph_swap hy) (h.graph_swap hz) hlt)).elim
  · exact he
  · exact (lt_irrefl x (h.reverse_good.graph_lt (h.graph_swap hz) (h.graph_swap hy) hgt)).elim

def interp (h : Regular K) (x : I) : I :=
  ⟨Classical.choose (h.exists_graph x.2), (Classical.choose_spec (h.exists_graph x.2)).1⟩

theorem graph_interp (h : Regular K) (x : I) : Graph K x (interp h x) :=
  (Classical.choose_spec (h.exists_graph x.2)).2

theorem interp_strict (h : Regular K) : StrictMono (interp h) :=
  fun a b hab => h.graph_lt (graph_interp h a) (graph_interp h b) hab

theorem interp_surjective (h : Regular K) : Function.Surjective (interp h) := by
  intro y
  obtain ⟨x,hx,hr⟩ := h.reverse_good.exists_graph y.2
  have hg := h.reverse_good.graph_swap hr
  rw [reverse_reverse] at hg
  exact ⟨⟨x,hx⟩, Subtype.ext (h.graph_unique (graph_interp h _) hg)⟩

def iso (h : Regular K) : I ≃o I where
  toEquiv := Equiv.ofBijective (interp h) ⟨(interp_strict h).injective,interp_surjective h⟩
  map_rel_iff' := (interp_strict h).le_iff_le

def homeo (h : Regular K) : I ≃ₜ I := (iso h).toHomeomorph

theorem homeo_spec (h : Regular K) (x : I) : Graph K x (homeo h x) := graph_interp h x

theorem homeo_node (h : Regular K) {x : I} {y : ℝ} (hp : (x.val,y) ∈ K) :
    (homeo h x).val = y := h.graph_unique (homeo_spec h x) (graph_node hp)

theorem homeo_strict (h : Regular K) : StrictMono (homeo h) := interp_strict h

theorem homeo_zero (h : Regular K) : homeo h 0 = 0 :=
  Subtype.ext (homeo_node h h.zero)

theorem homeo_one (h : Regular K) : homeo h 1 = 1 :=
  Subtype.ext (homeo_node h h.one)

variable {α : Type} [Fintype α]

def nodes (f g : α → ℝ) : Nodes :=
  insert (0,0) (insert (1,1) (Finset.univ.image (fun a => (f a,g a))))

theorem mem_nodes (f g : α → ℝ) (p : ℝ × ℝ) :
    p ∈ nodes f g ↔ p = (0,0) ∨ p = (1,1) ∨ ∃ a, (f a,g a) = p := by simp [nodes]

theorem regular_nodes {f g : α → ℝ} (hf : ∀ a, 0 < f a ∧ f a < 1)
    (hg : ∀ a, 0 < g a ∧ g a < 1)
    (hord : ∀ a b, f a < f b ↔ g a < g b) : Regular (nodes f g) := by
  refine ⟨by simp [nodes], by simp [nodes], ?_, ?_⟩
  · intro p hp
    rcases (mem_nodes f g p).mp hp with rfl|rfl|⟨a,rfl⟩
    · exact ⟨unitInterval.zero_mem,unitInterval.zero_mem⟩
    · exact ⟨unitInterval.one_mem,unitInterval.one_mem⟩
    · exact ⟨⟨(hf a).1.le,(hf a).2.le⟩,⟨(hg a).1.le,(hg a).2.le⟩⟩
  · intro p hp q hq
    rcases (mem_nodes f g p).mp hp with rfl|rfl|⟨a,rfl⟩ <;>
      rcases (mem_nodes f g q).mp hq with rfl|rfl|⟨b,rfl⟩
    · rfl
    · rfl
    · exact iff_of_true (hf b).1 (hg b).1
    · rfl
    · rfl
    · exact iff_of_false (hf b).2.not_gt (hg b).2.not_gt
    · exact iff_of_false (hf a).1.not_gt (hg a).1.not_gt
    · exact iff_of_true (hf a).2 (hg a).2
    · exact hord a b

end PL

variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

def edgeNodes (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) (u v : Vertex) : PL.Nodes :=
  PL.nodes hitPos (fun z => hitPos (pairHits hc hm g hg u v z))

theorem edgeNodes_regular (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v) :
    PL.Regular (edgeNodes hc hm g hg u v) :=
  PL.regular_nodes hitPos_bounds (fun _ => hitPos_bounds _)
    (fun a b => (pairHits_lt hc hm g hg huv a b).symm)

/-- For an edge directed from u to v, interpolate between the matched
points in order. The endpoints are fixed in these coordinates. -/
def edgeGlue (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v) : I ≃ₜ I :=
  PL.homeo (edgeNodes_regular hc hm g hg huv)

theorem edgeGlue_strict (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v) :
    StrictMono (edgeGlue hc hm g hg huv) :=
  PL.homeo_strict _

theorem edgeGlue_linear (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v) (s : I) :
    PL.Graph (edgeNodes hc hm g hg u v) s (edgeGlue hc hm g hg huv s) :=
  PL.homeo_spec _ _

theorem hitPos_mem {f : Face t} {u v : Vertex} (z : Hits x f u v) : hitPos z ∈ I :=
  ⟨(hitPos_bounds z).1.le,(hitPos_bounds z).2.le⟩

theorem edgeGlue_hit (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v)
    (z : Hits x g.src u v) :
    (edgeGlue hc hm g hg huv ⟨hitPos z,hitPos_mem z⟩).val =
      hitPos (pairHits hc hm g hg u v z) := by
  apply PL.homeo_node
  exact (PL.mem_nodes _ _ _).mpr (.inr (.inr ⟨z,rfl⟩))

theorem mark_mem {f : Face t} {u : Vertex} (a : Arcs x f u) : mark a ∈ I :=
  ⟨(mark_bounds a).1.le,(mark_bounds a).2.le⟩

theorem edgeGlue_arc (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v)
    (a : Arcs x g.src u) :
    (edgeGlue hc hm g hg huv ⟨mark a,mark_mem a⟩).val =
      mark (orderedPair hc hm g hg u a) :=
  edgeGlue_hit hc hm g hg huv (.inl a)

def PL.flip (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, 1 - p.2)

theorem PL.flip_graph {K L : PL.Nodes} (h₁ : ∀ p ∈ K, PL.flip p ∈ L)
    (h₂ : ∀ p ∈ L, PL.flip p ∈ K) {s r : ℝ} (h : PL.Graph K s r) :
    PL.Graph L (1-s) (1-r) := by
  obtain ⟨a,ha,b,hb,hg,t,ht,rfl,rfl⟩ := h
  refine ⟨_,h₁ _ hb,_,h₁ _ ha, ⟨sub_le_sub_left hg.1 _,?_⟩, 1-t,
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_,?_⟩
  · rintro p hp ⟨h₃,h₄⟩
    apply hg.2 (PL.flip p) (h₂ _ hp)
    simp only [PL.flip] at h₃ h₄ ⊢
    constructor <;> linarith
  · simp only [PL.flip,PL.blend]; ring
  · simp only [PL.flip,PL.blend]; ring

theorem flip_node (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) (u v : Vertex)
    (p : ℝ × ℝ) (hp : p ∈ edgeNodes hc hm g hg u v) :
    PL.flip p ∈ edgeNodes hc hm g hg v u := by
  rw [edgeNodes,PL.mem_nodes] at hp ⊢
  rcases hp with rfl|rfl|⟨z,rfl⟩
  · exact .inr (.inl (by simp [PL.flip]))
  · exact .inl (by simp [PL.flip])
  rcases z with a|b
  · exact .inr (.inr ⟨.inr a,rfl⟩)
  · refine .inr (.inr ⟨.inl b, ?_⟩)
    change (mark b, mark (orderedPair hc hm g hg v b)) =
      (1-(1-mark b), 1-(1-mark (orderedPair hc hm g hg v b)))
    simp

/-- Orienting the same edge from the other end gives exactly the same
pointwise map after reversing both interval coordinates. -/
theorem edgeGlue_flip (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v) (s : I) :
    (edgeGlue hc hm g hg huv.symm ⟨1 - s.val, sub_nonneg.mpr s.2.2,
      sub_le_self _ s.2.1⟩).val = 1 - (edgeGlue hc hm g hg huv s).val := by
  apply (edgeNodes_regular hc hm g hg huv.symm).graph_unique
    (edgeGlue_linear hc hm g hg huv.symm _)
  exact PL.flip_graph (flip_node hc hm g hg _ _) (flip_node hc hm g hg _ _)
    (edgeGlue_linear hc hm g hg huv s)

theorem frame_target (g : Gluing t) {u v w : Vertex} (fr : Frame g.src.2 u v w) :
    Frame g.dst.2 (g.perm u) (g.perm v) (g.perm w) := by
  rw [← g.opposite]
  simpa [Frame] using fr

/-- The actual trace of one disc on the specified face, with the subspace topology. -/
abbrev ArcSet {f : Face t} {u : Vertex} (a : Arcs x f u) :=
  {p : Point // p ∈ sheet (host a) ∧ p f.2 = 0}

def traceParam {f : Face t} {u v w : Vertex} (fr : Frame f.2 u v w)
    (a : Arcs x f u) (r : I) : ArcSet a :=
  ⟨arcAt u v w (mark a) r, (face_segment fr (arc_spec a).2 _).mpr
    ⟨r,r.2.1,r.2.2,rfl⟩⟩

theorem traceParam_bijective {f : Face t} {u v w : Vertex} (fr : Frame f.2 u v w)
    (a : Arcs x f u) : Function.Bijective (traceParam fr a) := by
  constructor
  · intro r s h
    exact Subtype.ext (arcAt_injective fr (mark_bounds a).1 (congrArg Subtype.val h))
  · rintro ⟨p,hp⟩
    obtain ⟨r,hr,ht,hp'⟩ := (face_segment fr (arc_spec a).2 p).mp hp
    exact ⟨⟨r,hr,ht⟩,Subtype.ext hp'⟩

def traceHomeo {f : Face t} {u v w : Vertex} (fr : Frame f.2 u v w) (a : Arcs x f u) :
    I ≃ₜ ArcSet a :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (traceParam fr a)
    (traceParam_bijective fr a)) (by
      change Continuous (traceParam fr a)
      apply Continuous.subtype_mk
      apply continuous_pi
      intro z
      change Continuous (fun r : I => (1-(r:ℝ)) * edgeAt u v (mark a) z +
        (r:ℝ) * edgeAt u w (mark a) z)
      fun_prop)

/-- Affine identification of the two matched line segments. -/
def arcGlue (hc : compatible x) (hm : Matches P x) (g : Gluing t)
    (hg : g ∈ P.pairs) {u v w : Vertex} (fr : Frame g.src.2 u v w) (a : Arcs x g.src u) :
    ArcSet a ≃ₜ ArcSet (orderedPair hc hm g hg u a) :=
  (traceHomeo fr a).symm.trans
    (traceHomeo (frame_target g fr) (orderedPair hc hm g hg u a))

theorem arcGlue_linear (hc : compatible x) (hm : Matches P x) (g : Gluing t)
    (hg : g ∈ P.pairs) {u v w : Vertex} (fr : Frame g.src.2 u v w)
    (a : Arcs x g.src u) (r : I) :
    (arcGlue hc hm g hg fr a (traceHomeo fr a r)).val =
      arcAt (g.perm u) (g.perm v) (g.perm w) (mark (orderedPair hc hm g hg u a)) r := by
  rw [arcGlue, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

/-- The affine arc map agrees at both endpoints with the interpolated edge maps. -/
theorem arcGlue_endpoints (hc : compatible x) (hm : Matches P x) (g : Gluing t)
    (hg : g ∈ P.pairs) {u v w : Vertex} (fr : Frame g.src.2 u v w)
    (a : Arcs x g.src u) :
    (arcGlue hc hm g hg fr a (traceHomeo fr a 0)).val =
      edgeAt (g.perm u) (g.perm v) (edgeGlue hc hm g hg fr.2.2.2.1 ⟨mark a,mark_mem a⟩) ∧
    (arcGlue hc hm g hg fr a (traceHomeo fr a 1)).val =
      edgeAt (g.perm u) (g.perm w) (edgeGlue hc hm g hg fr.2.2.2.2.1 ⟨mark a,mark_mem a⟩) := by
  simp only [arcGlue_linear,edgeGlue_arc,show ((0 : I) : ℝ) = 0 from rfl,
    show ((1 : I) : ℝ) = 1 from rfl,
    arcAt_zero,arcAt_one,and_self]

end
end HKTile
