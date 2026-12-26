import MyMathProject.TopologyPilot.HKTileGeometry
import Mathlib.Data.ZMod.Basic

/-!
# Assigning actual endpoints of normal arcs to global vertices

A local edge receives an order from the orientation of the global edge.
Only the order matters. Coherence of the orientations excludes a cyclic
chain of gluings that takes an edge to itself backwards.
-/

namespace HKTile
noncomputable section
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

structure Orientation (P : Triangulation t) where
  forward : Fin t → Vertex → Vertex → Bool
  reverse : ∀ i u v, u ≠ v → forward i u v = !(forward i v u)
  preserved : ∀ g ∈ P.pairs, ∀ u v, u ≠ v → u ≠ g.src.2 → v ≠ g.src.2 →
    forward g.src.1 u v = forward g.dst.1 (g.perm u) (g.perm v)

def localEdge (i : Fin t) (u v : Vertex) (h : u ≠ v) : Edge t :=
  if hlt : u < v then (i,⟨(u,v),hlt⟩) else (i,⟨(v,u),lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩)

theorem localEdge_fst (i : Fin t) (u v : Vertex) (h : u ≠ v) :
    (localEdge i u v h).1 = i := by unfold localEdge; split <;> rfl

theorem localEdge_swap (i : Fin t) (u v : Vertex) (h : u ≠ v) :
    localEdge i u v h = localEdge i v u h.symm := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · simp [localEdge,hlt,hlt.not_gt]
  · simp [localEdge,hgt,hgt.not_gt]

theorem edgePiece_swap (k : Fin 7) (u v : Vertex) :
    edgePiece k u v = edgePiece k v u := by simp [edgePiece,eq_comm]

theorem edge_ne {k : Fin 7} {u v : Vertex} (h : edgePiece k u v = 1) : u ≠ v := by
  rintro rfl
  simp [edgePiece] at h

theorem localEdge_piece (i : Fin t) (u v : Vertex) (h : u ≠ v) (k : Fin 7) :
    edgePiece k (localEdge i u v h).2.val.1 (localEdge i u v h).2.val.2 =
      edgePiece k u v := by
  unfold localEdge
  split
  · rfl
  · exact edgePiece_swap _ _ _

abbrev Cross (x : Coord t → ℕ) (e : Edge t) := Occurrences (edgeCoeff e) x

theorem cross_spec {e : Edge t} (a : Cross x e) :
    (host a).1.1 = e.1 ∧ edgePiece (host a).1.2 e.2.val.1 e.2.val.2 = 1 := by
  have h := a.2.1.isLt
  unfold edgeCoeff edgePiece at h
  change a.1.1 = e.1 ∧ edgePiece a.1.2 e.2.val.1 e.2.val.2 = 1
  unfold edgePiece
  split at h
  · split at h <;> simp_all
  · exact (Nat.not_lt_zero _ h).elim

def makeCross (d : Discs x) (i : Fin t) (u v : Vertex)
    (h : u ≠ v) (hi : d.1.1 = i) (he : edgePiece d.1.2 u v = 1) :
    Cross x (localEdge i u v h) :=
  ⟨d.1, ⟨0, by simp [edgeCoeff,localEdge_fst,hi,localEdge_piece,he]⟩, d.2⟩

def edgeStart (O : Orientation P) (e : Edge t) : Vertex :=
  if O.forward e.1 e.2.val.1 e.2.val.2 then e.2.val.1 else e.2.val.2

def crossPos (O : Orientation P) (e : Edge t) (a : Cross x e) : ℝ :=
  depth (host a) (edgeStart O e)

theorem crossPos_injective (hc : compatible x) (O : Orientation P) (e : Edge t) :
    Function.Injective (crossPos (x := x) O e) := by
  intro a b h
  obtain ⟨ia,ha⟩ := cross_spec a
  obtain ⟨ib,hb⟩ := cross_spec b
  have hp : Function.Injective (host (x := x) (a := edgeCoeff e)) := by
    apply host_injective
    intro c
    unfold edgeCoeff edgePiece
    split
    · split <;> decide
    · decide
  apply hp
  unfold crossPos edgeStart at h
  split at h
  · exact sheet_unique hc (ia.trans ib.symm)
      ((edgeAt_mem_iff _ _ _ _).mpr ⟨ha,rfl⟩) ((edgeAt_mem_iff _ _ _ _).mpr ⟨hb,h⟩)
  · rw [edgePiece_swap] at ha hb
    exact sheet_unique hc (ia.trans ib.symm)
      ((edgeAt_mem_iff _ _ _ _).mpr ⟨ha,rfl⟩) ((edgeAt_mem_iff _ _ _ _).mpr ⟨hb,h⟩)

section Rank
variable {α β : Type} [Fintype α] [Fintype β]

def below (f : α → ℝ) (a : α) : Finset α := Finset.univ.filter fun b => f b < f a

theorem below_lt {f : α → ℝ} {a b : α} (h : f a < f b) :
    (below f a).card < (below f b).card := by
  apply Finset.card_lt_card
  constructor
  · exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans h⟩
  · intro hs
    have hz := hs (show a ∈ below f b from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp hz).2

def belowIndex (f : α → ℝ) (a : α) : Fin (Fintype.card α) :=
  ⟨(below f a).card, Finset.card_lt_card ⟨Finset.subset_univ _, by
    intro hs
    exact lt_irrefl _ (Finset.mem_filter.mp (hs (Finset.mem_univ a))).2⟩⟩

theorem below_bijective {f : α → ℝ} (hf : Function.Injective f) :
    Function.Bijective (belowIndex f) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
  refine ⟨?_,rfl⟩
  intro a b hab
  have h : (below f a).card = (below f b).card := congrArg Fin.val hab
  rcases lt_trichotomy (f a) (f b) with hh|hh|hh
  · exact ((below_lt hh).ne h).elim
  · exact hf hh
  · exact ((below_lt hh).ne h.symm).elim

theorem below_congr {f : α → ℝ} {g : β → ℝ} (e : α ≃ β)
    (he : ∀ a b, g (e a) < g (e b) ↔ f a < f b) (a : α) :
    (below g (e a)).card = (below f a).card := by
  rw [← Finset.card_map (s := below f a) e.toEmbedding]
  apply congrArg Finset.card
  ext b
  obtain ⟨b,rfl⟩ := e.surjective b
  simp [below,he]
end Rank

def crossRank (hc : compatible x) (O : Orientation P) (e : Edge t) :
    Cross x e ≃ Fin (Fintype.card (Cross x e)) :=
  Equiv.ofBijective _ (below_bijective (crossPos_injective hc O e))

abbrev Rep (P : Triangulation t) := {r : Edge t // r ∈ edgeReps P}

def representative (P : Triangulation t) (e : Edge t) : Rep P :=
  ⟨Classical.choose (edgeReps_transversal P e).exists,
    (Classical.choose_spec (edgeReps_transversal P e).exists).1⟩

theorem representative_eqv (P : Triangulation t) (e : Edge t) :
    SameEdge P e (representative P e).val :=
  (Classical.choose_spec (edgeReps_transversal P e).exists).2

theorem crossCard_eq (hm : Matches P x) {e e' : Edge t} (h : SameEdge P e e') :
    Fintype.card (Cross x e) = Fintype.card (Cross x e') := by
  rw [card_occurrences,card_occurrences,edge_weight_eq hm h]

def vertexAt (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (e : Edge t) (a : Cross x e) : Vertices P x :=
  ⟨representative P e, (crossRank hc O (representative P e).val).symm
    (Fin.cast (crossCard_eq hm (representative_eqv P e)) (crossRank hc O e a))⟩

def cornerV (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (d : Discs x) (u v : Vertex) (he : edgePiece d.1.2 u v = 1) : Vertices P x :=
  vertexAt hc hm O (localEdge d.1.1 u v (edge_ne he))
    (makeCross d d.1.1 u v (edge_ne he) rfl he)

theorem arc_edge {f : Face t} {u : Vertex} (a : Arcs x f u) (v : Vertex)
    (hv : v ≠ f.2) (huv : u ≠ v) : edgePiece (host a).1.2 u v = 1 :=
  ((edgeAt_mem_iff _ _ _ _).mp (hits_sheet huv hv a)).1

def arcV (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    {f : Face t} {u : Vertex} (a : Arcs x f u) (v : Vertex)
    (hv : v ≠ f.2) (huv : u ≠ v) : Vertices P x :=
  cornerV hc hm O (host a) u v (arc_edge a v hv huv)

theorem arcV_eq_cornerV (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    {f : Face t} {u : Vertex} (a : Arcs x f u) (v : Vertex)
    (hv : v ≠ f.2) (huv : u ≠ v) :
    arcV hc hm O a v hv huv = cornerV hc hm O (host a) u v (arc_edge a v hv huv) := rfl

def arcValue (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) {f : Face t} {u : Vertex} (a : Arcs x f u) : ZMod 2 :=
  ∑ v : Vertex, if he : v ≠ f.2 ∧ u ≠ v then c (arcV hc hm O a v he.1 he.2) else 0

def discValue (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x) (f u : Vertex) : ZMod 2 :=
  if ha : arcPiece d.1.2 f u = 1 then
    arcValue hc hm O c (arcOf d (d.1.1,f) u rfl ha) else 0

end
end HKTile
