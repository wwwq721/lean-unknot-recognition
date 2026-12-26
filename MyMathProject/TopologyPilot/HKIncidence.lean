import MyMathProject.TopologyPilot.HKConnect
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Edges of the normal surface and its face incidence operator

Every internal edge is one source arc paired with its mate. A free
edge is an arc on a boundary face, counted once. We never identify
edges merely because they have the same endpoints.
-/
noncomputable section
namespace HKIncidence
open HKConnect HKTile HKSearch
abbrev B := ZMod 2
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

abbrev Interior (P : Triangulation t) (x : Vec t) :=
  (i : Fin P.pairs.length) × (v : Vertex) × Arcs x (P.pairs.get i).src v

abbrev Free (P : Triangulation t) (x : Vec t) :=
  (f : {q // q ∈ boundaryFaces P}) × (v : Vertex) × Arcs x f.val v

abbrev Edges (P : Triangulation t) (x : Vec t) := Interior P x ⊕ Free P x

theorem sum_get {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem card_inner (P : Triangulation t) (x : Vec t) :
    Fintype.card (Interior P x) = interiorCount P x := by
  simp only [Interior, Fintype.card_sigma, Arcs, Occurrences, Fintype.card_prod, Fintype.card_fin]
  exact sum_get P.pairs (fun g => faceCount x g.src)

theorem card_free (P : Triangulation t) (x : Vec t) :
    Fintype.card (Free P x) = eval (boundaryCoeff P) x := by
  rw [eval_boundary]
  simp only [Free, Fintype.card_sigma, Arcs, Occurrences, Fintype.card_prod, Fintype.card_fin]
  exact Finset.sum_attach (boundaryFaces P) (faceCount x)

theorem card_edges (P : Triangulation t) (x : Vec t) :
    Fintype.card (Edges P x) = interiorCount P x + eval (boundaryCoeff P) x := by
  rw [Fintype.card_sum,card_inner,card_free]

def mate (p : Pairing P x) (e : Interior P x) :
    Arcs x (P.pairs.get e.1).dst ((P.pairs.get e.1).perm e.2.1) :=
  p _ (List.get_mem _ _) _ e.2.2

def difference (p : Pairing P x) (c : Discs x → B) : Edges P x → B
  | .inl e => c (owner e.2.2) + c (owner (mate p e))
  | .inr e => c (owner e.2.2)

theorem constant_on_copies (p : Pairing P x) (hp : Connected p)
    (c : Discs x → B) (eq : ∀ u v, Step p u v → c u = c v) : ∀ u v, c u = c v := by
  intro u v
  have h := hp.2 u v
  induction h with
  | rel a b h => exact eq a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem difference_inj (p : Pairing P x) (hp : Connected p)
    (hb : 0 < boundary P x) (c : Discs x → B)
    (h : difference p c = 0) : c = 0 := by
  have eq : ∀ u v, Step p u v → c u = c v := by
    rintro _ _ ⟨g,hg,v,a,rfl,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact CharTwo.add_eq_zero.mp (congrFun h (.inl ⟨i,v,a⟩))
  have hc : 0 < Fintype.card (Free P x) := (card_free P x).symm ▸ hb
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hc
  funext u
  exact (constant_on_copies p hp c eq u (owner a.2.2)).trans (congrFun h (.inr a))

abbrev ArcFun (x : Vec t) := ∀ f : Face t, ∀ v : Vertex, Arcs x f v → B

def getEdges (P : Triangulation t) (w : ArcFun x) : Edges P x → B
  | .inl e => w _ _ e.2.2
  | .inr e => w _ _ e.2.2

def Consistent (p : Pairing P x) (w : ArcFun x) : Prop :=
  ∀ g (hg : g ∈ P.pairs) v (a : Arcs x g.src v), w _ _ a = w _ _ (p g hg v a)

theorem all_sides (P : Triangulation t) (w : Face t → B) :
    (∑ f, w f) = (∑ i : Fin P.pairs.length, (w (P.pairs.get i).src + w (P.pairs.get i).dst)) +
      ∑ f : {q // q ∈ boundaryFaces P}, w f.val := by
  have aux (l : List (Gluing t)) :
      (l.map (fun g => w g.src + w g.dst)).sum =
      ((l.flatMap fun g => [g.src,g.dst]).map w).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_assoc]
  let used := P.pairs.flatMap fun g => [g.src,g.dst]
  have hb : boundaryFaces P = Finset.univ \ used.toFinset := by
    ext f; simp [used,boundaryFaces]
  have attach : (∑ f : {q // q ∈ boundaryFaces P}, w f.val) =
      ∑ f ∈ boundaryFaces P, w f := Finset.sum_attach _ _
  rw [sum_get P.pairs (fun g => w g.src + w g.dst), aux, ← List.sum_toFinset w P.disjoint,
      attach, hb, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]

theorem incidence (p : Pairing P x) (c : Discs x → B) (w : ArcFun x)
    (h : Consistent p w) :
    (∑ e, difference p c e * getEdges P w e) =
      ∑ f : Face t, ∑ v : Vertex, ∑ a : Arcs x f v, c (owner a) * w f v a := by
  rw [all_sides P (fun f => ∑ v : Vertex, ∑ a : Arcs x f v, c (owner a) * w f v a),
    Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    let g := P.pairs.get i
    have hg : g ∈ P.pairs := List.get_mem _ _
    rw [Fintype.sum_sigma, ← Equiv.sum_comp g.perm (fun v =>
      ∑ a : Arcs x g.dst v, c (owner a) * w g.dst v a), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Equiv.sum_comp (p g hg v) (fun a => c (owner a) * w _ _ a),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change (c (owner a) + c (owner (p g hg v a))) * w _ _ a = _
    rw [add_mul,h g hg v a]
  · exact Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _

end HKIncidence
