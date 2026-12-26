import MyMathProject.TopologyPilot.HKTileGeometry
import MyMathProject.TopologyPilot.HKLink
import MyMathProject.TopologyPilot.HKConnect

/-!
# Separation of the innermost layer of triangles

If every triangle occurs, the first copy at each corner maps to a first
copy on every adjacent face. Consequently a *connected ordered* surface
containing that layer consists of that layer alone. No one-vertex
assumption is needed for this direction of the argument.
-/
namespace HKLayer
open HKTile HKSearch HKConnect HKUpper
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

def First (d : Discs x) : Prop := d.1.2.val < 4 ∧ d.2.val = 0

theorem exists_first (h : triangleCoeff t ≤ x) (f : Face t) (u : Vertex) (hn : u ≠ f.2) :
    ∃ a : Arcs x f u, First (host a) := by
  let k : Fin 7 := ⟨u.val, by omega⟩
  have h₁ : 1 ≤ x (f.1,k) := by simpa [triangleCoeff,k,u.isLt] using h (f.1,k)
  let d : Discs x := ⟨(f.1,k),⟨0,h₁⟩⟩
  refine ⟨arcOf d f u rfl ?_,u.isLt,rfl⟩
  simp [arcPiece,d,k,u.isLt,hn]

theorem first_le {f : Face t} {u : Vertex} (a b : Arcs x f u)
    (ha : First (host a)) : mark a ≤ mark b := by
  by_cases hb : (host b).1.2.val < 4
  · have same : (host a).1 = (host b).1 := by
      refine Prod.ext ((arc_spec a).1.trans (arc_spec b).1.symm) (Fin.ext ?_)
      have eq : ∀ (k : Fin 7) (i j : Vertex),
          k.val < 4 → arcPiece k i j = 1 → k.val = j.val := by decide
      exact (eq _ _ _ ha.1 (arc_spec a).2).trans (eq _ _ _ hb (arc_spec b).2).symm
    have hfrac : fraction (host a).2 ≤ fraction (host b).2 := by
      unfold fraction
      simp only [same,ha.2,Nat.cast_zero,zero_add]
      exact div_le_div_of_nonneg_right (by simp) (by positivity)
    have ta := triangle_arc_side _ _ _ ha.1 (arc_spec a).2
    have tb := triangle_arc_side _ _ _ hb (arc_spec b).2
    simp only [mark,depth,ta,tb,ite_true,level,ite_eq_left ha.1,ite_eq_left hb]
    linarith
  · have hq := quad_level (d:=host b) (le_of_not_gt hb)
    have hm := mark_triangle (a:=a) ha.1
    have : 1/3 < mark b := by unfold mark depth; split <;> linarith
    linarith

theorem first_iff (h : triangleCoeff t ≤ x) (hc : compatible x) {f : Face t}
    {u : Vertex} (a : Arcs x f u) :
    First (host a) ↔ ∀ b : Arcs x f u, ¬ mark b < mark a := by
  constructor
  · exact fun ha b => not_lt_of_ge (first_le a b ha)
  · intro hb
    obtain ⟨b,hb'⟩ := exists_first h f u (arc_ne (arc_spec a).2)
    exact (mark_injective hc ((le_of_not_gt (hb b)).antisymm (first_le b a hb'))) ▸ hb'

theorem step (h : triangleCoeff t ≤ x) (hc : compatible x) (hm : Matches P x)
    {u v : Discs x} (k : Step (P:=P) (x:=x) (orderedPair hc hm) u v) :
    First u ↔ First v := by
  rcases k with ⟨g,hg,i,a,rfl,rfl⟩
  change First (host a) ↔ First (host (orderedPair hc hm g hg i a))
  rw [first_iff h hc,first_iff h hc]
  constructor
  · intro s b
    obtain ⟨w,rfl⟩ := (orderedPair hc hm g hg i).surjective b
    exact mt (orderedPair_lt hc hm g hg i w a).mp (s w)
  · exact fun s b => mt (orderedPair_lt hc hm g hg i b a).mpr (s _)

theorem connected_link (h : triangleCoeff t ≤ x) (hc : compatible x) (hm : Matches P x)
    (hp : Connected (P:=P) (x:=x) (orderedPair hc hm)) : x = triangleCoeff t := by
  obtain ⟨⟨⟨i,_⟩,_⟩⟩ := hp.1
  obtain ⟨a,ha⟩ := exists_first h (i,0) 1 (by change (1 : Vertex) ≠ 0; decide)
  have all (u v : Discs x) (e : Relation.EqvGen (Step (P:=P) (x:=x) (orderedPair hc hm)) u v) :
      First u ↔ First v := by
    induction e with
    | rel _ _ k => exact step h hc hm k
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  refine le_antisymm (fun j => ?_) h
  by_contra! he
  have h₁ := (all _ _ (hp.2 (host a) ⟨j,⟨triangleCoeff t j,he⟩⟩)).mp ha
  change j.2.val < 4 ∧ triangleCoeff t j = 0 at h₁
  simp [triangleCoeff,h₁.1] at h₁

theorem nonpositive {U : Row t} (hu : eulerCoeff P ≤ U)
    (hs : ∀ j : Coord t, j.2.val < 4 → ∃ d w, Verifies P U j d w)
    (hc : compatible x) (hm : Matches P x)
    (hp : Connected (P:=P) (x:=x) (orderedPair hc hm))
    (hb : ¬ HKBoundary.Coboundary P x) : cellEuler P x ≤ 0 := by
  by_contra! hpos
  exact hb ((connected_link (all_triangles hu hs hm hpos) hc hm hp).symm ▸ cob_link P)

end HKLayer