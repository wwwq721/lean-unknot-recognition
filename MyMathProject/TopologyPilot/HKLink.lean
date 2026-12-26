import MyMathProject.TopologyPilot.HKUpper

/-! The all-vertex link, and a criterion excluding every positive basic witness. -/
namespace HKUpper
open HKTile HKSearch HKBoundary
variable {t : ℕ}

theorem arc_link (f : Face t) (v : Vertex) :
    eval (arcCoeff f v) (triangleCoeff t) = if v = f.2 then 0 else 1 := by
  have loc : ∀ u v : Vertex, (∑ k : Fin 7, arcPiece k u v *
      (if k.val < 4 then 1 else 0)) = (if v = u then 0 else 1) := by decide
  unfold eval
  rw [Fintype.sum_prod_type, Finset.sum_eq_single f.1]
  · simpa only [arcCoeff,triangleCoeff,ite_true] using loc f.2 v
  · intro i _ hi
    simp [arcCoeff,hi]
  · simp

theorem match_link (P : Triangulation t) : Matches P (triangleCoeff t) := by
  intro g _ u
  simp only [arc_link,← g.opposite,g.perm.injective.eq_iff]

theorem cob_link (P : Triangulation t) : Coboundary P (triangleCoeff t) := by
  refine ⟨fun _ => false,fun _ _ _ _ => rfl,?_⟩
  intro f _ u v h hu hv
  let e : Edge t := (f.1,⟨(u,v),h⟩)
  rw [edge_eval e f rfl hu hv,arc_link,arc_link]
  change false = decide (((if u = f.2 then 0 else 1 : ℕ) +
    (if v = f.2 then 0 else 1)) % 2 = 1)
  simp [hu,hv]

theorem link_ne_zero (t : ℕ) [NeZero t] : triangleCoeff t ≠ 0 := by
  intro h
  have h0 : 1 = (0 : ℕ) := congrFun h (0,0)
  exact one_ne_zero h0

theorem reject_links [NeZero t] {P : Triangulation t} {U : Row t} (hu : eulerCoeff P ≤ U)
    (hs : ∀ j : Coord t, j.2.val < 4 → ∃ d w, Verifies P U j d w) :
    HKBoundary.recognize P = false :=
  reject hu hs (match_link P) (link_ne_zero t) (cob_link P)

end HKUpper