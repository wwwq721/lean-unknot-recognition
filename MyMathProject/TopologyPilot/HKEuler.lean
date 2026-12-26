import MyMathProject.TopologyPilot.HKCells
import MyMathProject.TopologyPilot.HKDescent

/-!
# Euler bound for a fundamental normal vector

The only local regularity needed here is a choice of edge directions
respected by the face maps. There is no assumption on the genus of the
boundary, the Euler characteristic, or the outcome of disc recognition.
-/

namespace HKEuler
noncomputable section
open HKTile HKSearch HKConnect HKIncidence HKCells HKDescent
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

theorem on_both (p : Pairing P x) (w : ArcFun x) (con : Consistent p w)
    (h : getEdges P w = 0) (f : Face t) (u : Vertex) (a : Arcs x f u) : w f u a = 0 := by
  by_cases hf : f ∈ boundaryFaces P
  · exact congrFun h (.inr ⟨⟨f,hf⟩,u,a⟩)
  simp only [boundaryFaces,Finset.mem_filter,Finset.mem_univ,true_and,not_not,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hf
  obtain ⟨g,hg,e⟩ := hf
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  rcases e with rfl | rfl
  · exact congrFun h (.inl ⟨i,u,a⟩)
  · obtain ⟨v,rfl⟩ := (P.pairs.get i).perm.surjective u
    obtain ⟨b,rfl⟩ := (p _ (List.get_mem P.pairs i) v).surjective a
    rw [← con]
    exact congrFun h (.inl ⟨i,v,b⟩)

variable (hc : compatible x) (hm : Matches P x) (O : Orientation P)

theorem primal_const (hp : Connected (P:=P) (x:=x) (orderedPair hc hm))
    (c : Vertices P x → B) (h : primal hc hm O c = 0) :
    ∀ u v, c u = c v := by
  have zero := on_both (P:=P) (x:=x) (orderedPair hc hm) (vals hc hm O c)
    (arcValue_glue hc hm O c) h
  have all (d : Discs x) (f u : Vertex) : discValue hc hm O c d f u = 0 := by
    unfold discValue
    split
    · exact zero _ _ _
    · rfl
  choose z hz using fun d => disc_constant hc hm O c d (all d)
  have step : ∀ u v, Step (P:=P) (x:=x) (orderedPair hc hm) u v → z u = z v := by
    rintro _ _ ⟨g,hg,u,a,rfl,rfl⟩
    have ex : ∀ i j : Vertex, ∃ k : Vertex, k ≠ i ∧ j ≠ k := by decide
    obtain ⟨v,hv,huv⟩ := ex g.src.2 u
    have eq := congrArg c (arcV_glue hc hm O g hg u a v hv huv)
    rw [arcV_eq_cornerV, arcV_eq_cornerV, hz, hz] at eq
    exact eq
  intro u v
  obtain ⟨d,i,j,he,rfl⟩ := cornerV_surj hc hm O u
  obtain ⟨e,k,l,hf,rfl⟩ := cornerV_surj hc hm O v
  rw [hz,hz]
  exact constant_on_copies _ hp z step d e

theorem orthogonal (c : Vertices P x → B) (b : Discs x → B) :
    (∑ e, dual (P:=P) (x:=x) (orderedPair hc hm) b e * primal hc hm O c e) = 0 := by
  refine (incidence (P:=P) (x:=x) (orderedPair hc hm) b (vals hc hm O c)
    (arcValue_glue hc hm O c)).trans ?_
  refine (total_reindex hc hm O c b).trans ?_
  simp only [discValue_sum,mul_zero,Finset.sum_const_zero]

theorem bound (O : Orientation P) : Bound P := by
  intro y hy hb
  have h := hy.1
  have hp := basic_connected hy (orderedPair h.2.1 h.1)
  have hle := HKRank.le_one (primal h.2.1 h.1 O) (dual (P:=P) (x:=y) (orderedPair h.2.1 h.1))
    (primal_const h.2.1 h.1 O hp) (difference_inj _ hp hb) (orthogonal h.2.1 h.1 O)
  unfold cellEuler
  rw [card_edges] at hle
  omega

theorem recognize_clean (O : Orientation P) :
    HKBoundary.recognize P = true ↔
      ∃ x, Admissible P x ∧ DiscData P x ∧ Clean P x :=
  clean_iff (bound O)

end
end HKEuler