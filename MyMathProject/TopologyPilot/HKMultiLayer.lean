import MyMathProject.TopologyPilot.HKEfficient

/-!
# Removing the links of individual vertices

See Burton, *Converting between quadrilateral and standard solution sets in
normal surface theory*, Definitions 2.3, 3.4 and Lemma 3.5
(https://arxiv.org/abs/0901.2629).

All statements here use the actual face pairing. A matching vector made of
triangles can cover just some of the local corners. If it occurs inside a
larger vector, the first copies over those corners are closed under ordered
gluing. This argument allows any number of vertices.
-/
namespace HKMulti
open HKTile HKSearch HKConnect HKRecognized HKBoundary HKDescent HKFinite
variable {t : ℕ} {P : Triangulation t} {x y : Vec t}

/-- Every quadrilateral coordinate vanishes. -/
def Pure (x : Vec t) : Prop := ∀ c : Coord t, 4 ≤ c.2.val → x c = 0

instance (x : Vec t) : Decidable (Pure x) := by unfold Pure; infer_instance

theorem Pure.triangle (h : Pure x) (d : Discs x) : d.1.2.val < 4 := by
  by_contra! hq
  exact (h d.1 hq).not_gt (Nat.zero_le _ |>.trans_lt d.2.isLt)

def corner (i : Fin t) (v : Vertex) : Coord t := (i,⟨v.val,by omega⟩)

theorem Pure.arc (h : Pure x) (f : Face t) {v : Vertex} (hv : v ≠ f.2) :
    eval (arcCoeff f v) x = x (corner f.1 v) := by
  unfold eval
  rw [Finset.sum_eq_single_of_mem (corner f.1 v) (Finset.mem_univ _)]
  · simp [arcCoeff,corner,arcPiece,hv]
  · rintro ⟨i,j⟩ _ hne
    by_cases hi : i = f.1
    · by_cases hj : j.val < 4
      · have hm : v.val ≠ j.val := fun he => hne (Prod.ext hi (Fin.ext he.symm))
        simp [arcCoeff,arcPiece,hi,hj,hm]
      · rw [h _ (le_of_not_gt hj),mul_zero]
    · simp [arcCoeff,hi]

theorem Pure.match_corner (h : Pure x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {v : Vertex} (hv : v ≠ g.src.2) :
    x (corner g.src.1 v) = x (corner g.dst.1 (g.perm v)) := by
  rw [← h.arc g.src hv,← h.arc g.dst (gluing_ne g hv),hm g hg v]

/-- Colour a local corner by the parity of the number of triangles there. -/
theorem Pure.coboundary (h : Pure x) (hm : Matches P x) : Coboundary P x := by
  refine ⟨fun v => decide (x (corner v.1 v.2) % 2 = 1), ?_, ?_⟩
  · intro g hg v hv
    dsimp only
    rw [h.match_corner hm g hg hv]
  · intro f _ u v huv hu hv
    dsimp only
    rw [edge_eval _ f rfl hu hv,h.arc f hu,h.arc f hv]
    generalize x (corner f.1 u) = a
    generalize x (corner f.1 v) = b
    by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha,hb] <;> omega

/-- The innermost copies on the support of a partial link. -/
def Selected (y : Vec t) (d : Discs x) := HKLayer.First d ∧ 0 < y d.1

private theorem corner_eq {f : Face t} {u : Vertex} (a : Arcs x f u)
    (ht : (host a).1.2.val < 4) : (host a).1 = corner f.1 u := by
  refine Prod.ext (arc_spec a).1 (Fin.ext ?_)
  have h := (arc_spec a).2
  simp [arcPiece,arc_ne h,ht] at h
  exact h.symm

private theorem selected_iff (hc : compatible x) (le : y ≤ x) {f : Face t}
    {u : Vertex} (a : Arcs x f u) :
    Selected y (host a) ↔
      0 < y (corner f.1 u) ∧ ∀ b : Arcs x f u, ¬ mark b < mark a := by
  constructor
  · rintro ⟨h,hp⟩
    rw [corner_eq a h.1] at hp
    exact ⟨hp,fun b => not_lt_of_ge (HKLayer.first_le a b h)⟩
  · rintro ⟨hp,hmin⟩
    let d : Discs x := ⟨corner f.1 u,⟨0,hp.trans_le (le _)⟩⟩
    have ha : arcPiece d.1.2 f.2 u = 1 := by
      simp [arcPiece,d,corner,arc_ne (arc_spec a).2]
    let b := arcOf d f u rfl ha
    have hb : HKLayer.First (host b) := ⟨u.isLt,rfl⟩
    have eq : a = b :=
      mark_injective hc ((le_of_not_gt (hmin b)).antisymm (HKLayer.first_le b a hb))
    rw [eq]
    exact ⟨hb,hp⟩

theorem selected_step (hy : Pure y) (hm : Matches P y) (le : y ≤ x)
    (hc : compatible x) (hx : Matches P x) {a b : Discs x}
    (step : Step (P:=P) (x:=x) (orderedPair hc hx) a b) :
    Selected y a ↔ Selected y b := by
  rcases step with ⟨g,hg,u,i,rfl,rfl⟩
  change Selected y (host i) ↔ Selected y (host (orderedPair hc hx g hg u i))
  rw [selected_iff hc le,selected_iff hc le,hy.match_corner hm g hg (arc_ne (arc_spec i).2)]
  apply and_congr_right
  intro _
  constructor
  · intro h b
    obtain ⟨a,rfl⟩ := (orderedPair hc hx g hg u).surjective b
    exact mt (orderedPair_lt hc hx g hg u a i).mp (h a)
  · intro h a
    exact mt (orderedPair_lt hc hx g hg u a i).mpr (h _)

/-- A connected ordered surface containing a nonempty triangular summand
is that summand. This also rules out repeated layers at the same corner. -/
theorem connected_pure (hy : Pure y) (hm : Matches P y) (hn : y ≠ 0)
    (le : y ≤ x) (hc : compatible x) (hx : Matches P x)
    (joined : Joined hc hx) : x = y := by
  obtain ⟨c,hc'⟩ := Function.ne_iff.mp hn
  have hp : 0 < y c := Nat.pos_of_ne_zero hc'
  let d : Discs x := ⟨c,⟨0,hp.trans_le (le c)⟩⟩
  have hd : Selected y d := ⟨⟨hy.triangle ⟨c,⟨0,hp⟩⟩,rfl⟩,hp⟩
  have all (a b : Discs x) (r : Relation.EqvGen (Step (P:=P) (x:=x) (orderedPair hc hx)) a b) :
      Selected y a ↔ Selected y b := by
    induction r with
    | rel _ _ step => exact selected_step hy hm le hc hx step
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  refine le_antisymm (fun i => ?_) le
  by_contra! hi
  obtain ⟨⟨_,hz⟩,hpos⟩ := (all _ _ (joined.2 d ⟨i,⟨y i,hi⟩⟩)).mp hd
  exact hpos.ne' hz

/-- Check only positive basic vectors that contain quadrilaterals. -/
def check (P : Triangulation t) : Bool :=
  decide (∀ y ∈ basics P, 0 < row (eulerCoeff P) y →
    Pure y ∨ (0 < boundary P y ∧ HKBoundary.odd P y = true))

theorem check_iff : check P = true ↔ ∀ y, Basic P y → 0 < cellEuler P y →
    Pure y ∨ (0 < boundary P y ∧ ¬ Coboundary P y) := by
  simp only [check,decide_eq_true_eq,mem_basics,odd_iff_not_coboundary]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [row,dot_euler_eq_twice hy.1.1]
  exact imp_congr_left (by omega)

/-- Any successful all-corners test also passes the multi-vertex test. -/
theorem of_single (pass : HKEfficient.check P = true) : check P = true := by
  rw [check_iff]
  intro y hy he
  rcases HKEfficient.check_iff.mp pass y hy he with h | h
  · left
    have eq := HKLayer.connected_link h hy.1.2.1 hy.1.1 (basic_connected hy _)
    intro c hc
    simp [eq,triangleCoeff,not_lt.mpr hc]
  · exact .inr h

/-- No proper positive basic summand of a connected surface can be exceptional. -/
theorem clean (pass : check P = true) (hc : compatible x) (hm : Matches P x)
    (joined : Joined hc hm) : Clean P x := by
  intro y lt hy hp
  rcases check_iff.mp pass y hy hp with h | ⟨hb,ho⟩
  · exact (lt.ne (connected_pure h hy.1.1 hy.1.2.2 lt.le hc hm joined).symm).elim
  · exact fun he => he.elim hb.ne' ho

theorem extract (O : Orientation P) (pass : check P = true)
    (hx : Admissible P x) (joined : Joined hx.2.1 hx.1)
    (hp : 0 < cellEuler P x) (hq : ¬ Pure x) :
    ∃ y ≤ x, HKBoundary.Certificate P y := by
  obtain ⟨y,le,hb,he⟩ := positive_basic hx hp
  have notPure : ¬ Pure y := fun hy =>
    hq ((connected_pure hy hb.1.1 hb.1.2.2 le hx.2.1 hx.1 joined).symm ▸ hy)
  obtain ⟨bd,ht⟩ := (check_iff.mp pass y hb he).resolve_left notPure
  have hu := HKEuler.bound O y hb bd
  exact ⟨y,le,hb,bd,by omega,ht⟩

theorem correct (O : Orientation P) (pass : check P = true) :
    HKBoundary.recognize P = true ↔ HKEfficient.Normal P := by
  refine ⟨HKEfficient.normal_of_accept,?_⟩
  rintro ⟨x,hx,joined,hp,odd⟩
  have hn := (odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr odd)
  obtain ⟨y,_,hy⟩ := extract O pass hx joined hp (fun h => hn (h.coboundary hx.1))
  exact (HKBoundary.recognize_iff P).mpr ⟨y,hy⟩

theorem positive_iff (O : Orientation P) (pass : check P = true) :
    HKBoundary.recognize P = true ↔
      ∃ x, ∃ h : Admissible P x, Joined h.2.1 h.1 ∧ 0 < cellEuler P x ∧ ¬ Pure x := by
  constructor
  · intro h
    obtain ⟨x,hx,joined,hp,odd⟩ := HKEfficient.normal_of_accept h
    have hn := (odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr odd)
    exact ⟨x,hx,joined,hp,fun ht => hn (ht.coboundary hx.1)⟩
  · rintro ⟨x,hx,joined,hp,hq⟩
    obtain ⟨y,_,hy⟩ := extract O pass hx joined hp hq
    exact (HKBoundary.recognize_iff P).mpr ⟨y,hy⟩

/-- Folding the two pairs of faces gives separate corner classes {0,1}
and {2,3}. This is a closed test pairing. It is not a knot exterior. -/
def paired : Triangulation 1 where
  pairs :=
    [⟨(0,3),(0,2),Equiv.swap 3 2,by decide⟩,⟨(0,1),(0,0),Equiv.swap 1 0,by decide⟩]
  disjoint := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 7000 in
theorem strict : HKEfficient.check paired = false ∧ check paired = true ∧
    HKBoundary.recognize paired = false ∧ (basics paired).card = 3 := by
  decide +kernel

end HKMulti
