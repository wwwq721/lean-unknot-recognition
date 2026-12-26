import MyMathProject.TopologyPilot.HKTileVertex
import MyMathProject.TopologyPilot.HKTileGluing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Global incidence of normal arcs

We first identify a vertex by its position in the ordered list of crossings
of an oriented edge. Then we prove the local parity and connectedness
identities for all seven disc types.
-/

namespace HKTile
noncomputable section
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

theorem rep_unique {e f : Edge t} (hef : SameEdge P e f) :
    representative P e = representative P f := by
  apply Subtype.ext
  exact (edgeReps_transversal P e).unique
    ⟨(representative P e).2,representative_eqv P e⟩
    ⟨(representative P f).2,.trans _ _ _ hef (representative_eqv P f)⟩

theorem vertex_by_rank (hc : compatible x) (O : Orientation P)
    {r s : Rep P} {a : Cross x r.val} {b : Cross x s.val} (hr : r = s)
    (ha : (crossRank hc O r.val a).val = (crossRank hc O s.val b).val) :
    (⟨r,a⟩ : Vertices P x) = ⟨s,b⟩ := by
  subst s
  exact congrArg (Sigma.mk r) ((crossRank hc O r.val).injective (Fin.ext ha))

theorem vertexAt_rank (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    {e f : Edge t} {a : Cross x e} {b : Cross x f} (h : SameEdge P e f)
    (hr : (crossRank hc O e a).val = (crossRank hc O f b).val) :
    vertexAt hc hm O e a = vertexAt hc hm O f b := by
  unfold vertexAt
  apply vertex_by_rank hc O (rep_unique h)
  simpa only [Equiv.apply_symm_apply,Fin.val_cast] using hr

theorem vertexAt_rep (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (r : Rep P) (a : Cross x r.val) : vertexAt hc hm O r.val a = ⟨r,a⟩ := by
  have h : representative P r.val = r :=
    Subtype.ext ((edgeReps_transversal P r.val).unique
      ⟨(representative P r.val).2,representative_eqv P r.val⟩ ⟨r.property,.refl _⟩)
  unfold vertexAt
  apply vertex_by_rank hc O h
  simp

theorem cross_host_injective (e : Edge t) :
    Function.Injective (host (x := x) (a := edgeCoeff e)) := by
  apply host_injective
  intro c
  unfold edgeCoeff edgePiece
  split
  · split <;> decide
  · decide

theorem vertexAt_congr (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    {e f : Edge t} {a : Cross x e} {b : Cross x f} (he : e = f)
    (ha : host a = host b) : vertexAt hc hm O e a = vertexAt hc hm O f b := by
  subst f
  rw [cross_host_injective e ha]

theorem cornerV_swap (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (d : Discs x) (u v : Vertex) (he : edgePiece d.1.2 u v = 1) :
    cornerV hc hm O d u v he =
      cornerV hc hm O d v u ((edgePiece_swap _ _ _).trans he) := by
  exact vertexAt_congr hc hm O (localEdge_swap _ _ _ _) rfl

theorem cornerV_surj (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (p : Vertices P x) : ∃ (d : Discs x) (u v : Vertex) (he : edgePiece d.1.2 u v = 1),
      cornerV hc hm O d u v he = p := by
  obtain ⟨r,a⟩ := p
  obtain ⟨hi,he⟩ := cross_spec a
  refine ⟨host a,_,_,he,?_⟩
  rw [← vertexAt_rep hc hm O r a]
  unfold cornerV
  refine vertexAt_congr hc hm O ?_ rfl
  unfold localEdge
  rw [dite_eq_left r.val.2.property]
  exact Prod.ext hi rfl

theorem edgeStart_local (O : Orientation P) (i : Fin t) (u v : Vertex) (h : u ≠ v) :
    edgeStart O (localEdge i u v h) = if O.forward i u v then u else v := by
  unfold edgeStart localEdge
  split
  · rfl
  · simp only [O.reverse i u v h]
    cases O.forward i v u <;> rfl

theorem depth_opposite {d : Discs x} {u v : Vertex} (he : edgePiece d.1.2 u v = 1) :
    depth d v = 1 - depth d u := by
  cases hu : side d.1.2 u <;> cases hv : side d.1.2 v <;>
    simp [edgePiece, depth, hu, hv] at he ⊢

section FaceEdge
variable {f : Face t} {u v : Vertex}
  (hu : u ≠ f.2) (hv : v ≠ f.2) (huv : u ≠ v)

def hitCross (z : Hits x f u v) : Cross x (localEdge f.1 u v huv) :=
  match z with
  | .inl a => makeCross (host a) _ _ _ huv (arc_spec a).1 (arc_edge a v hv huv)
  | .inr b => makeCross (host b) _ _ _ huv (arc_spec b).1
      ((edgePiece_swap _ _ _).trans (arc_edge b u hu huv.symm))

theorem hitCross_pos (O : Orientation P) (z : Hits x f u v) :
    crossPos O _ (hitCross hu hv huv z) =
      if O.forward f.1 u v then hitPos z else 1 - hitPos z := by
  rw [crossPos,edgeStart_local]
  rcases z with a|b
  · change depth (host a) _ = if _ then mark a else 1 - mark a
    split
    · rfl
    · exact depth_opposite (arc_edge a v hv huv)
  · change depth (host b) _ = if _ then 1 - mark b else 1 - (1 - mark b)
    split
    · exact depth_opposite (arc_edge b u hu huv.symm)
    · rw [sub_sub_cancel]; rfl

theorem hitCross_bijective (hc : compatible x) (O : Orientation P) :
    Function.Bijective (hitCross (x := x) hu hv huv) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b he
    have h := congrArg (crossPos O _) he
    rw [hitCross_pos,hitCross_pos] at h
    apply hitPos_injective hc huv
    split at h <;> linarith
  · rw [Fintype.card_sum, card_occurrences, card_occurrences, card_occurrences]
    unfold localEdge
    split <;> rename_i hlt
    · exact (edge_eval (f.1,⟨(u,v),hlt⟩) f rfl hu hv x).symm
    · rw [add_comm]
      exact (edge_eval (f.1,⟨(v,u),lt_of_le_of_ne (le_of_not_gt hlt) huv.symm⟩) f rfl hv hu x).symm

def hitEquiv (hc : compatible x) (O : Orientation P) :
    Hits x f u v ≃ Cross x (localEdge f.1 u v huv) :=
  Equiv.ofBijective _ (hitCross_bijective hu hv huv hc O)

def directed (O : Orientation P) (z : Hits x f u v) : ℝ :=
  if O.forward f.1 u v then hitPos z else 1 - hitPos z

theorem hit_rank (hc : compatible x) (O : Orientation P) (z : Hits x f u v) :
    (crossRank hc O _ (hitCross hu hv huv z)).val = (below (directed O) z).card := by
  exact below_congr (f := directed O) (g := crossPos O _) (hitEquiv hu hv huv hc O)
    (fun a b => by simp only [hitEquiv,Equiv.ofBijective_apply,hitCross_pos,directed]) z
end FaceEdge

theorem gluing_ne (g : Gluing t) {u : Vertex} (hu : u ≠ g.src.2) :
    g.perm u ≠ g.dst.2 := by
  rw [← g.opposite]
  exact g.perm.injective.ne hu

theorem paired_edge (g : Gluing t) (hg : g ∈ P.pairs)
    {u v : Vertex} (hu : u ≠ g.src.2) (hv : v ≠ g.src.2) (huv : u ≠ v) :
    SameEdge P (localEdge g.src.1 u v huv)
      (localEdge g.dst.1 (g.perm u) (g.perm v) (g.perm.injective.ne huv)) := by
  apply Relation.EqvGen.rel
  refine ⟨g,hg,.inl ?_⟩
  unfold localEdge
  split <;> split <;> simp [carries,hu,hv]

theorem hit_vertex (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (hu : u ≠ g.src.2)
    (hv : v ≠ g.src.2) (huv : u ≠ v) (z : Hits x g.src u v) :
    vertexAt hc hm O _ (hitCross hu hv huv z) =
      vertexAt hc hm O _ (hitCross (gluing_ne g hu) (gluing_ne g hv)
        (g.perm.injective.ne huv) (pairHits hc hm g hg u v z)) := by
  apply vertexAt_rank hc hm O (paired_edge g hg hu hv huv)
  rw [hit_rank, hit_rank]
  symm
  apply below_congr (pairHits hc hm g hg u v)
  intro a b
  unfold directed
  rw [O.preserved g hg u v huv hu hv]
  split
  · exact pairHits_lt hc hm g hg huv _ _
  · rw [sub_lt_sub_iff_left,sub_lt_sub_iff_left,pairHits_lt hc hm g hg huv]

theorem arcV_hit (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    {f : Face t} {u v : Vertex} (a : Arcs x f u) (hu : u ≠ f.2) (hv : v ≠ f.2)
    (huv : u ≠ v) :
    arcV hc hm O a v hv huv = vertexAt hc hm O _ (hitCross hu hv huv (.inl a)) := by
  unfold arcV cornerV
  refine vertexAt_congr hc hm O ?_ rfl
  exact congrArg (fun i => localEdge i u v huv) (arc_spec a).1

/-- Identifying arcs in geometric order identifies their endpoints on the
same global edge, even if the two local edge orders differ. -/
theorem arcV_glue (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (g : Gluing t) (hg : g ∈ P.pairs) (u : Vertex) (a : Arcs x g.src u)
    (v : Vertex) (hv : v ≠ g.src.2) (huv : u ≠ v) :
    arcV hc hm O a v hv huv = arcV hc hm O (orderedPair hc hm g hg u a)
      (g.perm v) (gluing_ne g hv) (g.perm.injective.ne huv) := by
  have hu := arc_ne (arc_spec a).2
  rw [arcV_hit hc hm O a hu, arcV_hit hc hm O _ (gluing_ne g hu)]
  exact hit_vertex hc hm O g hg hu hv huv (.inl a)

theorem frame_sum_any {f u v w : Vertex} (fr : Frame f u v w) (z : Vertex → ZMod 2) :
    (∑ i, z i) = z f + (z u + (z v + z w)) := by
  have h : (Finset.univ : Finset Vertex) = {f,u,v,w} := by
    ext i
    simpa using (frame_cases _ _ _ _ fr i)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := fr
  rw [h]
  simp [h₁,h₂,h₃,h₄,h₅,h₆]

theorem arcValue_pair (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) {f : Face t} {u v w : Vertex}
    (a : Arcs x f u) (fr : Frame f.2 u v w) :
    arcValue hc hm O c a = c (arcV hc hm O a v fr.2.1.symm fr.2.2.2.1) +
      c (arcV hc hm O a w fr.2.2.1.symm fr.2.2.2.2.1) := by
  rw [arcValue, frame_sum_any fr]
  simp [fr.2.1.symm,fr.2.2.1.symm,fr.2.2.2.1,fr.2.2.2.2.1]

theorem mod_two_add_zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

theorem arcValue_zero_iff (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) {f : Face t} {u v w : Vertex}
    (a : Arcs x f u) (fr : Frame f.2 u v w) :
    arcValue hc hm O c a = 0 ↔ c (arcV hc hm O a v fr.2.1.symm fr.2.2.2.1) =
      c (arcV hc hm O a w fr.2.2.1.symm fr.2.2.2.2.1) := by
  rw [arcValue_pair hc hm O c a fr,mod_two_add_zero]

theorem arcValue_glue (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (g : Gluing t) (hg : g ∈ P.pairs)
    (u : Vertex) (a : Arcs x g.src u) :
    arcValue hc hm O c a = arcValue hc hm O c (orderedPair hc hm g hg u a) := by
  obtain ⟨v,w,fr⟩ := frame_exists _ _ (arc_ne (arc_spec a).2)
  rw [arcValue_pair hc hm O c a fr,arcValue_pair hc hm O c _ (frame_target g fr),
    arcV_glue hc hm O g hg u a v, arcV_glue hc hm O g hg u a w]

/-! ## Per-disc incidence identities in characteristic two -/

def discWeight (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x) (u v : Vertex) : ZMod 2 :=
  if h : edgePiece d.1.2 u v = 1 then c (cornerV hc hm O d u v h) else 0

theorem discWeight_swap (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x) (u v : Vertex) :
    discWeight hc hm O c d u v = discWeight hc hm O c d v u := by
  unfold discWeight
  by_cases h : edgePiece d.1.2 u v = 1
  · rw [dite_eq_left h, dite_eq_left ((edgePiece_swap _ _ _).trans h),
      cornerV_swap hc hm O d u v h]
  · rw [dite_eq_right h, dite_eq_right (fun h' => h ((edgePiece_swap _ _ _).trans h'))]

def endpointCoeff (k : Fin 7) (f u v : Vertex) : ZMod 2 :=
  if arcPiece k f u = 1 ∧ v ≠ f ∧ u ≠ v then 1 else 0

theorem discValue_expand (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x) (f u : Vertex) :
    discValue hc hm O c d f u =
      ∑ v : Vertex, endpointCoeff d.1.2 f u v * discWeight hc hm O c d u v := by
  by_cases ha : arcPiece d.1.2 f u = 1
  · rw [discValue, dite_eq_left ha, arcValue]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ≠ f ∧ u ≠ v
    · let a := arcOf d (d.1.1,f) u rfl ha
      have h : edgePiece d.1.2 u v = 1 := arc_edge a v hv.1 hv.2
      simp [endpointCoeff,ha,hv.1,hv.2,discWeight,h]
      rfl
    · simp [endpointCoeff,ha,hv]
  · simp [discValue,ha,endpointCoeff]

set_option maxHeartbeats 1200000 in
theorem endpoint_parity :
    ∀ (k : Fin 7) (u v : Vertex),
      (∑ f : Vertex, endpointCoeff k f u v) = ∑ f : Vertex, endpointCoeff k f v u := by
  decide

theorem symmetric_sum_zero (F : Vertex → Vertex → ZMod 2)
    (hs : ∀ u v, F u v = F v u) (hz : ∀ u, F u u = 0) :
    (∑ u, ∑ v, F u v) = 0 := by
  let upper (u v : Vertex) := if u < v then F u v else 0
  have h (u v : Vertex) : F u v = upper u v + upper v u := by
    rcases lt_trichotomy u v with h|h|h
    · simp [upper,h,h.not_gt]
    · subst v; simp [upper,hz]
    · simp [upper,h,h.not_gt,hs u v]
  calc
    _ = ∑ u, ∑ v, (upper u v + upper v u) := by
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h u v
    _ = 0 := by
      simp only [Finset.sum_add_distrib]
      exact (mod_two_add_zero _ _).mpr Finset.sum_comm

/-- Each crossing of a fixed disc occurs twice among its arc endpoints. -/
theorem discValue_sum (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x) :
    (∑ f : Vertex, ∑ u : Vertex, discValue hc hm O c d f u) = 0 := by
  simp only [discValue_expand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u : Vertex, ∑ v : Vertex,
        (∑ f : Vertex, endpointCoeff d.1.2 f u v) * discWeight hc hm O c d u v := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = 0 := by
      apply symmetric_sum_zero
      · intro u v
        rw [endpoint_parity _ u v,discWeight_swap hc hm O c d u v]
      · intro u
        simp [endpointCoeff]

theorem edge_exists : ∀ k : Fin 7, ∃ u v, edgePiece k u v = 1 := by decide

set_option maxHeartbeats 1200000 in
theorem common_corner :
    ∀ (k : Fin 7) (u v w : Vertex), edgePiece k u v = 1 → edgePiece k u w = 1 →
      v ≠ w → ∃ f, Frame f u v w ∧ arcPiece k f u = 1 := by
  decide

theorem discWeight_common (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x)
    (h : ∀ f u, discValue hc hm O c d f u = 0)
    {u v w : Vertex} (hv : edgePiece d.1.2 u v = 1) (hw : edgePiece d.1.2 u w = 1) :
    discWeight hc hm O c d u v = discWeight hc hm O c d u w := by
  by_cases he : v = w
  · rw [he]
  obtain ⟨f,fr,ha⟩ := common_corner _ _ _ _ hv hw he
  have hz := h f u
  rw [discValue, dite_eq_left ha, arcValue_zero_iff hc hm O c _ fr] at hz
  rw [discWeight,discWeight,dite_eq_left hv,dite_eq_left hw]
  exact hz

/-- If every side has equal endpoint labels, all corners on that disc
have a common label. The cut edges form a complete bipartite graph. -/
theorem disc_constant (hc : compatible x) (hm : Matches P x) (O : Orientation P)
    (c : Vertices P x → ZMod 2) (d : Discs x)
    (h : ∀ f u, discValue hc hm O c d f u = 0) :
    ∃ z, ∀ (u v : Vertex) (he : edgePiece d.1.2 u v = 1), c (cornerV hc hm O d u v he) = z := by
  obtain ⟨a,b,hab⟩ := edge_exists d.1.2
  refine ⟨discWeight hc hm O c d a b, ?_⟩
  intro u v he
  have hw : c (cornerV hc hm O d u v he) = discWeight hc hm O c d u v := by
    rw [discWeight,dite_eq_left he]
  rw [hw]
  by_cases ha : edgePiece d.1.2 u a = 1
  · rw [discWeight_common hc hm O c d h he ha,
      discWeight_swap hc hm O c d u a]
    exact discWeight_common hc hm O c d h ((edgePiece_swap _ _ _).trans ha) hab
  · have hb : edgePiece d.1.2 u b = 1 := by
      cases hu : side d.1.2 u <;> cases h₁ : side d.1.2 a <;> cases h₂ : side d.1.2 b <;>
        simp [edgePiece,hu,h₁,h₂] at ha hab ⊢
    rw [discWeight_common hc hm O c d h he hb, discWeight_swap hc hm O c d u b,
      discWeight_swap hc hm O c d a b]
    exact discWeight_common hc hm O c d h ((edgePiece_swap _ _ _).trans hb)
      ((edgePiece_swap _ _ _).trans hab)

end
end HKTile
