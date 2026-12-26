import MyMathProject.TopologyPilot.HKTileChart
import MyMathProject.TopologyPilot.HKCells
import MyMathProject.TopologyPilot.HKPolygonFamily

/-!
# Oriented words on the actual normal disks

A side can equally be named by its position in the boundary of a disk,
by its arc in a tetrahedron, or by a side of a global edge. We establish
bijections of these three finite types. Each interior edge occurs twice
and each boundary edge once.
-/

namespace HKTile.Word
noncomputable section
open HKCells HKConnect HKIncidence HKPolygon
open scoped Classical
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

abbrev Slot (x : Coord t → ℕ) := (d : Discs x) × Fin (sideCount d.1.2)

def frame (s : Slot x) : ArcFrame := boundaryFrame s.1.1.2 s.2.val

theorem frame_valid (s : Slot x) :
    Frame (frame s).f (frame s).u (frame s).v (frame s).w ∧
      arcPiece s.1.1.2 (frame s).f (frame s).u = 1 :=
  boundaryFrame_valid _ _ s.2.isLt

def slotFlag (s : Slot x) : Flags x :=
  ⟨s.1,⟨((frame s).f,(frame s).u),(frame_valid s).2⟩⟩

theorem slotFlag_bijective (x : Coord t → ℕ) : Function.Bijective (slotFlag (x := x)) := by
  constructor
  · rintro ⟨d,i⟩ ⟨e,j⟩ h
    have he : d = e := congrArg Sigma.fst h
    subst e
    have h₁ := congrArg (fun b : Flags x => b.2.val.1) h
    exact congrArg (Sigma.mk d) (boundaryFrame_inj _ _ _ h₁)
  · rintro ⟨d,⟨⟨f,u⟩,h⟩⟩
    obtain ⟨j,hf,hu⟩ := boundaryFrame_all _ _ _ h
    exact ⟨⟨d,j⟩,congrArg (Sigma.mk d) (Subtype.ext (Prod.ext hf hu))⟩

def slotArc (x : Coord t → ℕ) : Slot x ≃ All x :=
  (Equiv.ofBijective _ (slotFlag_bijective x)).trans (flags x)

def slotCopy (s : Slot x) :
    Arcs x (s.1.1.1,(frame s).f) (frame s).u :=
  arcOf s.1 _ _ rfl (frame_valid s).2

theorem slotArc_eq (s : Slot x) :
    slotArc x s = ⟨(s.1.1.1,(frame s).f),(frame s).u,slotCopy s⟩ := rfl

/-- One source side per edge, plus the second side of every interior edge. -/
abbrev Half (P : Triangulation t) (x : Coord t → ℕ) := Edges P x ⊕ Interior P x

def label : Half P x → Edges P x
  | .inl e => e
  | .inr e => .inl e

def firstArc : Edges P x → All x
  | .inl e => ⟨(P.pairs.get e.1).src,e.2.1,e.2.2⟩
  | .inr e => ⟨e.1.val,e.2.1,e.2.2⟩

def halfArc (p : Pairing P x) : Half P x → All x
  | .inl e => firstArc e
  | .inr e => ⟨(P.pairs.get e.1).dst,(P.pairs.get e.1).perm e.2.1,mate p e⟩

theorem halfArc_surjective (p : Pairing P x) : Function.Surjective (halfArc p) := by
  rintro ⟨f,u,a⟩
  by_cases hf : f ∈ boundaryFaces P
  · exact ⟨.inl (.inr ⟨⟨f,hf⟩,u,a⟩),rfl⟩
  simp only [boundaryFaces,Finset.mem_filter,Finset.mem_univ,true_and,not_not,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hf
  obtain ⟨g,hg,h⟩ := hf
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  rcases h with rfl|rfl
  · exact ⟨.inl (.inl ⟨i,u,a⟩),rfl⟩
  · obtain ⟨v,rfl⟩ := (P.pairs.get i).perm.surjective u
    obtain ⟨b,rfl⟩ := (p _ (List.get_mem P.pairs i) v).surjective a
    exact ⟨.inr ⟨i,v,b⟩,rfl⟩

theorem half_card (hm : Matches P x) : Fintype.card (Half P x) = Fintype.card (All x) := by
  have h : Fintype.card (All x) = ∑ f : Face t, faceCount x f := by
    simp only [All,Fintype.card_sigma,Arcs,Occurrences,Fintype.card_prod,Fintype.card_fin]
    rfl
  rw [Fintype.card_sum,card_edges,card_inner,h,total_sides,← split_sides hm]
  omega

def halves (hc : compatible x) (hm : Matches P x) : Half P x ≃ All x :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨halfArc_surjective (orderedPair hc hm),half_card hm⟩)

def lookup (hc : compatible x) (hm : Matches P x) : Slot x ≃ Half P x :=
  (slotArc x).trans (halves hc hm).symm

theorem lookup_spec (hc : compatible x) (hm : Matches P x) (s : Slot x) :
    halfArc (orderedPair hc hm) (lookup hc hm s) = slotArc x s :=
  (halves hc hm).apply_symm_apply _

theorem endsExist (a : All x) : ∃ e : Vertex × Vertex, Frame a.1.2 a.2.1 e.1 e.2 := by
  obtain ⟨v,w,h⟩ := frame_exists _ _ (arc_ne (arc_spec a.2.2).2)
  exact ⟨(v,w),h⟩

def ends (a : All x) : Vertex × Vertex := Classical.choose (endsExist a)

theorem ends_frame (a : All x) : Frame a.1.2 a.2.1 (ends a).1 (ends a).2 :=
  Classical.choose_spec (endsExist a)

/-- Reference direction is chosen on the source and transported to its mate. -/
def refPair : Half P x → Vertex × Vertex
  | .inl e => ends (firstArc e)
  | .inr e => let g := P.pairs.get e.1
              let r := ends (firstArc (P := P) (x := x) (.inl e))
              (g.perm r.1,g.perm r.2)

theorem ref_valid (p : Pairing P x) (h : Half P x) :
    Frame (halfArc p h).1.2 (halfArc p h).2.1 (refPair h).1 (refPair h).2 := by
  cases h with
  | inl e => exact ends_frame (firstArc e)
  | inr e => exact frame_target (P.pairs.get e.1) (ends_frame (firstArc (P := P) (x := x) (.inl e)))

variable (hc : compatible x) (hm : Matches P x)

theorem ref_slot (s : Slot x) :
    Frame (frame s).f (frame s).u (refPair (lookup hc hm s)).1 (refPair (lookup hc hm s)).2 := by
  have h := ref_valid (orderedPair hc hm) (lookup hc hm s)
  rw [lookup_spec,slotArc_eq] at h
  exact h

theorem frame_permutation {f u v w i j : Vertex} (ha : Frame f u v w) (hb : Frame f u i j) :
    (i = v ∧ j = w) ∨ (i = w ∧ j = v) := by
  have hi := frame_cases _ _ _ _ ha i
  have hj := frame_cases _ _ _ _ ha j
  unfold Frame at ha hb
  grind

def dart (s : Slot x) : Dart (Edges P x) :=
  let h := lookup hc hm s
  (label h, decide ((refPair h).1 = (frame s).v))

def words (d : Discs x) : List (Dart (Edges P x)) :=
  List.ofFn (fun j : Fin (sideCount d.1.2) => dart hc hm ⟨d,j⟩)

@[simp] theorem words_length (d : Discs x) : (words hc hm d).length = sideCount d.1.2 := by
  simp [words]

theorem three_le (d : Discs x) : 3 ≤ (words hc hm d).length := by
  rw [words_length,sideCount]
  split <;> decide

theorem dart_mem (s : Slot x) : dart hc hm s ∈ words hc hm s.1 :=
  List.mem_ofFn.mpr ⟨s.2,rfl⟩

theorem label_mem (h : Half P x) :
    label h ∈ labels (words hc hm (host (halfArc (orderedPair hc hm) h).2.2)) := by
  obtain ⟨s,rfl⟩ := (lookup hc hm).surjective h
  rw [lookup_spec,slotArc_eq]
  exact List.mem_map.mpr ⟨_,dart_mem hc hm s,rfl⟩

theorem allEdges_eq : allEdges (words hc hm) = Finset.univ := by
  exact Finset.eq_univ_of_forall fun e => mem_allEdges.mpr ⟨_,label_mem hc hm (.inl e)⟩

theorem count_to_sum {α : Type} [DecidableEq α] (e : α) (l : List α) :
    l.count e = (l.map (fun a => if a = e then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : a = e <;> simp [ih,h,Nat.add_comm]

theorem uses_sum (e : Edges P x) : uses (words hc hm) e =
    ∑ h : Half P x, if label h = e then 1 else 0 := by
  rw [← (lookup hc hm).sum_comp (fun h => if label h = e then 1 else 0),
    Fintype.sum_sigma]
  unfold uses
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [count_to_sum,labels,words,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

theorem uses_interior (e : Interior P x) : uses (words hc hm) (.inl e) = 2 := by
  rw [uses_sum,Fintype.sum_sum_type]
  simp [label]

theorem uses_free (e : Free P x) : uses (words hc hm) (.inr e) = 1 := by
  rw [uses_sum,Fintype.sum_sum_type]
  simp [label]

theorem uses_le (e : Edges P x) : uses (words hc hm) e ≤ 2 := by
  cases e <;> simp [uses_interior,uses_free]

theorem exists_free (hb : 0 < eval (boundaryCoeff P) x) :
    ∃ e, uses (words hc hm) e = 1 := by
  rw [← card_free] at hb
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hb
  exact ⟨_,uses_free hc hm e⟩

theorem connected (hp : Connected (P := P) (x := x) (orderedPair hc hm)) :
    FaceConnected (words hc hm) := by
  intro c eq i j
  have h := hp.2 i j
  induction h with
  | rel a b h =>
    obtain ⟨g,hg,u,z,rfl,rfl⟩ := h
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
    let e : Interior P x := ⟨k,u,z⟩
    exact eq _ _ (.inl e) (label_mem hc hm (.inl (.inl e))) (label_mem hc hm (.inr e))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

variable (O : Orientation P)

def tip (a : All x) (i j : Vertex) (h : Frame a.1.2 a.2.1 i j) (b : Bool) : Vertices P x :=
  if b then arcV hc hm O a.2.2 i h.2.1.symm h.2.2.2.1
  else arcV hc hm O a.2.2 j h.2.2.1.symm h.2.2.2.2.1

def start (d : Dart (Edges P x)) : Vertices P x :=
  let a := firstArc d.1
  tip hc hm O a (ends a).1 (ends a).2 (ends_frame a) d.2

theorem start_half (h : Half P x) (b : Bool) :
    start hc hm O (label h,b) =
    tip hc hm O (halfArc (orderedPair hc hm) h) (refPair h).1 (refPair h).2
      (ref_valid (orderedPair hc hm) h) b := by
  cases h with
  | inl => rfl
  | inr e =>
    let g := P.pairs.get e.1
    let r := ends (firstArc (P := P) (x := x) (.inl e))
    have h : Frame g.src.2 e.2.1 r.1 r.2 := ends_frame (firstArc (P := P) (x := x) (.inl e))
    cases b
    · exact arcV_glue hc hm O g (List.get_mem _ _) _ e.2.2 r.2 h.2.2.1.symm h.2.2.2.2.1
    · exact arcV_glue hc hm O g (List.get_mem _ _) _ e.2.2 r.1 h.2.1.symm h.2.2.2.1

theorem start_slot (s : Slot x) (b : Bool) :
    start hc hm O (label (lookup hc hm s),b) =
    tip hc hm O (slotArc x s) (refPair (lookup hc hm s)).1 (refPair (lookup hc hm s)).2
      (ref_slot hc hm s) b := by
  rw [start_half]
  have aux (a : All x) (h : a = slotArc x s)
      (ha : Frame a.1.2 a.2.1 (refPair (lookup hc hm s)).1 (refPair (lookup hc hm s)).2) :
      tip hc hm O a _ _ ha b =
        tip hc hm O (slotArc x s) _ _ (ref_slot hc hm s) b := by
    subst a
    rfl
  exact aux _ (lookup_spec hc hm s) _

theorem begin_hit (s : Slot x) : edgePiece s.1.1.2 (frame s).u (frame s).v = 1 :=
  arc_edge (slotCopy s) _ (frame_valid s).1.2.1.symm (frame_valid s).1.2.2.2.1

theorem end_hit (s : Slot x) : edgePiece s.1.1.2 (frame s).u (frame s).w = 1 :=
  arc_edge (slotCopy s) _ (frame_valid s).1.2.2.1.symm (frame_valid s).1.2.2.2.2.1

theorem endpoints (s : Slot x) :
    start hc hm O (dart hc hm s) =
      cornerV hc hm O s.1 (frame s).u (frame s).v (begin_hit s) ∧
    start hc hm O (HKPolygon.flip (dart hc hm s)) =
      cornerV hc hm O s.1 (frame s).u (frame s).w (end_hit s) := by
  simp only [dart,HKPolygon.flip,start_slot]
  have aux (i j : Vertex) (h : Frame (frame s).f (frame s).u i j) :
      tip hc hm O (slotArc x s) i j h (decide (i = (frame s).v)) =
        cornerV hc hm O s.1 (frame s).u (frame s).v (begin_hit s) ∧
      tip hc hm O (slotArc x s) i j h (!decide (i = (frame s).v)) =
        cornerV hc hm O s.1 (frame s).u (frame s).w (end_hit s) := by
    rcases frame_permutation (frame_valid s).1 h with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> subst i j
    · rw [decide_eq_true rfl]
      exact ⟨rfl,rfl⟩
    · rw [decide_eq_false (frame_valid s).1.2.2.2.2.2.symm]
      exact ⟨rfl,rfl⟩
  exact aux _ _ (ref_slot hc hm s)

theorem corner_eq (d : Discs x) (u v i j : Vertex)
    (h : edgePiece d.1.2 u v = 1) (k : edgePiece d.1.2 i j = 1)
    (e : (u = i ∧ v = j) ∨ (u = j ∧ v = i)) :
    cornerV hc hm O d u v h = cornerV hc hm O d i j k := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact cornerV_swap hc hm O _ _ _ _

theorem allVertices_eq : allVertices (start hc hm O) (words hc hm) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun z => mem_allVertices.mpr ?_
  obtain ⟨d,u,v,h,rfl⟩ := cornerV_surj hc hm O z
  obtain ⟨j,hj⟩ := boundaryFrame_covers _ _ _ h
  refine ⟨d,_,dart_mem hc hm ⟨d,j⟩,?_⟩
  rw [(endpoints hc hm O _).1]
  exact (corner_eq hc hm O d u v _ _ h _ hj).symm

theorem closed_ofFn {E V : Type} {n : ℕ} (hn : n = 3 ∨ n = 4)
    (f : Dart E → V) (D : Fin n → Dart E)
    (h : ∀ i j : Fin n, (i.val+1) % n = j.val → f (HKPolygon.flip (D i)) = f (D j)) :
    Closed f (List.ofFn D) := by
  rcases hn with rfl|rfl
  · refine ⟨f (D 0),?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero,Walk]
    exact ⟨trivial,h 0 1 rfl,h 1 2 rfl,h 2 0 rfl⟩
  · refine ⟨f (D 0),?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero,Walk]
    exact ⟨trivial,h 0 1 rfl,h 1 2 rfl,h 2 3 rfl,h 3 0 rfl⟩

theorem closed (d : Discs x) : Closed (start hc hm O) (words hc hm d) := by
  refine closed_ofFn (n := sideCount d.1.2) (by unfold sideCount; split <;> simp)
    _ (fun j => dart hc hm ⟨d,j⟩) ?_
  intro i j h
  rw [(endpoints hc hm O _).2,(endpoints hc hm O _).1]
  have e := boundaryFrame_cycle d.1.2 i
  rw [h] at e
  exact corner_eq hc hm O d _ _ _ _ _ _ e

theorem count_eq (he : cellEuler P x = 1) :
    (allVertices (start hc hm O) (words hc hm)).card + Fintype.card (Discs x) =
      (allEdges (words hc hm)).card + 1 := by
  rw [allVertices_eq,allEdges_eq,Finset.card_univ,Finset.card_univ,card_edges]
  unfold cellEuler at he
  omega

end
end HKTile.Word
