import MyMathProject.TopologyPilot.HKTileQuotient
import MyMathProject.TopologyPilot.HKTileWords

/-!
# Reading the marked sides in tetrahedral coordinates

For a global edge and a parameter, its one or two sides are given by the
corresponding half-edges. The half-edge points have both the original
coordinates and the straightened ones. The latter transform exactly by
the prescribed affine vertex permutation.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}
open HKPolygon HKIncidence HKCells HKTile.Word
open scoped Classical

variable (hc : compatible x) (hm : Matches P x)

def parameter (s : Slot x) (r : I) : I :=
  ⟨HKPolygon.read (dart hc hm s).2 r, read_bounds _ _⟩

def slotPoint (s : Slot x) (r : I) : Discs x × Disk :=
  (s.1,HKPolygon.mark (sideCount s.1.1.2) (s.2.val + parameter hc hm s r))

def along (h : Half P x) (r : I) : Discs x × Disk :=
  slotPoint hc hm ((lookup hc hm).symm h) r

theorem along_lookup (s : Slot x) (r : I) :
    along hc hm (lookup hc hm s) r = slotPoint hc hm s r := by
  simp [along]

theorem along_mem (h : Half P x) (r : I) :
    (along hc hm h r).2 ∈ sides (words hc hm (along hc hm h r).1) (label h) r := by
  obtain ⟨s,rfl⟩ := (lookup hc hm).surjective h
  rw [along_lookup,mem_sides]
  refine ⟨s.2.val,by rw [words_length]; exact s.2.isLt,?_⟩
  simp only [words,List.getElem_ofFn,List.length_ofFn]
  exact ⟨rfl,rfl⟩

theorem mem_along (p : Discs x × Disk) (e : Edges P x) (r : I)
    (h : p.2 ∈ sides (words hc hm p.1) e r) :
    ∃ j : Half P x, label j = e ∧ along hc hm j r = p := by
  obtain ⟨i,hi,he,hp⟩ := mem_sides.mp h
  have hi' : i < sideCount p.1.1.2 := (words_length hc hm p.1) ▸ hi
  let s : Slot x := ⟨p.1,⟨i,hi'⟩⟩
  refine ⟨lookup hc hm s,?_⟩
  rw [along_lookup]
  simp only [words,List.getElem_ofFn,List.length_ofFn] at he hp
  exact ⟨he,Prod.ext rfl hp.symm⟩

theorem arcAt_flip (u v w : Vertex) (s r : ℝ) :
    arcAt u w v s (1-r) = arcAt u v w s r := by
  funext z
  simp [arcAt,add_comm]

theorem slot_geometry (s : Slot x) (r : I) :
    let p := slotPoint hc hm s r
    let a := frame s
    let b := refPair (lookup hc hm s)
    (chart p.1 p.2).val = arcAt a.u b.1 b.2 (depth s.1 a.u) r ∧
      place p.1 p.2 = segment s.1 a.u b.1 b.2 r := by
  have old := chart_side s.1 s.2.val s.2.isLt (parameter hc hm s r)
  have new := place_side s.1 s.2.val s.2.isLt (parameter hc hm s r)
  have aux (i j : Vertex) (h : Frame (frame s).f (frame s).u i j) :
      let a := frame s
      let t := HKPolygon.read (decide (i = a.v)) r
      arcAt a.u a.v a.w (depth s.1 a.u) t = arcAt a.u i j (depth s.1 a.u) r ∧
        segment s.1 a.u a.v a.w t = segment s.1 a.u i j r := by
    rcases frame_permutation (frame_valid s).1 h with ⟨hi,hj⟩|⟨hi,hj⟩ <;> subst i j
    · simp [HKPolygon.read]
    · simp [HKPolygon.read,(frame_valid s).1.2.2.2.2.2.symm,arcAt_flip,segment_flip]
  exact ⟨old.trans (aux _ _ (ref_slot hc hm s)).1,new.trans (aux _ _ (ref_slot hc hm s)).2⟩

theorem along_geometry (h : Half P x) (r : I) :
    let p := along hc hm h r
    let a := halfArc (orderedPair hc hm) h
    let u := a.2.1
    let b := refPair h
    p.1 = host a.2.2 ∧
      (chart p.1 p.2).val = arcAt u b.1 b.2 (HKTile.mark a.2.2) r ∧
      place p.1 p.2 = segment (host a.2.2) u b.1 b.2 r := by
  obtain ⟨s,rfl⟩ := (lookup hc hm).surjective h
  dsimp only
  rw [along_lookup,lookup_spec,slotArc_eq]
  exact ⟨rfl,slot_geometry hc hm s r⟩

theorem along_face (h : Half P x) (r : I) :
    let p := put x (along hc hm h r)
    let a := halfArc (orderedPair hc hm) h
    p.1 = a.1.1 ∧ p.2.val a.1.2 = 0 := by
  let a := halfArc (orderedPair hc hm) h
  obtain ⟨hd,ho,_⟩ := along_geometry hc hm h r
  refine ⟨(congrArg (fun d : Discs x => d.1.1) hd).trans (arc_spec a.2.2).1,?_⟩
  apply (place_zero _ _ _).mpr
  rw [ho]
  exact (traceParam (ref_valid (orderedPair hc hm) h) a.2.2 r).property.2

theorem along_covers (p : Discs x × Disk) (h : Half P x)
    (hd : host (halfArc (orderedPair hc hm) h).2.2 = p.1)
    (hf : place p.1 p.2 (halfArc (orderedPair hc hm) h).1.2 = 0) :
    ∃ r : I, along hc hm h r = p := by
  let a := halfArc (orderedPair hc hm) h
  have hp : (chart p.1 p.2).val ∈ sheet (host a.2.2) := by
    change (chart p.1 p.2).val ∈ sheet (host (halfArc (orderedPair hc hm) h).2.2)
    rw [hd]
    exact (chart p.1 p.2).property
  obtain ⟨r,hr⟩ := (traceParam_bijective (ref_valid (orderedPair hc hm) h) a.2.2).2
    ⟨_,hp,(place_zero _ _ _).mp hf⟩
  obtain ⟨hj,ho,_⟩ := along_geometry hc hm h r
  refine ⟨r,lay_injective hc (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun d : Discs x => d.1.1) (hj.trans hd)
  · exact ho.trans (congrArg Subtype.val hr)

theorem exists_arc (p : Discs x × Disk) (f : Face t) (hi : p.1.1.1 = f.1)
    (hf : place p.1 p.2 f.2 = 0) : ∃ u, ∃ a : Arcs x f u, host a = p.1 := by
  obtain ⟨u,h,_⟩ := arc_of_face (chart p.1 p.2).property ((place_zero _ _ _).mp hf)
  exact ⟨u,arcOf p.1 f u hi h,rfl⟩

theorem shifted_match (g : HKTile.Gluing t) (hg : g ∈ P.pairs)
    {u v : Vertex} (hv : v ≠ g.src.2) (huv : u ≠ v) (a : Arcs x g.src u) (z : Vertex) :
    shifted (host (orderedPair hc hm g hg u a)) (g.perm u) (g.perm v) (g.perm z) =
      shifted (host a) u v z := by
  simp [shifted,edgeAt,← matched_offset hc hm g hg hv huv a]

theorem segment_match (g : HKTile.Gluing t) (hg : g ∈ P.pairs)
    {u v w : Vertex} (fr : Frame g.src.2 u v w) (a : Arcs x g.src u) (r : I) (z : Vertex) :
    segment (host (orderedPair hc hm g hg u a)) (g.perm u) (g.perm v) (g.perm w) r (g.perm z) =
      segment (host a) u v w r z := by
  rw [segment,segment,shifted_match hc hm g hg fr.2.1.symm fr.2.2.2.1,
    shifted_match hc hm g hg fr.2.2.1.symm fr.2.2.2.2.1]

theorem along_match (e : Interior P x) (r : I) :
    FaceMap (P.pairs.get e.1)
      (put x (along hc hm (.inl (.inl e)) r)) (put x (along hc hm (.inr e) r)) := by
  have ha := along_face hc hm (.inl (.inl e)) r
  have hb := along_face hc hm (.inr e) r
  refine ⟨ha.1,hb.1,ha.2,?_⟩
  intro z
  change place _ _ _ = place _ _ _
  rw [(along_geometry hc hm (.inr e) r).2.2,(along_geometry hc hm (.inl (.inl e)) r).2.2]
  exact segment_match hc hm _ (List.get_mem P.pairs e.1)
    (ends_frame (firstArc (P := P) (x := x) (.inl e))) e.2.2 r z

theorem source_covered (i : Fin P.pairs.length) (p : Discs x × Disk)
    (hi : p.1.1.1 = (P.pairs.get i).src.1) (hf : place p.1 p.2 (P.pairs.get i).src.2 = 0) :
    ∃ (e : Interior P x) (r : I), e.1 = i ∧ along hc hm (.inl (.inl e)) r = p := by
  obtain ⟨u,a,ha⟩ := exists_arc p (P.pairs.get i).src hi hf
  let e : Interior P x := ⟨i,u,a⟩
  obtain ⟨r,hr⟩ := along_covers hc hm p (.inl (.inl e)) ha hf
  exact ⟨e,r,rfl,hr⟩

theorem target_covered (i : Fin P.pairs.length) (p : Discs x × Disk)
    (hi : p.1.1.1 = (P.pairs.get i).dst.1) (hf : place p.1 p.2 (P.pairs.get i).dst.2 = 0) :
    ∃ (e : Interior P x) (r : I), e.1 = i ∧ along hc hm (.inr e) r = p := by
  obtain ⟨u,a,ha⟩ := exists_arc p (P.pairs.get i).dst hi hf
  obtain ⟨v,rfl⟩ := (P.pairs.get i).perm.surjective u
  obtain ⟨b,rfl⟩ := (orderedPair hc hm _ (List.get_mem P.pairs i) v).surjective a
  let e : Interior P x := ⟨i,v,b⟩
  obtain ⟨r,hr⟩ := along_covers hc hm p (.inr e) ha hf
  exact ⟨e,r,rfl,hr⟩

theorem free_covered (p : Discs x × Disk) (v : Vertex)
    (hv : (p.1.1.1,v) ∈ boundaryFaces P) (hf : place p.1 p.2 v = 0) :
    ∃ (e : Free P x) (r : I), along hc hm (.inl (.inr e)) r = p := by
  obtain ⟨u,a,ha⟩ := exists_arc p (p.1.1.1,v) rfl hf
  let e : Free P x := ⟨⟨_,hv⟩,u,a⟩
  obtain ⟨r,hr⟩ := along_covers hc hm p (.inl (.inr e)) ha hf
  exact ⟨e,r,hr⟩

end
end HKTile.Straight
