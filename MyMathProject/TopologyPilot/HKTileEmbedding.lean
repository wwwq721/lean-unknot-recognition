import MyMathProject.TopologyPilot.HKTileTrace
import MyMathProject.TopologyPilot.HKPolygonBoundary

/-!
# The normal surface embedded in the affine tetrahedral quotient

There are no assumptions that the polygons have already been geometrically
realized, or that the ambient quotient is Hausdorff. Matching and compatibility
suffice. The inverse image of the unpaired faces is exactly the polygon rim.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}
open HKPolygon HKIncidence HKTile.Word
open scoped Classical

variable (hc : compatible x) (hm : Matches P x)

theorem along_quot (h : Half P x) (r : I) :
    Quot.mk (Link P) (put x (along hc hm h r)) =
      Quot.mk (Link P) (put x (along hc hm (.inl (label h)) r)) := by
  cases h with
  | inl => rfl
  | inr e =>
    exact (Quot.sound (r := Link P) ⟨_,List.get_mem P.pairs e.1,along_match hc hm e r⟩).symm

theorem respects : Descent.Respect (HKPolygon.Gluing (words hc hm)) (Link P) (put x) := by
  rintro p q ⟨e,r,hp,hq⟩
  obtain ⟨i,hi,rfl⟩ := mem_along hc hm p e r hp
  obtain ⟨j,hj,rfl⟩ := mem_along hc hm q e r hq
  rw [along_quot hc hm i r,along_quot hc hm j r,hi,hj]

theorem paired_identified (e : Interior P x) (r : I) :
    Quot.mk (HKPolygon.Gluing (words hc hm)) (along hc hm (.inl (.inl e)) r) =
    Quot.mk (HKPolygon.Gluing (words hc hm)) (along hc hm (.inr e) r) :=
  Quot.sound ⟨.inl e,r,along_mem hc hm (.inl (.inl e)) r,along_mem hc hm (.inr e) r⟩

theorem saturated : Descent.Saturated (HKPolygon.Gluing (words hc hm)) (Link P) (put x) := by
  rintro a b ⟨g,hg,h⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  constructor
  · intro p hp
    subst a
    obtain ⟨e,r,hi,hp⟩ := source_covered hc hm i p h.1 h.2.2.1
    have he := along_match hc hm e r
    rw [hi,hp] at he
    exact ⟨_,he.right_unique h,by rw [← hp]; exact paired_identified hc hm e r⟩
  · intro p hp
    subst b
    obtain ⟨e,r,hi,hp⟩ := target_covered hc hm i p h.2.1 h.dst_zero
    have he := along_match hc hm e r
    rw [hi,hp] at he
    exact ⟨_,he.left_unique h,by rw [← hp]; exact (paired_identified hc hm e r).symm⟩

def embed : Realization (words hc hm) → Ambient P := Descent.descend (respects hc hm)

theorem embed_mk (p : Discs x × Disk) :
    embed hc hm (Quot.mk (HKPolygon.Gluing (words hc hm)) p) =
      Quot.mk (Link P) (put x p) := rfl

theorem embed_closedEmbedding : Topology.IsClosedEmbedding (embed hc hm) :=
  Descent.descend_closedEmbedding (put_closedEmbedding hc) (respects hc hm) (saturated hc hm)

theorem free_in_boundary (e : Free P x) (r : I) :
    Quot.mk (Link P) (put x (along hc hm (.inl (.inr e)) r)) ∈ boundary P := by
  have h := along_face hc hm (.inl (.inr e)) r
  refine ⟨_,rfl,e.1.val.2,?_,h.2⟩
  rw [h.1]
  exact e.1.property

theorem embed_boundary_iff (z : Realization (words hc hm)) :
    embed hc hm z ∈ boundary P ↔ z ∈ rim (words hc hm) := by
  constructor
  · induction z using Quot.inductionOn with
    | _ p =>
      rintro ⟨a,ha,v,hv,hf⟩
      obtain ⟨q,hq,he⟩ := (saturated hc hm).lift (a := put x p) (b := a) ha.symm p rfl
      subst a
      obtain ⟨e,r,rfl⟩ := free_covered hc hm q v hv hf
      exact ⟨.inr e,r,_,_,uses_free hc hm e,along_mem hc hm (.inl (.inr e)) r,he.symm⟩
  · rintro ⟨e,r,d,z,he,hz,rfl⟩
    obtain ⟨h,rfl,hp⟩ := mem_along hc hm (d,z) e r hz
    rw [embed_mk,← hp]
    rcases h with (e|e)|e
    · simp [label,uses_interior] at he
    · exact free_in_boundary hc hm e r
    · simp [label,uses_interior] at he

end
end HKTile.Straight
