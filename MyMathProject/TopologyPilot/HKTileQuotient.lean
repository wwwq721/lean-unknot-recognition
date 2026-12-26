import MyMathProject.TopologyPilot.HKTileSeparation

/-!
# Closed embeddings into the affine tetrahedron quotient

The target space is fixed by the triangulation alone. Its generating
relations are the actual affine identifications of closed faces. For closed
embeddings, the lifting property below avoids any separate Hausdorff
assumption on the target quotient.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

def FaceMap (g : Gluing t) (a b : Fin t × Tetra) : Prop :=
  a.1 = g.src.1 ∧ b.1 = g.dst.1 ∧ a.2.val g.src.2 = 0 ∧
    ∀ v : Vertex, b.2.val (g.perm v) = a.2.val v

def Link (P : Triangulation t) (a b : Fin t × Tetra) : Prop :=
  ∃ g ∈ P.pairs, FaceMap g a b

abbrev Ambient (P : Triangulation t) := Quot (Link P)

theorem FaceMap.dst_zero {g : Gluing t} {a b : Fin t × Tetra} (h : FaceMap g a b) :
    b.2.val g.dst.2 = 0 := by
  rw [← g.opposite,h.2.2.2,h.2.2.1]

theorem FaceMap.right_unique {g : Gluing t} {a b c : Fin t × Tetra}
    (h : FaceMap g a b) (k : FaceMap g a c) : b = c := by
  refine Prod.ext (h.2.1.trans k.2.1.symm) (Subtype.ext ?_)
  funext z
  obtain ⟨v,rfl⟩ := g.perm.surjective z
  rw [h.2.2.2,k.2.2.2]

theorem FaceMap.left_unique {g : Gluing t} {a b c : Fin t × Tetra}
    (h : FaceMap g a c) (k : FaceMap g b c) : a = b := by
  refine Prod.ext (h.1.trans k.1.symm) (Subtype.ext ?_)
  funext v
  rw [← h.2.2.2,← k.2.2.2]

def boundary (P : Triangulation t) : Set (Ambient P) :=
  {a | ∃ b : Fin t × Tetra, Quot.mk (Link P) b = a ∧
    ∃ v : Vertex, (b.1,v) ∈ boundaryFaces P ∧ b.2.val v = 0}

namespace Descent
open Topology
variable {X Y : Type} {r : X → X → Prop} {R : Y → Y → Prop} {f : X → Y}

def Lifts (r : X → X → Prop) (f : X → Y) (a b : Y) : Prop :=
  ∀ x, f x = a → ∃ y, f y = b ∧ Quot.mk r x = Quot.mk r y

theorem Lifts.trans {a b c : Y} (h : Lifts r f a b) (k : Lifts r f b c) :
    Lifts r f a c := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  obtain ⟨z,hz,hyz⟩ := k y hy
  exact ⟨z,hz,hxy.trans hyz⟩

def Saturated (r : X → X → Prop) (R : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ a b, R a b → Lifts r f a b ∧ Lifts r f b a

theorem Saturated.lift (h : Saturated r R f) {a b : Y}
    (he : Quot.mk R a = Quot.mk R b) : Lifts r f a b := by
  have he' := Quot.eqvGen_exact he
  clear he
  suffices Lifts r f a b ∧ Lifts r f b a from this.1
  induction he' with
  | rel a b h' => exact h _ _ h'
  | refl => exact ⟨fun x hx => ⟨x,hx,rfl⟩,fun x hx => ⟨x,hx,rfl⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ⟨ih.1.trans ik.1,ik.2.trans ih.2⟩

def Respect (r : X → X → Prop) (R : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ a b, r a b → Quot.mk R (f a) = Quot.mk R (f b)

def descend (h : Respect r R f) : Quot r → Quot R :=
  Quot.lift (fun a => Quot.mk R (f a)) h

theorem descend_injective (hf : Function.Injective f) (h : Respect r R f)
    (hs : Saturated r R f) : Function.Injective (descend h) := by
  intro a b
  induction a using Quot.inductionOn with
  | _ x =>
    induction b using Quot.inductionOn with
    | _ y =>
      intro he
      obtain ⟨z,hz,hxz⟩ := hs.lift (a := f x) (b := f y) he x rfl
      rwa [← hf hz]

theorem descend_preimage (h : Respect r R f) (hs : Saturated r R f) (s : Set (Quot r)) :
    Quot.mk R ⁻¹' (descend h '' s) = f '' (Quot.mk r ⁻¹' s) := by
  ext b
  constructor
  · rintro ⟨a,ha,he⟩
    induction a using Quot.inductionOn with
    | _ x =>
      obtain ⟨y,hy,hxy⟩ := hs.lift (a := f x) (b := b) he x rfl
      exact ⟨y,show Quot.mk r y ∈ s by rwa [← hxy],hy⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Quot.mk r x,hx,rfl⟩

theorem descend_closedEmbedding [TopologicalSpace X] [TopologicalSpace Y]
    (hf : IsClosedEmbedding f) (h : Respect r R f) (hs : Saturated r R f) :
    IsClosedEmbedding (descend h) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_
    (descend_injective hf.injective h hs) ?_
  · exact continuous_quot_lift h (continuous_quot_mk.comp hf.continuous)
  · intro s hs'
    apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
    rw [descend_preimage h hs]
    exact hf.isClosedMap _ (hs'.preimage continuous_quot_mk)

end Descent
end
end HKTile.Straight
