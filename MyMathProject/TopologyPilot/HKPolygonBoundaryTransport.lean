import MyMathProject.TopologyPilot.HKPolygonBoundary

/-! Transport through a quotient, retaining the map on representatives.
The additional equality is needed to track the images of the free sides. -/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {C : E → unitInterval → Set X} {D : E → unitInterval → Set Y}
  {G : X → Y} {k l : E → ℕ}

/-- The comparison map is fixed on representatives, including all points
on marked sides. -/
theorem transport_marked (hg : IsQuotientMap G)
    (hk : ∀ x y, G x = G y → x = y ∨ Rel C x y) (ht : Transports C D G) :
    ∃ H : Quot (Rel C) ≃ₜ Quot (Rel D), ∀ x, H (Quot.mk _ x) = Quot.mk _ (G x) := by
  have hf : ∀ x y, Rel C x y → Quot.mk (Rel D) (G x) = Quot.mk (Rel D) (G y) := by
    rintro x y ⟨e,t,hx,hy⟩
    have hx' := mem_image_of_mem G hx
    have hy' := mem_image_of_mem G hy
    rcases ht e t with he | ⟨hs,_⟩
    · exact Quot.sound ⟨e,t,he ▸ hx',he ▸ hy'⟩
    · exact congrArg _ (hs hx' hy')
  have hconst : ∀ x y, G x = G y → Quot.mk (Rel C) x = Quot.mk (Rel C) y := by
    intro x y h
    exact (hk x y h).elim (congrArg _) Quot.sound
  obtain ⟨g,cg,hgl⟩ := descend hg continuous_quot_mk hconst
  have hr : ∀ u v, Rel D u v → g u = g v := by
    rintro u v ⟨e,t,hu,hv⟩
    rcases ht e t with he | ⟨_,he⟩
    · rw [← he] at hu hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,rfl⟩ := hv
      rw [hgl,hgl]
      exact Quot.sound ⟨e,t,hx,hy⟩
    · rw [he] at hu
      exact False.elim hu
  let f : Quot (Rel C) → Quot (Rel D) := Quot.lift (Quot.mk (Rel D) ∘ G) hf
  let b : Quot (Rel D) → Quot (Rel C) := Quot.lift g hr
  have hbf : LeftInverse b f := fun z => Quot.inductionOn z hgl
  have hfb : RightInverse b f := by
    intro z
    refine Quot.inductionOn z (fun y => ?_)
    obtain ⟨x,rfl⟩ := hg.surjective y
    change f (g (G x)) = _
    rw [hgl]
    rfl
  exact ⟨⟨⟨f,b,hbf,hfb⟩,continuous_quot_lift hf (continuous_quot_mk.comp hg.continuous),
    continuous_quot_lift hr cg⟩,fun _ => rfl⟩

/-- A contraction preserving the multiplicity-one labels and their images
induces a homeomorphism of pairs. -/
theorem transport_free (hg : IsQuotientMap G)
    (hk : ∀ x y, G x = G y → x = y ∨ Rel C x y) (ht : Transports C D G)
    (hc : ∀ e, k e = 1 ↔ l e = 1) (hs : ∀ e, k e = 1 → ∀ t, G '' C e t = D e t) :
    Carries (freeImages C k) (freeImages D l) := by
  obtain ⟨H,hH⟩ := transport_marked hg hk ht
  refine ⟨H, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨e,t,x,hk',hx,rfl⟩,rfl⟩
    exact ⟨e,t,G x,(hc e).mp hk',by rw [← hs e hk' t]; exact mem_image_of_mem G hx,
      (hH x).symm⟩
  · rintro _ ⟨e,t,y,hl,hy,rfl⟩
    have hk' := (hc e).mpr hl
    rw [← hs e hk' t] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨Quot.mk _ x,⟨e,t,x,hk',hx,rfl⟩,hH x⟩

theorem homeo_free (H : X ≃ₜ Y) (he : ∀ e t, H '' C e t = D e t)
    (hc : ∀ e, k e = 1 ↔ l e = 1) : Carries (freeImages C k) (freeImages D l) :=
  transport_free H.isQuotientMap (fun _ _ h => Or.inl (H.injective h))
    (fun e t => Or.inl (he e t)) hc (fun e _ => he e)

variable [DecidableEq E]

theorem rotate_boundary (p q : List (Dart E)) (hn : 0 < (p ++ q).length) :
    Carries (wordRim (p ++ q)) (wordRim (q ++ p)) := by
  obtain ⟨H,h⟩ := rotate_sides p q hn
  apply homeo_free H h
  intro e
  simp [Nat.add_comm]

end HKPolygon
