import MyMathProject.TopologyPilot.HKPolygonConnect

/-! # Topological projection for one face contraction

Before gluing the rest of the boundary, send the two chosen disks to their
complementary regions of the new disk, and keep all other faces fixed.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {F E V : Type} [DecidableEq F]
  {i : F} {j : {k : F // k ≠ i}} {W : F → List (Dart E)}
  {u : List (Dart E)} {e : E} {f : Dart E → V}
  {A B : Disk → Disk}

/-- Projection of the disjoint union of disks before and after a merge. -/
def projectDisk (i : F) (j : {k : F // k ≠ i}) (A B : Disk → Disk)
    (x : F × Disk) : {k : F // k ≠ i} × Disk :=
  (projectFace i j x.1, if x.1 = i then A x.2 else if x.1 = j.val then B x.2 else x.2)

@[simp] theorem projectDisk_left (x : Disk) : projectDisk i j A B (i,x) = (j,A x) := by
  simp [projectDisk]

@[simp] theorem projectDisk_right (x : Disk) : projectDisk i j A B (j.val,x) = (j,B x) := by
  simp [projectDisk,j.property]

theorem projectDisk_other {k : {k : F // k ≠ i}} (hk : k ≠ j) (x : Disk) :
    projectDisk i j A B (k.val,x) = (k,x) := by
  simp [projectDisk,k.property, show k.val ≠ j.val from fun he => hk (Subtype.ext he)]

variable [DecidableEq E]

def region (W : F → List (Dart E)) (e : E) (t : unitInterval) : Set (F × Disk) :=
  {x | x.2 ∈ sides (W x.1) e t}

theorem Joint.project_surj (h : Joint (W i) (W j.val) u e A B) :
    Surjective (projectDisk i j A B) := by
  rintro ⟨k,z⟩
  by_cases hk : k = j
  · subst k
    rcases h.covers z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨(i,x), projectDisk_left x⟩
    · exact ⟨(j.val,y), projectDisk_right y⟩
  exact ⟨(k.val,z),projectDisk_other hk z⟩

theorem Joint.project_quotient [TopologicalSpace F] [DiscreteTopology F] [Fintype F]
    (h : Joint (W i) (W j.val) u e A B) : IsQuotientMap (projectDisk i j A B) := by
  apply IsQuotientMap.of_surjective_continuous h.project_surj
  apply continuous_prod_of_discrete_left.mpr
  intro k
  rcases face_cases i j k with rfl | rfl | ⟨l,hl,rfl⟩
  · simp only [projectDisk_left]
    exact continuous_const.prodMk h.continuous_left
  · simp only [projectDisk_right]
    exact continuous_const.prodMk h.continuous_right
  · simp only [projectDisk_other hl]
    exact continuous_const.prodMk continuous_id

theorem Joint.project_fibres (h : Joint (W i) (W j.val) u e A B) :
    ∀ x y, projectDisk i j A B x = projectDisk i j A B y →
      x = y ∨ Rel (region W) x y := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  rcases face_cases i j a with ha | ha | ⟨k,hk,ha⟩ <;> subst a <;>
    rcases face_cases i j b with hb | hb | ⟨l,hl,hb⟩ <;> subst b
  · simp only [projectDisk_left, Prod.mk.injEq] at he
    exact Or.inl (congrArg _ (h.injective_left he.2))
  · simp only [projectDisk_left, projectDisk_right, Prod.mk.injEq] at he
    obtain ⟨t,hx,hy⟩ := h.cross _ _ he.2
    exact Or.inr ⟨e,t,hx,hy⟩
  · simp [projectDisk_other hl, Ne.symm hl] at he
  · simp only [projectDisk_left, projectDisk_right, Prod.mk.injEq] at he
    obtain ⟨t,hy,hx⟩ := h.cross _ _ he.2.symm
    exact Or.inr ⟨e,t,hx,hy⟩
  · simp only [projectDisk_right, Prod.mk.injEq] at he
    exact Or.inl (congrArg _ (h.injective_right he.2))
  · simp [projectDisk_other hl, Ne.symm hl] at he
  · simp [projectDisk_other hk, hk] at he
  · simp [projectDisk_other hk, hk] at he
  · rw [projectDisk_other hk, projectDisk_other hl, Prod.mk.injEq] at he
    exact Or.inl (Prod.ext (congrArg Subtype.val he.1) he.2)

theorem Joint.project_kept (h : Joint (W i) (W j.val) u e A B)
    (a : E) (ha : a ≠ e) (t : unitInterval) :
    projectDisk i j A B '' region W a t = region (combine W i j u) a t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨k,x⟩,hx,rfl⟩
    change x ∈ sides (W k) a t at hx
    rcases face_cases i j k with hk | hk | ⟨l,hl,hk⟩ <;> subst k
    · rw [projectDisk_left]
      change A x ∈ sides (combine W i j u j) a t
      rw [combine_self, ← h.kept a ha t]
      exact Or.inl (mem_image_of_mem A hx)
    · rw [projectDisk_right]
      change B x ∈ sides (combine W i j u j) a t
      rw [combine_self, ← h.kept a ha t]
      exact Or.inr (mem_image_of_mem B hx)
    · rw [projectDisk_other hl]
      change x ∈ sides (combine W i j u l) a t
      rw [combine_other hl]
      exact hx
  · rintro ⟨k,x⟩ hx
    change x ∈ sides (combine W i j u k) a t at hx
    by_cases hk : k = j
    · subst k
      rw [combine_self, ← h.kept a ha t] at hx
      rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
      · exact ⟨(i,y),hy,projectDisk_left y⟩
      · exact ⟨(j.val,y),hy,projectDisk_right y⟩
    rw [combine_other hk] at hx
    exact ⟨(k.val,x),hx,projectDisk_other hk x⟩

variable [Fintype F]

omit [DecidableEq F] in
theorem region_empty (h : uses W e = 0) (t : unitInterval) : region W e t = ∅ := by
  ext ⟨k,x⟩
  change x ∈ sides (W k) e t ↔ False
  rw [sides, points_empty (no_use h k)]
  simp

theorem Joint.project_removed (h : Joint (W i) (W j.val) u e A B)
    (hn : uses (combine W i j u) e = 0) (t : unitInterval) :
    (projectDisk i j A B '' region W e t).Subsingleton := by
  obtain ⟨z,hA,hB⟩ := h.removed t
  suffices hs : projectDisk i j A B '' region W e t ⊆ {(j,z)} from
    Set.subsingleton_singleton.anti hs
  rintro _ ⟨⟨k,x⟩,hx,rfl⟩
  change x ∈ sides (W k) e t at hx
  rcases face_cases i j k with rfl | rfl | ⟨l,hl,rfl⟩
  · have h' := mem_image_of_mem A hx
    rw [hA, mem_singleton_iff] at h'
    rw [projectDisk_left, h']
    rfl
  · have h' := mem_image_of_mem B hx
    rw [hB, mem_singleton_iff] at h'
    rw [projectDisk_right, h']
    rfl
  · have hh := no_use hn l
    rw [combine_other hl] at hh
    rw [sides, points_empty hh] at hx
    exact False.elim hx

/-- The gluing spaces before and after contracting a dual edge are homeomorphic. -/
theorem Merged.homeo [TopologicalSpace F] [DiscreteTopology F] [DecidableEq V]
    (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2) :
    Nonempty (Realization W ≃ₜ Realization (combine W i j u)) := by
  obtain ⟨A,B,hg⟩ := h.joint
  apply transport_quotient (C := region W) (D := region (combine W i j u))
    hg.project_quotient hg.project_fibres
  intro a t
  by_cases ha : a = e
  · subst a
    have hn := h.no_use hp
    exact Or.inr ⟨hg.project_removed hn t,region_empty hn t⟩
  exact Or.inl (hg.project_kept a ha t)

end HKPolygon
