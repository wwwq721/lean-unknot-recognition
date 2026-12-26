import MyMathProject.TopologyPilot.HKLoopInput

/-!
# Enlarging the domain of a disk product

An embedding of a compact set gives a chart at all points for which
both the point and its image lie in the respective interiors.
-/
noncomputable section
namespace HKThicken
open Set Metric Topology HKRim HKSpace HKDisk.Tube HKExterior

theorem compactChart {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty A] [T2Space B] {K : Set A} {F : A → B}
    (ck : IsCompact K) (cf : ContinuousOn F K) (hf : InjOn F K) :
    ∃ a : OpenPartialHomeomorph A B, ∀ x ∈ interior K, F x ∈ interior (F '' K) →
      x ∈ a.source ∧ a x = F x := by
  let U := interior K ∩ F ⁻¹' interior (F '' K)
  have sub : U ⊆ K := fun _ h => interior_subset h.1
  have op : IsOpen U :=
    (cf.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior
  have ho : IsOpenMap (U.domRestrict F) := by
    intro s hs
    obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hs
    have eq : U.domRestrict F '' ((Subtype.val : U → A) ⁻¹' W) =
        interior (F '' K) \ F '' (K \ (W ∩ interior K)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        refine ⟨x.property.2,?_⟩
        rintro ⟨z,hz,heq⟩
        have h : z = x.val := hf hz.1 (sub x.property) heq
        exact hz.2 (h.symm ▸ (show x.val ∈ W ∩ interior K from ⟨hx,x.property.1⟩))
      · rintro ⟨hy,hn⟩
        obtain ⟨x,hx,rfl⟩ := interior_subset hy
        have hw : x ∈ W ∩ interior K := by
          by_contra h
          exact hn ⟨x,⟨hx,h⟩,rfl⟩
        exact ⟨⟨x,hw.2,hy⟩,hw.1,rfl⟩
    rw [eq]
    exact isOpen_interior.inter
      ((ck.diff (hW.inter isOpen_interior)).image_of_continuousOn
        (cf.mono sdiff_subset)).isClosed.isOpen_compl
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict ((hf.mono sub).toPartialEquiv F U)
    (cf.mono sub) ho op,fun _ hx hy => ⟨⟨hx,hy⟩,rfl⟩⟩

abbrev Z := V × ℝ
def box : Set Z := closedBall 0 1 ×ˢ Icc (-1) 1
def band : Set Z := sphere 0 1 ×ˢ Icc (-1) 1
def ringSet : Set Z :=
  {x : Z | 1 ≤ ‖x.1‖} ∩ (closedBall 0 (3/2) ×ˢ Icc (-1) 1)
def bigBox : Set Z := box ∪ ringSet

theorem compact_box : IsCompact box :=
  (isCompact_closedBall _ _).prod isCompact_Icc

theorem compact_ring : IsCompact ringSet :=
  ((isCompact_closedBall _ _).prod isCompact_Icc).inter_left
    (isClosed_le continuous_const continuous_fst.norm)

theorem compact_big : IsCompact bigBox := compact_box.union compact_ring

theorem box_norm {x : Z} (hx : x ∈ box) : ‖x.1‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using hx.1

theorem ring_norm {x : Z} (hx : x ∈ ringSet) : ‖x.1‖ ≤ 3/2 := by
  simpa only [mem_closedBall,dist_zero_right] using hx.2.1

theorem ring_pos {x : Z} (hx : x ∈ ringSet) : 0 < ‖x.1‖ :=
  lt_of_lt_of_le one_pos hx.1

theorem box_of_ring {x : Z} (hx : x ∈ ringSet) (h : ‖x.1‖ = 1) : x ∈ box :=
  ⟨by simpa only [mem_closedBall,dist_zero_right] using h.le,hx.2.2⟩

theorem center_interior {v : V} (hv : v ∈ closedBall 0 1) : (v,(0 : ℝ)) ∈ interior bigBox := by
  refine mem_interior.mpr ⟨ball 0 (3/2) ×ˢ Ioo (-1) 1,?_,isOpen_ball.prod isOpen_Ioo,?_,?_⟩
  · rintro x ⟨hx,ht⟩
    have ht' := Ioo_subset_Icc_self ht
    by_cases h : ‖x.1‖ ≤ 1
    · exact Or.inl ⟨by simpa only [mem_closedBall,dist_zero_right] using h,ht'⟩
    · exact Or.inr ⟨le_of_not_ge h,ball_subset_closedBall hx,ht'⟩
  · exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hv) (by norm_num))
  · constructor <;> norm_num

def foot (x : Z) : Z := (‖x.1‖⁻¹ • x.1,x.2)

theorem foot_cont : ContinuousOn foot ringSet := by
  exact ((continuous_fst.norm.continuousOn.inv₀ fun _ h => (ring_pos h).ne').smul
    continuous_fst.continuousOn).prodMk continuous_snd.continuousOn

theorem foot_mem {x : Z} (hx : x ∈ ringSet) : foot x ∈ band := by
  refine ⟨?_,hx.2.2⟩
  rw [mem_sphere,dist_zero_right]
  change ‖‖x.1‖⁻¹ • x.1‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ring_pos hx)),
    inv_mul_cancel₀ (ring_pos hx).ne']

theorem band_box : band ⊆ box := prod_mono sphere_subset_closedBall subset_rfl

theorem foot_unit {x : Z} (h : ‖x.1‖ = 1) : foot x = x := by simp [foot,h]

theorem foot_ext {x y : Z} (hy : y ∈ ringSet)
    (hn : ‖x.1‖ = ‖y.1‖) (hf : foot x = foot y) : x = y := by
  have eq : ‖x.1‖⁻¹ • x.1 = ‖y.1‖⁻¹ • y.1 := congrArg Prod.fst hf
  rw [hn] at eq
  exact Prod.ext (smul_right_injective V (inv_ne_zero (ring_pos hy).ne') eq)
    (congrArg (fun z : Z => z.2) hf : (foot x).2 = (foot y).2)

end HKThicken
end
