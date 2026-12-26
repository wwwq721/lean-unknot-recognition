import MyMathProject.TopologyPilot.HKDiskFill
import MyMathProject.TopologyPilot.HKDiskCompress

/-!
# Compression with no input slopes

The sole surface-theoretic hypothesis is isolated in TorusClassification.
The disk gives the winding constraint without an independently supplied
calculation or a preferred framing.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric

/-- Contract any parametrization of a curve in an embedded disk. -/
theorem contract_in_disk {B : Type} [TopologicalSpace B] {f : disk → B}
    (emb : IsEmbedding f) {g : Circle → B} (cg : Continuous g)
    (sub : ∀ z, g z ∈ range f) :
    ∃ D : C(unitInterval × Circle,B), (∀ z, D (0,z) = D (0,1)) ∧
      (∀ p, D p ∈ range f) ∧ ∀ z, D (1,z) = g z := by
  choose u hu using sub
  have cu : Continuous u := emb.continuous_iff.mpr (by
    rw [show f ∘ u = g from funext hu]
    exact cg)
  let H (p : unitInterval × Circle) : disk :=
    ⟨(p.1 : ℝ) • (u p.2 : E), by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans (u p.2).property.1
      · rw [PiLp.smul_apply, (u p.2).property.2, smul_zero]⟩
  have ch : Continuous H := by
    apply Continuous.subtype_mk
    exact continuous_fst.subtype_val.smul (cu.comp continuous_snd).subtype_val
  refine ⟨⟨f ∘ H, emb.continuous.comp ch⟩, fun z => ?_, fun p => ⟨H p, rfl⟩, fun z => ?_⟩
  · exact congrArg f (show H (0,z) = H (0,1) from Subtype.ext (by simp [H]))
  · exact (congrArg f (show H (1,z) = u z from Subtype.ext (by simp [H]))).trans (hu z)

variable {B : Type} [TopologicalSpace B] {r : ℝ} {γ : C(Circle,T)}

/-- No injectivity of the boundary parametrization is needed here. -/
theorem fill_of_spanning_disk {e : OpenPartialHomeomorph X B}
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    {f : disk → B} (emb : IsEmbedding f)
    (boundary : f '' rim = e '' (atRadius r '' range γ))
    (disj : Disjoint (range f) (e '' core)) :
    ∃ D : C(unitInterval × Circle,B), (∀ z, D (0,z) = D (0,1)) ∧
      (∀ p, D p ∉ e '' core) ∧ ∀ z, D (1,z) = e (atRadius r (γ z)) := by
  have cg : Continuous (fun z => e (atRadius r (γ z))) :=
    e.continuousOn.comp_continuous (by unfold atRadius; fun_prop)
      (fun z => sub (level_mem hr.le (γ z)))
  have inside (z : Circle) : e (atRadius r (γ z)) ∈ range f := by
    refine image_subset_range f rim ?_
    rw [boundary]
    exact ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨D, h0, inD, h1⟩ := contract_in_disk emb cg inside
  exact ⟨D, h0, fun p => Set.disjoint_left.mp disj (inD p), h1⟩

/-- Essential means not freely homotopic to the constant (1,1). -/
def Essential (γ : C(Circle,T)) : Prop := ¬ ContinuousMap.Homotopic γ (model 0 0)

theorem Essential.nonzero (h : Essential γ) {p k : ℤ}
    (w : ContinuousMap.Homotopic γ (model p (p * k))) : p ≠ 0 := by
  rintro rfl
  exact h (by simpa only [zero_mul] using w)

variable {e : OpenPartialHomeomorph X E}

/-- From an arbitrary embedded disk disjoint from the core, classify
    its essential boundary and move the core to it. -/
theorem core_to_boundary (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source) (simple : Function.Injective γ)
    (essential : Essential γ) {f : disk → E} (emb : IsEmbedding f)
    (boundary : f '' rim = shell e r (range γ))
    (disj : Disjoint (range f) (e '' core)) :
    Ambient (e '' core) (shell e r (range γ)) := by
  obtain ⟨D, start, avoid, edge⟩ := fill_of_spanning_disk hr sub emb boundary disj
  obtain ⟨p, k, w⟩ := winding_of_fill hr sub start avoid edge
  exact classified_ambient classification hr sub simple (Or.inl (essential.nonzero w)) w
    (dvd_mul_right _ _)

/-- A locally charted compressing disk with one regular interior point
    suffices. No slope or exterior-map hypothesis is used. -/
theorem essential_compression (classification : TorusClassification)
    (hr : 0 < r) {b : X → E} (bi : InjOn b (solid r))
    (bl : IsLocalHomeomorphOn b (solid r))
    (simple : Function.Injective γ) (essential : Essential γ)
    {f : E → E} (fi : InjOn f disk) (fl : IsLocalHomeomorphOn f disk)
    {x : plane} (hx : ‖x‖ < 1) (reg : PlanePatch f x)
    (boundary : f '' standard = b '' (atRadius r '' range γ))
    (disj : Disjoint (f '' disk) (b '' core)) : Ambient (b '' core) standard := by
  obtain ⟨chart, sub, rfl⟩ :=
    compact_coordinates (isCompact_univ.prod (isCompact_closedBall _ _)) bi bl
  let _ : CompactSpace disk := isCompact_iff_compactSpace.mp disk_compact
  let g : disk → E := fun y => f y
  have cg : Continuous g := fl.continuousOn.comp_continuous continuous_subtype_val
    (fun y => y.property)
  have emb : IsEmbedding g := (cg.isClosedEmbedding
    (fun u v h => Subtype.ext (fi u.property v.property h))).isEmbedding
  have bd : g '' rim = chart '' (atRadius r '' range γ) := by
    rw [← boundary, ← val_image_rim, image_image]
  have avoid : Disjoint (range g) (chart '' core) := disj.mono_left (by
    rintro _ ⟨y,rfl⟩
    exact ⟨y, y.property, rfl⟩)
  have m := core_to_boundary classification hr sub simple essential emb bd avoid
  have regdisk := assembled_patch fi fl hx reg
  rw [boundary] at regdisk
  exact m.trans (regularDisk_ambient regdisk)

end HKDisk.Tube

