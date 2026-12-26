import MyMathProject.TopologyPilot.HKDiskSphereTube

/-!
# Moving curves in a solid tube in the three-sphere

Only the compact tube needs a common Euclidean chart. The filling used
to determine winding may pass through the point omitted from this chart.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric HKSpace

theorem sphere_trans {K L M : Set S3} (h : Ambient3 K L) (g : Ambient3 L M) :
    Ambient3 K M := by
  obtain ⟨F, c, d, a, b⟩ := h
  obtain ⟨G, u, v, s, t⟩ := g
  refine ⟨fun r => (F r).trans (G r), u.comp (continuous_fst.prodMk c),
    d.comp (continuous_fst.prodMk v), ?_, ?_⟩
  · change (F 0).trans (G 0) = Homeomorph.refl S3
    rw [a, s]; rfl
  · change (G 1 ∘ F 1) '' K = M
    rw [← t, ← b, image_image]
    rfl

/-- Conjugate an ambient motion by an arbitrary homeomorphism of S³. -/
theorem sphere_conj {K L : Set S3} (h : Ambient3 K L) (e : S3 ≃ₜ S3) :
    Ambient3 (e '' K) (e '' L) := by
  obtain ⟨F, c, d, a, b⟩ := h
  let G (t : unitInterval) := (e.symm.trans (F t)).trans e
  have k : Continuous (fun p : unitInterval × S3 => (p.1, e.symm p.2)) :=
    continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  refine ⟨G, e.continuous.comp (c.comp k), e.continuous.comp (d.comp k), ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    change e (F 0 (e.symm x)) = x
    simp [a]
  · rw [← b, image_image, image_image]
    apply image_congr
    intro x _
    change e (F 1 (e.symm (e x))) = e (F 1 x)
    rw [e.symm_apply_apply]

/-- Compactify in a chart with any prescribed missing point. -/
theorem compactify_chart {K L : Set S3} {φ : OpenPartialHomeomorph E S3}
    (src : φ.source = univ) {q : S3} (tgt : φ.target = {q}ᶜ)
    (k : K ⊆ φ.target) (l : L ⊆ φ.target)
    (motion : Ambient (φ.symm '' K) (φ.symm '' L)) : Ambient3 K L := by
  have rangeφ : range φ = {q}ᶜ := by
    rw [← tgt]
    refine Subset.antisymm ?_ φ.target_subset_range
    rintro _ ⟨x, rfl⟩
    exact φ.map_source (src.symm ▸ mem_univ _)
  let H := OnePoint.equivOfIsEmbeddingOfRangeEq q φ (φ.isOpenEmbedding src).isEmbedding rangeφ
  have eq {A : Set S3} (sub : A ⊆ φ.target) : H '' inSphere (φ.symm '' A) = A := by
    rw [inSphere, image_image, image_image]
    conv_rhs => rw [← image_id A]
    exact image_congr fun x hx =>
      (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ _).trans (φ.right_inv (sub hx))
  have m := sphere_conj (extend_ambient motion) H
  rwa [eq k, eq l] at m

/-- Transfer a Euclidean construction without a global chart on the
    original ambient sphere. -/
theorem relative_chart {Y : Type} [TopologicalSpace Y] {f : OpenPartialHomeomorph Y S3}
    {A K L : Set Y} (sub : A ⊆ f.source) (k : K ⊆ A) (l : L ⊆ A)
    (outside : ∃ q : S3, q ∉ f '' A)
    (move : ∀ g : OpenPartialHomeomorph Y E, A ⊆ g.source → Ambient (g '' K) (g '' L)) :
    Ambient3 (f '' K) (f '' L) := by
  obtain ⟨q,hq⟩ := outside
  obtain ⟨φ,src,tgt⟩ := punctured q
  have inside : f '' A ⊆ φ.target := by
    rw [tgt]
    exact fun y hy he => hq ((show y = q from he) ▸ hy)
  apply compactify_chart src tgt ((image_mono k).trans inside) ((image_mono l).trans inside)
  rw [image_image, image_image]
  exact move (f.trans φ.symm) (fun x hx => ⟨sub hx, inside ⟨x,hx,rfl⟩⟩)

variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {γ : C(Circle,T)}

/-- A winding pair (p,p*k) for a simple essential curve suffices. -/
theorem sphere_classified (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (simple : Function.Injective γ) (essential : Essential γ)
    {p k : ℤ} (w : ContinuousMap.Homotopic γ (model p (p * k))) :
    Ambient3 (e '' core) (e '' (atRadius r '' range γ)) := by
  obtain ⟨R,big,_,q,hq⟩ := room_beyond hr sub
  have incl : solid r ⊆ solid R := fun _ hx => solid_norm.mpr ((solid_norm.mp hx).trans big.le)
  have c : core ⊆ solid r := by
    rintro _ ⟨z,rfl⟩
    exact ⟨mem_univ _, mem_closedBall_self hr.le⟩
  have d : atRadius r '' range γ ⊆ solid r := by
    rintro _ ⟨z,_,rfl⟩
    exact level_mem hr.le z
  exact relative_chart sub c d ⟨q,fun h => hq (image_mono incl h)⟩
    (fun _ h => classified_ambient classification hr h simple
      (Or.inl (essential.nonzero w)) w (dvd_mul_right _ _))

/-- The filling need not lie in the Euclidean chart used for the tube. -/
theorem sphere_core_to_boundary (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (simple : Function.Injective γ) (essential : Essential γ)
    {f : disk → S3} (emb : IsEmbedding f)
    (boundary : f '' rim = e '' (atRadius r '' range γ))
    (disj : Disjoint (range f) (e '' core)) :
    Ambient3 (e '' core) (e '' (atRadius r '' range γ)) := by
  obtain ⟨p,k,w⟩ := sphere_disk_winding hr sub emb boundary disj
  exact sphere_classified classification hr sub simple essential w

end HKDisk.Tube

