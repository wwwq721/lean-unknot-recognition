import MyMathProject.TopologyPilot.HKDiskGlobal
import MyMathProject.TopologyPilot.HKDiskEssential
import MyMathProject.TopologyPilot.HKSphere

/-!
# A continuous filling in the three-sphere determines longitudinal winding

The deleted point can be chosen outside the larger tube. It need not
be avoided by the filling. The global section is constant near that
point, by the two-sphere extension argument.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric Module HKSpace Line

/-- A stereographic chart whose omitted point is prescribed. -/
theorem punctured (q : S3) :
    ∃ φ : OpenPartialHomeomorph E S3, φ.source = univ ∧ φ.target = {q}ᶜ := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let d := stereographic' 3 (toSphere q)
  refine ⟨d.symm.trans toSphere.symm.toOpenPartialHomeomorph, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    simp [d]
  · rw [OpenPartialHomeomorph.trans_target]
    ext x
    simp [d]

variable {B : Type} [TopologicalSpace B] {r : ℝ}

/-- A compact tube in an open chart has room both for the support of
    the field and for a point beyond that support. -/
theorem room_beyond {e : OpenPartialHomeomorph X B} (hr : 0 < r)
    (sub : solid r ⊆ e.source) :
    ∃ R, r < R ∧ solid R ⊆ e.source ∧ ∃ q : B, q ∉ e '' solid R := by
  obtain ⟨U, V, _, op, hU, hV, box⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_closedBall _ _) e.open_source sub
  obtain ⟨δ, hδ, hs⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op hV
  rw [cthickening_closedBall hδ.le hr.le] at hs
  have big : solid (δ + r) ⊆ e.source := (prod_mono hU hs).trans box
  obtain ⟨R, lt, gt⟩ := exists_between (lt_add_of_pos_left r hδ)
  have subR : solid R ⊆ e.source :=
    fun x hx => big (solid_norm.mpr ((solid_norm.mp hx).trans gt.le))
  let x := atRadius (δ + r) (1,1)
  have eq : ‖x.2‖ = δ + r := by
    change ‖(δ + r) • ((1 : Circle) : ℂ)‖ = δ + r
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (add_pos hδ hr)]
  refine ⟨R, lt, subR, e x, ?_⟩
  rintro ⟨y,hy,he⟩
  have ey := e.injOn (subR hy) (big (solid_norm.mpr eq.le)) he
  have small := solid_norm.mp hy
  rw [ey,eq] at small
  exact gt.not_ge small

variable {e : OpenPartialHomeomorph X S3} {γ : C(Circle,T)}

/-- No avoiding point for the filling and no exterior circle map are required. -/
theorem sphere_winding {D : C(unitInterval × Circle,S3)}
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    (start : ∀ z, D (0,z) = D (0,1)) (avoid : ∀ p, D p ∉ e '' core)
    (edge : ∀ z, D (1,z) = e (atRadius r (γ z))) :
    ∃ p k : ℤ, ContinuousMap.Homotopic γ (model p (p * k)) := by
  obtain ⟨R, big, subR, q, hq⟩ := room_beyond hr sub
  obtain ⟨φ, src, tgt⟩ := punctured q
  have all : ∀ x, x ∈ φ.source := fun x => src.symm ▸ mem_univ x
  have c : IsCompact (e '' solid R) := (isCompact_univ.prod
    (isCompact_closedBall _ _)).image_of_continuousOn (e.continuousOn.mono subR)
  have inside : e '' solid R ⊆ φ.target := by
    rw [tgt]
    exact fun y hy he => hq ((show y = q from he) ▸ hy)
  have out : ∀ y ∉ e '' solid R, frame e R y = (0,(R : ℂ)) :=
    fun y hy => by simp [frame, hy]
  have hR := hr.trans big
  obtain ⟨s,hs⟩ := global_section all (continuous_frame hR subR)
    (frame_nonzero hR subR) c inside (Complex.ofReal_ne_zero.mpr hR.ne') out
  exact winding_of_section hr big subR start avoid edge (subset_univ _) (subset_univ _)
    (s.restrict univ) (fun x => hs x.val)

/-- The embedded disk may pass through any point of the ambient sphere. -/
theorem sphere_disk_winding (hr : 0 < r) (sub : solid r ⊆ e.source)
    {f : disk → S3} (emb : IsEmbedding f)
    (boundary : f '' rim = e '' (atRadius r '' range γ))
    (disj : Disjoint (range f) (e '' core)) :
    ∃ p k : ℤ, ContinuousMap.Homotopic γ (model p (p * k)) := by
  obtain ⟨D,h0,avoid,h1⟩ := fill_of_spanning_disk hr sub emb boundary disj
  exact sphere_winding hr sub h0 avoid h1

end HKDisk.Tube

