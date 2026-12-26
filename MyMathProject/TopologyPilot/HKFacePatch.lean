import MyMathProject.TopologyPilot.HKMarkedHaken
import MyMathProject.TopologyPilot.HKPL003

/-!
# A regular point from a finite piecewise affine patch

The planar open set can be strictly smaller than the finite polyhedron
supporting the affine formulas. Only on this open set do we compare the
formulas with the ambient chart in the three-sphere.
-/

noncomputable section
namespace HKFacePatch

open Set Topology Geometry HKSpace HKDisk HKDisk.Tube

/-- If finitely many closed sets cover an open set, one of them contains
a neighborhood of a point of that open set. -/
private theorem exists_mem_nhds_of_cover {X ι : Type*} [TopologicalSpace X]
    (C : ι → Set X) (closed : ∀ i, IsClosed (C i)) (t : Set ι) (ht : t.Finite)
    {S : Set X} (op : IsOpen S) (ne : S.Nonempty)
    (cover : ∀ p ∈ S, ∃ i ∈ t, p ∈ C i) :
    ∃ p ∈ S, ∃ i ∈ t, C i ∈ 𝓝 p := by
  induction t, ht using Set.Finite.induction_on generalizing S with
  | empty =>
    obtain ⟨p, hp⟩ := ne
    obtain ⟨i, hi, _⟩ := cover p hp
    exact hi.elim
  | @insert i t _ _ ih =>
    by_cases sub : S ⊆ C i
    · obtain ⟨p, hp⟩ := ne
      exact ⟨p, hp, i, mem_insert i t, Filter.mem_of_superset (op.mem_nhds hp) sub⟩
    · have rest : ∀ p ∈ S \ C i, ∃ j ∈ t, p ∈ C j := by
        intro p hp
        obtain ⟨j, hj, hc⟩ := cover p hp.1
        rcases mem_insert_iff.mp hj with rfl | hj
        · exact (hp.2 hc).elim
        · exact ⟨j, hj, hc⟩
      obtain ⟨p, hp, j, hj, hn⟩ :=
        ih (op.sdiff (closed i)) (Set.not_subset.mp sub) rest
      exact ⟨p, hp.1, j, mem_insert_of_mem i hj, hn⟩

/-- Some affine formula holds on an ambient neighborhood inside the
specified open part of the carrier, even if faces have different dimensions. -/
theorem exists_affine_germ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {S D : Set V} (hf : FinitePiecewiseAffineOn f D)
    (op : IsOpen S) (ne : S.Nonempty) (sub : S ⊆ D) :
    ∃ p ∈ S, ∃ A : V →ᴬ[ℝ] W, ∀ᶠ x in 𝓝 p, f x = A x := by
  obtain ⟨K, hk, rfl, faces⟩ := hf
  obtain ⟨p, hp, s, hs, hn⟩ := exists_mem_nhds_of_cover
    (fun s : Finset V => convexHull ℝ (s : Set V))
    (fun s => s.finite_toSet.isClosed_convexHull ℝ) _ hk op ne
    (fun _ h => SimplicialComplex.mem_space_iff.mp (sub h))
  obtain ⟨A, hA⟩ := faces s hs
  exact ⟨p, hp, A, Filter.mem_of_superset hn (fun _ hx => hA hx)⟩

/-- A finite polyhedral formula that agrees with the disk chart on a
nonempty open subset of the interior of the parameter disk. -/
def PLPatch (a : OpenPartialHomeomorph E S3) : Prop :=
  ∃ (S D : Set plane) (f : plane → E),
    IsOpen S ∧ S.Nonempty ∧ S ⊆ {p : plane | ‖p‖ < 1} ∧ S ⊆ D ∧
    FinitePiecewiseAffineOn f D ∧ ∀ p ∈ S, OnePoint.some (f p) = a p

variable {a : OpenPartialHomeomorph E S3}

/-- In particular, one can take the finite coordinates of the given chart. -/
theorem PLPatch.of_finiteChart {S D : Set plane} (op : IsOpen S) (ne : S.Nonempty)
    (inner : S ⊆ {p : plane | ‖p‖ < 1}) (sub : S ⊆ D)
    (fin : ∀ p ∈ S, a p ∈ finiteChart.target)
    (hf : FinitePiecewiseAffineOn (fun p : plane => finiteChart.symm (a p)) D) :
    PLPatch a :=
  ⟨S, D, _, op, ne, inner, sub, hf, fun p hp => finiteChart.right_inv (fin p hp)⟩

/-- Chart injectivity gives rank two on the affine patch. -/
theorem PLPatch.exists_patch (h : PLPatch a) (sd : disk ⊆ a.source) :
    ∃ p : plane, ‖p‖ < 1 ∧ SpherePlanePatch a p := by
  obtain ⟨S, D, f, op, ne, inner, sub, hf, eq⟩ := h
  obtain ⟨p, hp, A, ha⟩ := exists_affine_germ hf op ne sub
  refine ⟨p, inner hp, sphere_affine_patch sd (inner hp) A.contLinear (A 0) ?_⟩
  filter_upwards [op.mem_nhds hp, ha] with x hx hax
  have hlin : A x = A.contLinear x + A 0 := congrFun A.decomp x
  rw [← hlin, ← hax]
  exact eq x hx

/-- An ambient disk chart with a finite piecewise affine patch in its
parameter plane. The two image equations specify the disk and its rim. -/
def PLCoordinates (K L : Set S3) : Prop :=
  ∃ a : OpenPartialHomeomorph E S3, disk ⊆ a.source ∧ PLPatch a ∧
    a '' disk = K ∧ a '' standard = L

theorem PLCoordinates.coordinates {K L : Set S3} (h : PLCoordinates K L) :
    HKCriterion.Coordinates K L := by
  obtain ⟨a, sd, h, hd, hr⟩ := h
  obtain ⟨p, hp, reg⟩ := h.exists_patch sd
  exact ⟨a, p, sd, hp, reg, hd, hr⟩

end HKFacePatch
