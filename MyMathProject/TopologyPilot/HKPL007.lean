-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.MetricSpace.Thickening
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL006

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.CoreRegionCompatibility
section
/-!
# Agreement of box extensions on overlapping regions

The intersection face controls an overlap. Projection to either
larger core stays in that face's region, and nested projection
compatibility preserves its core base. Fields already constant
along the smaller boxes therefore agree at the overlap point and
the new core base. See Cairns 1940, pp. 803--805, and M76
derivation 45.
-/

set_option autoImplicit false

open Set

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι]

/-- A face region with the strict global threshold bound has a
nonempty face label. See Cairns p. 803 and M76 derivation 45. -/
theorem nonempty_of_mem_faceRegion {s : Finset ι} {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ}
    (hq : q ∈ faceRegion s η) : s.Nonempty := by
  have hm := residualMass_pos_of_mem_faceRegion s hη hbound ⟨q, hq⟩
  change 0 < residualMass s η q at hm
  by_contra hs
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, residualMass, Finset.sum_empty] at hm
  exact (lt_irrefl (0 : ℝ)) hm

variable [DecidableEq ι]

/-- A point common to two face regions also belongs to their
intersection face's region. See Cairns p. 803 and M76 derivation 45. -/
theorem mem_faceRegion_inter {s t : Finset ι} {η : ℝ} {q : ι → ℝ}
    (hs : q ∈ faceRegion s η) (ht : q ∈ faceRegion t η) :
    q ∈ faceRegion (s ∩ t) η := by
  refine ⟨hs.1, fun i hi => hs.2.1 i (Finset.mem_inter.mp hi).1, fun i hi => ?_⟩
  by_cases his : i ∈ s
  · exact ht.2.2 i (fun hit => hi (Finset.mem_inter.mpr ⟨his, hit⟩))
  · exact hs.2.2 i his

/-- On an overlap with a nested smaller face, projection to the
larger core stays in the smaller face region.
See Cairns pp. 803--805 and M76 derivation 45. -/
theorem projectToFace_mem_faceRegion_of_subset {r s : Finset ι} (hrs : r ⊆ s)
    {η : ℝ} (hη : 0 ≤ η) (hbound : (Fintype.card ι : ℝ) * η < 1)
    {q : ι → ℝ} (hs : q ∈ faceRegion s η) (hr : q ∈ faceRegion r η) :
    projectToFace s η q ∈ faceRegion r η := by
  have hcore := projectToFace_mem_core s hη hbound ⟨q, hs⟩
  refine ⟨projectToFace_mem_stdSimplex s hη hbound ⟨q, hs⟩,
    fun i hi => hcore.1 ⟨i, hrs hi⟩, fun i hi => ?_⟩
  by_cases his : i ∈ s
  · have he := coordinate_eq_of_mem_faceRegions hs hr his hi
    simp only [projectToFace, if_pos his, he, sub_self, zero_mul, zero_div, add_zero, le_refl]
  · simpa only [projectToFace, if_neg his] using hη

/-- Nested core projections compose for region points; their
required positivity follows from the region hypotheses.
See Cairns pp. 803--805 and M76 derivation 45. -/
theorem projectToFace_projectToFace_of_mem_faceRegions {r s : Finset ι} (hrs : r ⊆ s)
    {η : ℝ} (hη : 0 ≤ η) (hbound : (Fintype.card ι : ℝ) * η < 1)
    {q : ι → ℝ} (hs : q ∈ faceRegion s η) (hr : q ∈ faceRegion r η) :
    projectToFace r η (projectToFace s η q) = projectToFace r η q := by
  apply projectToFace_projectToFace hrs η q
  · simpa only [Fintype.card_coe] using (sub_pos.mpr (face_threshold_bound s hη hbound)).ne'
  · exact (residualMass_pos_of_mem_faceRegion r hη hbound ⟨q, hr⟩).ne'
  · exact (residualMass_pos_of_mem_faceRegion s hη hbound ⟨q, hs⟩).ne'

/-- Constancy on the intersection face's boxes makes the old
field agree at an overlap point and the new core base. No topology
on the target is needed for this exact identity.
See Cairns pp. 803--805 and M76 derivation 45. -/
theorem field_eq_at_coreBase_of_overlap {Y : Type*} {s t : Finset ι}
    {η : ℝ} (hη : 0 ≤ η) (hbound : (Fintype.card ι : ℝ) * η < 1)
    (f : (ι → ℝ) → Y)
    (hf : ∀ z ∈ faceRegion (s ∩ t) η, f z = f (projectToFace (s ∩ t) η z))
    {q : ι → ℝ} (hs : q ∈ faceRegion s η) (ht : q ∈ faceRegion t η) :
    f (projectToFace s η q) = f q := by
  have hr := mem_faceRegion_inter hs ht
  have hp := projectToFace_mem_faceRegion_of_subset Finset.inter_subset_left hη hbound hs hr
  rw [hf _ hp, projectToFace_projectToFace_of_mem_faceRegions
    Finset.inter_subset_left hη hbound hs hr, ← hf q hr]

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricCoreComplex
section
/-!
# Core regions on a finite barycentric complex

Global barycentric coordinates make the box bases independent of
the containing simplex. A positive threshold makes every region
label an actual face. See Cairns 1940, Sections 7--8, pp. 802--805,
and M76 derivation 49.
-/

set_option autoImplicit false

open Set

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Zero extension of face coordinates into the common barycentric
space. See Cairns pp. 802--803 and M76 derivation 49. -/
noncomputable def faceInclusion (s : Finset ι) : (s → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => if hi : i ∈ s then
    ContinuousLinearMap.proj ⟨i, hi⟩ else 0)

omit [Fintype ι] in
/-- Face coordinates are unchanged by their zero extension.
See Cairns pp. 802--803 and M76 derivation 49. -/
theorem faceInclusion_apply_mem (s : Finset ι) (q : s → ℝ) {i : ι} (hi : i ∈ s) :
    faceInclusion s q i = q ⟨i, hi⟩ := by
  simp only [faceInclusion, ContinuousLinearMap.pi_apply, dif_pos hi,
    ContinuousLinearMap.proj_apply]

omit [Fintype ι] in
/-- Coordinates outside the chosen face vanish under zero extension.
See Cairns pp. 802--803 and M76 derivation 49. -/
theorem faceInclusion_apply_notMem (s : Finset ι) (q : s → ℝ) {i : ι} (hi : i ∉ s) :
    faceInclusion s q i = 0 := by
  simp only [faceInclusion, ContinuousLinearMap.pi_apply, dif_neg hi,
    zero_apply]

/-- Zero extension retains the sum of barycentric coordinates.
See Cairns pp. 802--803 and M76 derivation 49. -/
theorem sum_faceInclusion (s : Finset ι) (q : s → ℝ) :
    ∑ i, faceInclusion s q i = ∑ i, q i := by
  have he : (∑ i, faceInclusion s q i) = ∑ i ∈ s, faceInclusion s q i := by
    symm
    apply Fintype.sum_subset
    intro i hi
    by_contra his
    exact hi (faceInclusion_apply_notMem s q his)
  rw [he, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl (fun i _ => faceInclusion_apply_mem s q i.property)

/-- A closed face simplex in common barycentric coordinates.
See Cairns pp. 802--803 and M76 derivation 49. -/
def barycentricFace (s : Finset ι) : Set (ι → ℝ) :=
  {q | q ∈ stdSimplex ℝ ι ∧ ∀ i ∉ s, q i = 0}

omit [DecidableEq ι] in
/-- A face simplex is closed in the common coordinate space.
See Cairns p. 803 and M76 derivation 49. -/
theorem isClosed_barycentricFace (s : Finset ι) : IsClosed (barycentricFace s) := by
  have he : barycentricFace s = stdSimplex ℝ ι ∩
      ⋂ i ∉ s, {q : ι → ℝ | q i = 0} := by
    ext q
    simp only [barycentricFace, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (isClosed_stdSimplex ℝ ι).inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

omit [DecidableEq ι] in
/-- Every face simplex is compact. See Cairns p. 803 and
M76 derivation 49. -/
theorem isCompact_barycentricFace (s : Finset ι) : IsCompact (barycentricFace s) :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (isClosed_barycentricFace s) (fun _ h => h.1)

/-- Zero extension embeds a closed core into its actual face simplex.
See Cairns pp. 802--803 and M76 derivation 49. -/
theorem faceInclusion_mem_barycentricFace (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    {q : s → ℝ} (hq : q ∈ stdSimplexCore s η) : faceInclusion s q ∈ barycentricFace s := by
  refine ⟨⟨fun i => ?_, (sum_faceInclusion s q).trans hq.2⟩,
    fun i hi => faceInclusion_apply_notMem s q hi⟩
  by_cases hi : i ∈ s
  · rw [faceInclusion_apply_mem s q hi]
    exact hη.trans (hq.1 ⟨i, hi⟩)
  · rw [faceInclusion_apply_notMem s q hi]

/-- An embedded core lies in its own closed face region.
See Cairns p. 803 and M76 derivation 49. -/
theorem faceInclusion_mem_faceRegion (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    {q : s → ℝ} (hq : q ∈ stdSimplexCore s η) : faceInclusion s q ∈ faceRegion s η := by
  refine ⟨(faceInclusion_mem_barycentricFace s hη hq).1, ?_, ?_⟩
  · intro i hi
    rw [faceInclusion_apply_mem s q hi]
    exact hq.1 ⟨i, hi⟩
  · intro i hi
    simpa only [faceInclusion_apply_notMem s q hi] using hη

/-- The rational core base belongs to its actual face simplex.
See Cairns pp. 803--805 and M76 derivation 49. -/
theorem projectToFace_mem_barycentricFace (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ}
    (hq : q ∈ faceRegion s η) : projectToFace s η q ∈ barycentricFace s := by
  refine ⟨projectToFace_mem_stdSimplex s hη hbound ⟨q, hq⟩, ?_⟩
  intro i hi
  simp only [projectToFace, if_neg hi]

omit [Fintype ι] in
/-- Zero extension recovers the full rational projection from its
face coordinates. See Cairns pp. 803--805 and M76 derivation 49. -/
theorem faceInclusion_projectToFace (s : Finset ι) (η : ℝ) (q : ι → ℝ) :
    faceInclusion s (fun i : s => projectToFace s η q i) = projectToFace s η q := by
  ext i
  by_cases hi : i ∈ s
  · exact faceInclusion_apply_mem s _ hi
  · simp only [faceInclusion_apply_notMem s _ hi, projectToFace, if_neg hi]

omit [DecidableEq ι] in
/-- Positive thresholds force a region label to lie in any face
containing the point. See Cairns p. 803 and M76 derivation 49. -/
theorem subset_of_mem_barycentricFace_faceRegion {s t : Finset ι} {η : ℝ} (hη : 0 < η)
    {q : ι → ℝ} (hqt : q ∈ barycentricFace t) (hqs : q ∈ faceRegion s η) : s ⊆ t := by
  intro i hi
  by_contra hit
  have h := hqs.2.1 i hi
  rw [hqt.2 i hit] at h
  exact hη.not_ge h

end StdSimplexCore

namespace PreAbstractSimplicialComplex

open StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite complex's carrier in common barycentric coordinates.
See Cairns pp. 802--803 and M76 derivation 49. -/
def barycentricSpace (A : PreAbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  ⋃ s ∈ A.faces, barycentricFace s

omit [DecidableEq ι] in
/-- The barycentric carrier of a complex on finitely many labels
is compact. See Cairns p. 803 and M76 derivation 49. -/
theorem isCompact_barycentricSpace (A : PreAbstractSimplicialComplex ι) :
    IsCompact A.barycentricSpace :=
  (Set.toFinite A.faces).isCompact_biUnion (fun s _ => isCompact_barycentricFace s)

omit [DecidableEq ι] in
/-- A face simplex lies in the barycentric carrier.
See Cairns p. 803 and M76 derivation 49. -/
theorem barycentricFace_subset_barycentricSpace (A : PreAbstractSimplicialComplex ι)
    {s : Finset ι} (hs : s ∈ A.faces) : barycentricFace s ⊆ A.barycentricSpace :=
  subset_iUnion₂_of_subset s hs Subset.rfl

/-- The closed union of a core's boxes over all incident simplexes.
See Cairns (7.4), p. 803 and M76 derivation 49. -/
def coreRegion (A : PreAbstractSimplicialComplex ι) (s : Finset ι) (η : ℝ) : Set (ι → ℝ) :=
  A.barycentricSpace ∩ faceRegion s η

omit [DecidableEq ι] in
/-- Each core region on the entire complex is compact.
See Cairns p. 803 and M76 derivation 49. -/
theorem isCompact_coreRegion (A : PreAbstractSimplicialComplex ι) (s : Finset ι) (η : ℝ) :
    IsCompact (A.coreRegion s η) :=
  A.isCompact_barycentricSpace.inter_right (isClosed_faceRegion s η)

/-- Core projections stay in the corresponding region on the
whole complex. See Cairns pp. 803--805 and M76 derivation 49. -/
theorem projectToFace_mem_coreRegion (A : PreAbstractSimplicialComplex ι)
    {s : Finset ι} (hs : s ∈ A.faces) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ}
    (hq : q ∈ faceRegion s η) : projectToFace s η q ∈ A.coreRegion s η := by
  refine ⟨A.barycentricFace_subset_barycentricSpace hs
    (projectToFace_mem_barycentricFace s hη hbound hq), ?_⟩
  rw [← faceInclusion_projectToFace s η q]
  exact faceInclusion_mem_faceRegion s hη (projectToFace_mem_core s hη hbound ⟨q, hq⟩)

omit [DecidableEq ι] in
/-- The actual nonempty face regions cover the entire finite
complex. See Cairns p. 803 and M76 derivation 49. -/
theorem exists_mem_coreRegion (A : PreAbstractSimplicialComplex ι)
    {η : ℝ} (hη : 0 < η) (hbound : (Fintype.card ι : ℝ) * η < 1)
    {q : ι → ℝ} (hq : q ∈ A.barycentricSpace) :
    ∃ s ∈ A.faces, q ∈ A.coreRegion s η := by
  classical
  obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hq
  obtain ⟨s, hs, _, hqs⟩ := exists_mem_faceRegion hη.le hbound hqt.1
  have hst := subset_of_mem_barycentricFace_faceRegion hη hqt hqs
  exact ⟨s, (A.isRelLowerSet_faces ht).2 hst hs, hq, hqs⟩

end PreAbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricSplit
section
/-!
# Splitting barycentric coordinates into two vertex blocks

Positive block masses give normalized endpoints in complementary
faces. Their convex interpolation retains these endpoints. This
is the algebra of regular slab coordinates in Alexander 1924,
pp. 6--7; see M76 derivation 92.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- At threshold zero the core projection is ordinary
normalization of the coordinates in a face. See Alexander
pp. 6--7 and M76 derivation 92. -/
theorem projectToFace_zero_apply (s : Finset ι) (q : ι → ℝ) (i : ι) :
    projectToFace s 0 q i = if i ∈ s then q i / (∑ j ∈ s, q j) else 0 := by
  simp only [projectToFace, residualMass, sub_zero, mul_zero, sub_zero,
    zero_add, mul_one]

/-- Normalizing a positive block gives a probability vector
supported in that block. See M76 derivation 92. -/
theorem projectToFace_zero_mem (s : Finset ι) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < ∑ i ∈ s, q i) :
    projectToFace s 0 q ∈ barycentricFace s := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [projectToFace_zero_apply]
    split_ifs
    · exact div_nonneg (hq i) hm.le
    · exact le_refl _
  · have he : (∑ i, projectToFace s 0 q i) = ∑ i ∈ s, projectToFace s 0 q i := by
      symm
      apply Fintype.sum_subset
      intro i hi
      by_contra his
      exact hi (by simp [projectToFace_zero_apply, his])
    rw [he]
    exact sum_projectToFace s 0 q (by simpa [residualMass] using hm.ne')
  · intro i hi
    simp [projectToFace_zero_apply, hi]

omit [Fintype ι] in
/-- Normalizing a block cannot introduce a new nonzero
coordinate. See Alexander p. 6 and M76 derivation 92. -/
theorem projectToFace_zero_support (s : Finset ι) {q : ι → ℝ} {i : ι}
    (hi : q i = 0) : projectToFace s 0 q i = 0 := by
  simp [projectToFace_zero_apply, hi]

/-- A positive block of a point in any face stays in that
face after normalization. See M76 derivation 92. -/
theorem projectToFace_zero_mem_of_mem {s t : Finset ι} {q : ι → ℝ}
    (hq : q ∈ barycentricFace t) (hm : 0 < ∑ i ∈ s, q i) :
    projectToFace s 0 q ∈ barycentricFace t :=
  ⟨(projectToFace_zero_mem s hq.1.1 hm).1,
    fun i hi => projectToFace_zero_support s (hq.2 i hi)⟩

omit [Fintype ι] in
/-- Normalization varies continuously where the block mass
does not vanish. See Alexander p. 6 and M76 derivation 92. -/
theorem continuousOn_projectToFace_zero (s : Finset ι) :
    ContinuousOn (projectToFace s 0) {q | (∑ i ∈ s, q i) ≠ 0} := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [projectToFace_zero_apply, if_pos hi]
    exact (continuous_apply i).continuousOn.div
      (continuous_finsetSum s (fun j _ => continuous_apply j)).continuousOn (fun _ h => h)
  · simp only [projectToFace_zero_apply, if_neg hi]
    exact continuousOn_const

/-- Mixing two complementary normalized endpoints has the
specified mass in the first block. See M76 derivation 92. -/
theorem sum_mix_on_face {s : Finset ι} {u v : ι → ℝ}
    (hu : u ∈ barycentricFace s) (hv : v ∈ barycentricFace sᶜ) (t : ℝ) :
    (∑ i ∈ s, ((1 - t) • u + t • v) i) = 1 - t := by
  have husum : ∑ i ∈ s, u i = 1 := by
    rw [Fintype.sum_subset (fun i hi => by_contra fun hn => hi (hu.2 i hn))]
    exact hu.1.2
  have hvsum : ∑ i ∈ s, v i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact hv.2 i (by simpa using hi)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, husum, hvsum, mul_one, mul_zero, add_zero]

/-- Positive mixing in complementary faces retains the first
normalized endpoint. See Alexander pp. 6--7 and M76 derivation 92. -/
theorem projectToFace_zero_mix {s : Finset ι} {u v : ι → ℝ}
    (hu : u ∈ barycentricFace s) (hv : v ∈ barycentricFace sᶜ)
    {t : ℝ} (ht : t ≠ 1) :
    projectToFace s 0 ((1 - t) • u + t • v) = u := by
  ext i
  rw [projectToFace_zero_apply, sum_mix_on_face hu hv]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    have hvi : v i = 0 := hv.2 i (by simpa using hi)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvi, mul_zero, add_zero]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm ht))
  · rw [if_neg hi, hu.2 i hi]

/-- Complementary positive masses reconstruct the original
probability vector from its normalized endpoints.
See Alexander pp. 6--7 and M76 derivation 92. -/
theorem mix_projectToFace_zero {s : Finset ι} {q : ι → ℝ}
    (hq : q ∈ stdSimplex ℝ ι)
    (hm : (∑ i ∈ s, q i) ≠ 0) (hn : (∑ i ∈ sᶜ, q i) ≠ 0) :
    (1 - ∑ i ∈ sᶜ, q i) • projectToFace s 0 q +
      (∑ i ∈ sᶜ, q i) • projectToFace sᶜ 0 q = q := by
  have hsum : (∑ i ∈ s, q i) + ∑ i ∈ sᶜ, q i = 1 := by
    rw [Finset.sum_add_sum_compl]
    exact hq.2
  have he : 1 - (∑ i ∈ sᶜ, q i) = ∑ i ∈ s, q i := by linarith
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, projectToFace_zero_apply, he]
  by_cases hi : i ∈ s
  · simp only [hi, Finset.mem_compl, not_true_eq_false, if_true, if_false,
      mul_zero, add_zero]
    exact mul_div_cancel₀ _ hm
  · simp only [hi, Finset.mem_compl, not_false_eq_true, if_true, if_false,
      mul_zero, zero_add]
    exact mul_div_cancel₀ _ hn

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricMix
section
/-!
# Interpolating complementary barycentric endpoints

The interpolation retains both normalized endpoints, composes
by replacing its parameter, and preserves every containing face.
See Alexander 1924, pp. 6--7 and M76 derivation 92.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized endpoint in the complementary face is
retained when its mixing coefficient is nonzero.
See Alexander pp. 6--7 and M76 derivation 92. -/
theorem projectToFace_zero_mix_compl {s : Finset ι} {u v : ι → ℝ}
    (hu : u ∈ barycentricFace s) (hv : v ∈ barycentricFace sᶜ)
    {t : ℝ} (ht : t ≠ 0) :
    projectToFace sᶜ 0 ((1 - t) • u + t • v) = v := by
  have h := projectToFace_zero_mix hv (by simpa using hu)
    (t := 1 - t) (by intro he; apply ht; linarith)
  simpa only [sub_sub_cancel, add_comm] using h

omit [DecidableEq ι] in
/-- Every closed barycentric face is convex.
See Hudson pp. 12--15 and M76 derivation 92. -/
theorem convex_barycentricFace (s : Finset ι) : Convex ℝ (barycentricFace s) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_stdSimplex ℝ ι hu.1 hv.1 ha hb hab, ?_⟩
  intro i hi
  simp only [Pi.add_apply, Pi.smul_apply, hu.2 i hi, hv.2 i hi, smul_zero, add_zero]

/-- Interpolation between the normalized coordinates on two
complementary vertex blocks. Geometric use requires positive
block masses. See Alexander pp. 6--7 and M76 derivation 92. -/
noncomputable def splitMix (s : Finset ι) (t : ℝ) (q : ι → ℝ) : ι → ℝ :=
  (1 - t) • projectToFace s 0 q + t • projectToFace sᶜ 0 q

/-- Block interpolation preserves every face containing the
original point. See Alexander pp. 6--7 and M76 derivation 92. -/
theorem splitMix_mem_barycentricFace {s r : Finset ι} {q : ι → ℝ}
    (hq : q ∈ barycentricFace r) (hm : 0 < ∑ i ∈ s, q i)
    (hn : 0 < ∑ i ∈ sᶜ, q i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    splitMix s t q ∈ barycentricFace r :=
  convex_barycentricFace r (projectToFace_zero_mem_of_mem hq hm)
    (projectToFace_zero_mem_of_mem hq hn) (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Interpolation retains its first normalized endpoint.
See Alexander pp. 6--7 and M76 derivation 92. -/
theorem projectToFace_splitMix {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < ∑ i ∈ s, q i) (hn : 0 < ∑ i ∈ sᶜ, q i)
    {t : ℝ} (ht : t ≠ 1) :
    projectToFace s 0 (splitMix s t q) = projectToFace s 0 q :=
  projectToFace_zero_mix (projectToFace_zero_mem s hq hm)
    (projectToFace_zero_mem sᶜ hq hn) ht

/-- Interpolation retains its second normalized endpoint.
See Alexander pp. 6--7 and M76 derivation 92. -/
theorem projectToFace_compl_splitMix {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < ∑ i ∈ s, q i) (hn : 0 < ∑ i ∈ sᶜ, q i)
    {t : ℝ} (ht : t ≠ 0) :
    projectToFace sᶜ 0 (splitMix s t q) = projectToFace sᶜ 0 q :=
  projectToFace_zero_mix_compl (projectToFace_zero_mem s hq hm)
    (projectToFace_zero_mem sᶜ hq hn) ht

/-- Repeated interpolation replaces the target parameter.
See Alexander pp. 6--7 and M76 derivation 92. -/
theorem splitMix_splitMix {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < ∑ i ∈ s, q i) (hn : 0 < ∑ i ∈ sᶜ, q i)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (u : ℝ) :
    splitMix s u (splitMix s t q) = splitMix s u q := by
  change (1 - u) • projectToFace s 0 (splitMix s t q) +
    u • projectToFace sᶜ 0 (splitMix s t q) = _
  rw [projectToFace_splitMix hq hm hn ht1, projectToFace_compl_splitMix hq hm hn ht0]
  rfl

/-- The original complementary mass reconstructs the point.
See Alexander pp. 6--7 and M76 derivation 92. -/
theorem splitMix_current {s : Finset ι} {q : ι → ℝ}
    (hq : q ∈ stdSimplex ℝ ι) (hm : 0 < ∑ i ∈ s, q i) (hn : 0 < ∑ i ∈ sᶜ, q i) :
    splitMix s (∑ i ∈ sᶜ, q i) q = q :=
  mix_projectToFace_zero hq hm.ne' hn.ne'

/-- Interpolation is jointly continuous wherever the two
normalizing masses are nonzero. See Alexander pp. 6--7 and
M76 derivation 92. -/
theorem continuousOn_splitMix (s : Finset ι) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) => splitMix s p.1 p.2)
      {p | (∑ i ∈ s, p.2 i) ≠ 0 ∧ (∑ i ∈ sᶜ, p.2 i) ≠ 0} := by
  let D : Set (ℝ × (ι → ℝ)) :=
    {p | (∑ i ∈ s, p.2 i) ≠ 0 ∧ (∑ i ∈ sᶜ, p.2 i) ≠ 0}
  have hleft : ContinuousOn (fun p : ℝ × (ι → ℝ) => projectToFace s 0 p.2) D :=
    (continuousOn_projectToFace_zero s).comp continuous_snd.continuousOn (fun _ hp => hp.1)
  have hright : ContinuousOn (fun p : ℝ × (ι → ℝ) => projectToFace sᶜ 0 p.2) D :=
    (continuousOn_projectToFace_zero sᶜ).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  exact ((continuous_const.sub continuous_fst).continuousOn.smul hleft).add
    (continuous_fst.continuousOn.smul hright)

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Barycentric.Mathlib.BarycentricOpenStars
section
/-!
# Open vertex stars on the actual finite barycentric carrier

Positive-coordinate stars form an open cover. Each actual vertex star
contracts along segments in a containing original face. Actual edge
midpoints give the intersections used to read two-sheet transition
permutations. See Hatcher, Algebraic Topology, pp. 68--70, and M76 Dehn
derivation 005. The whole star is not asserted to be convex.
-/

set_option autoImplicit false

open Set StdSimplexCore
open scoped BigOperators

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An actual vertex belongs to every face that contains its label.
See Dehn derivation 005. -/
theorem single_mem_barycentricFace {s : Finset ι} {i : ι} (hi : i ∈ s) :
    Pi.single i (1 : ℝ) ∈ barycentricFace s := by
  refine ⟨single_mem_stdSimplex ℝ i, ?_⟩
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  simp [hij]

end StdSimplexCore

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- The literal positive-coordinate star in the original barycentric
subspace topology. See Dehn derivation 005. -/
def openVertexStar (A : PreAbstractSimplicialComplex ι) (i : ι) :
    Set A.barycentricSpace := {q | 0 < q.val i}

/-- A positive-coordinate star is relatively open on the whole actual
carrier. See Dehn derivation 005. -/
theorem isOpen_openVertexStar (A : PreAbstractSimplicialComplex ι) (i : ι) :
    IsOpen (A.openVertexStar i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

/-- The original sum-one coordinates give an actual covering family
of open stars. See Dehn derivation 005. -/
theorem exists_mem_openVertexStar (A : PreAbstractSimplicialComplex ι)
    (q : A.barycentricSpace) : ∃ i, q ∈ A.openVertexStar i := by
  obtain ⟨s, _, hqs⟩ := mem_iUnion₂.mp q.property
  by_contra h
  have hnonpos (i : ι) : q.val i ≤ 0 := le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have hsum := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hnonpos i)
  rw [hqs.1.2] at hsum
  norm_num at hsum

/-- Positivity forces the vertex label to lie in each face containing
the point, including boundary points of that face. See Dehn derivation 005. -/
theorem mem_face_of_mem_openVertexStar (A : PreAbstractSimplicialComplex ι)
    {q : A.barycentricSpace} {s : Finset ι}
    (hqs : q.val ∈ barycentricFace s) {i : ι} (hi : q ∈ A.openVertexStar i) :
    i ∈ s := by
  by_contra his
  have hpos : 0 < q.val i := hi
  rw [hqs.2 i his] at hpos
  exact lt_irrefl _ hpos

/-- All positive labels at one point belong to one actual face. This
supplies the complete triple-overlap cocycle equation.
See Dehn derivation 005. -/
theorem exists_face_containing_openStars (A : PreAbstractSimplicialComplex ι)
    (q : A.barycentricSpace) :
    ∃ s ∈ A.faces, ∀ i, q ∈ A.openVertexStar i → i ∈ s := by
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp q.property
  exact ⟨s, hs, fun _ hi => A.mem_face_of_mem_openVertexStar hqs hi⟩

/-- The actual barycentric vertex, in the unchanged carrier.
See Dehn derivation 005. -/
def barycentricVertex [DecidableEq ι] (A : PreAbstractSimplicialComplex ι) (i : ι)
    (hi : {i} ∈ A.faces) : A.barycentricSpace :=
  ⟨Pi.single i 1, A.barycentricFace_subset_barycentricSpace hi
    (single_mem_barycentricFace (Finset.mem_singleton_self i))⟩

/-- Each vertex lies in its full positive-coordinate star.
See Dehn derivation 005. -/
theorem barycentricVertex_mem_openVertexStar [DecidableEq ι] (A : PreAbstractSimplicialComplex ι)
    (i : ι) (hi : {i} ∈ A.faces) :
    A.barycentricVertex i hi ∈ A.openVertexStar i := by
  simp [barycentricVertex, openVertexStar]

/-- Segments from the indicated vertex stay in the actual star because
each segment stays in one original containing face. This is star
convexity in the ambient coordinate space, not convexity of the star.
See Dehn derivation 005. -/
theorem starConvex_openVertexStar_carrier [DecidableEq ι]
    (A : PreAbstractSimplicialComplex ι) (i : ι) :
    StarConvex ℝ (Pi.single i (1 : ℝ))
      (A.barycentricSpace ∩ {q | 0 < q i}) := by
  intro q hq a b ha hb hab
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq.1
  have hi : i ∈ s := A.mem_face_of_mem_openVertexStar (q := ⟨q, hq.1⟩) hqs hq.2
  refine ⟨A.barycentricFace_subset_barycentricSpace hs
    (convex_barycentricFace s (single_mem_barycentricFace hi) hqs ha hb hab), ?_⟩
  change 0 < a * (Pi.single i (1 : ℝ) : ι → ℝ) i + b * q i
  simp only [Pi.single_eq_same, mul_one]
  rcases hb.eq_or_lt with hb0 | hbpos
  · have ha1 : a = 1 := by linarith
    simp [← hb0, ha1]
  · exact add_pos_of_nonneg_of_pos ha (mul_pos hbpos hq.2)

/-- The entire open star of an actual vertex is path connected in its
original carrier topology. See Dehn derivation 005. -/
theorem isPathConnected_openVertexStar (A : PreAbstractSimplicialComplex ι)
    (i : ι) (hi : {i} ∈ A.faces) : IsPathConnected (A.openVertexStar i) := by
  classical
  have hcenter : Pi.single i (1 : ℝ) ∈ A.barycentricSpace ∩ {q | 0 < q i} :=
    ⟨(A.barycentricVertex i hi).property, by simp⟩
  have hconn := (A.starConvex_openVertexStar_carrier i).isPathConnected hcenter
  have hpre := hconn.preimage_coe inter_subset_left
  have heq : (Subtype.val : A.barycentricSpace → (ι → ℝ)) ⁻¹'
      (A.barycentricSpace ∩ {q | 0 < q i}) = A.openVertexStar i := by
    ext q
    exact and_iff_right q.property
  rwa [heq] at hpre

/-- Every actual common face supplies a point in both indicated stars,
including a repeated vertex. The midpoint is on the original face.
See Dehn derivation 005. -/
theorem openVertexStar_inter_nonempty_of_common_face
    (A : PreAbstractSimplicialComplex ι) {s : Finset ι} (hs : s ∈ A.faces)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    (A.openVertexStar i ∩ A.openVertexStar j).Nonempty := by
  classical
  let q : ι → ℝ := (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1
  have hq : q ∈ A.barycentricSpace :=
    A.barycentricFace_subset_barycentricSpace hs
      (convex_barycentricFace s (single_mem_barycentricFace hi)
        (single_mem_barycentricFace hj) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨⟨q, hq⟩, ?_, ?_⟩
  · change 0 < q i
    by_cases hij : i = j
    · subst j
      norm_num [q]
    · simp [q, Ne.symm hij]
  · change 0 < q j
    by_cases hij : i = j
    · subst j
      norm_num [q]
    · simp [q, hij]

end PreAbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedStarFaces
section
/-!
# Closed stars of original vertices in a derived subdivision

A derived face lies in the closed star of an original vertex
exactly when every coarse face in its defining chain contains
that vertex. Positive face centers are injective, so the chain
labels are actual original faces. See Hudson 1969, pp. 8--9,
Alexander 1924, pp. 6--8 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

open PoincareMT.Proofs.M02.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

omit [Fintype K.faces] in
include hc in
/-- Positive centers of distinct faces of one complex are
distinct. This is the vertex case of the injective geometric
flag realization. See Hudson pp. 8--9 and M76 derivation 271. -/
theorem positiveFaceCenter_injective [Finite K.faces] : Function.Injective c := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  let e := geometricFlagHomeomorphRange K Subtype.val (fun s => s.property)
    (fun _ _ => Iff.rfl) c hc
  have hmem (s : K.faces) : Pi.single s (1 : ℝ) ∈ (finiteOrderComplex K.faces).space := by
    apply vertices_subset_space
    apply (finiteOrderComplex_faces K.faces _).mpr
    refine ⟨{s}, Finset.singleton_nonempty s, ?_, ?_⟩
    · intro i hi j hj
      have hi' := Finset.mem_singleton.mp hi
      have hj' := Finset.mem_singleton.mp hj
      subst i
      subst j
      exact Or.inl le_rfl
    · rw [Finset.image_singleton]
      congr 1
      funext i
      by_cases h : i = s <;> simp [h]
  have hval (s : K.faces) : (e ⟨Pi.single s (1 : ℝ), hmem s⟩ : E) = c s := by
    change (∑ i, (Pi.single s (1 : ℝ) : K.faces → ℝ) i • c i) = c s
    simp [Pi.single_apply, ite_smul]
  intro s t hst
  have heq : e ⟨Pi.single s (1 : ℝ), hmem s⟩ =
      e ⟨Pi.single t (1 : ℝ), hmem t⟩ :=
    Subtype.ext ((hval s).trans (hst.trans (hval t).symm))
  exact (Pi.linearIndependent_single_one K.faces ℝ).injective
    (congrArg Subtype.val (e.injective heq))

omit [Fintype K.faces] in
include hc in
/-- The positive center of a singleton is its original vertex.
See Hudson pp. 8--9 and M76 derivation 271. -/
theorem positiveFaceCenter_singleton {p : E} (hp : {p} ∈ K.faces) :
    c ⟨{p}, hp⟩ = p := by
  obtain ⟨w, _, hsum, hval⟩ := hc ⟨{p}, hp⟩
  have hw : w p = 1 := by simpa only [Finset.sum_singleton] using hsum
  simpa only [Finset.sum_singleton, hw, one_smul] using hval.symm

/-- The exact original-vertex star in a derived subdivision
consists of the chains all of whose faces contain that vertex.
No dimension or generic-height assumption is used. See Hudson
pp. 8--9 and M76 derivation 271. -/
theorem derivedSubdivision_closedStar_faces [DecidableEq E]
    {p : E} (hp : {p} ∈ K.faces) (t : Finset E) :
    t ∈ ((K.derivedSubdivision c hc).closedStar p).faces ↔
      ∃ a : Finset K.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        t = a.image c ∧ ∀ s ∈ a, p ∈ s.val := by
  classical
  let p₀ : K.faces := ⟨{p}, hp⟩
  have hcp : c p₀ = p := K.positiveFaceCenter_singleton c hc hp
  have hcinj := K.positiveFaceCenter_injective c hc
  constructor
  · intro ht
    obtain ⟨a, ha, hchain, hat⟩ := (K.derivedSubdivision_faces c hc t).mp ht.1
    obtain ⟨b, _, hchainb, hbt⟩ :=
      (K.derivedSubdivision_faces c hc (insert p t)).mp ht.2
    have hpb : p₀ ∈ b := by
      have hmem : c p₀ ∈ b.image c := by
        rw [hcp, ← hbt]
        exact Finset.mem_insert_self p t
      obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp hmem
      exact hcinj hjp ▸ hj
    refine ⟨a, ha, hchain, hat, ?_⟩
    intro s hs
    have hsimage : c s ∈ insert p t := by
      apply Finset.mem_insert_of_mem
      rw [hat]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp (hbt ▸ hsimage)
    have hsb : s ∈ b := hcinj hjs ▸ hj
    rcases hchainb p₀ hpb s hsb with h | h
    · exact h (Finset.mem_singleton_self p)
    · obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces s.property
      have hzp : z = p := Finset.mem_singleton.mp (h hz)
      exact hzp ▸ hz
  · rintro ⟨a, ha, hchain, rfl, hall⟩
    refine ⟨(K.derivedSubdivision_faces c hc _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
    apply (K.derivedSubdivision_faces c hc _).mpr
    refine ⟨insert p₀ a, Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl le_rfl
        · exact Or.inl (Finset.singleton_subset_iff.mpr (hall j hj))
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr (Finset.singleton_subset_iff.mpr (hall i hi))
        · exact hchain i hi j hj
    · simp only [Finset.image_insert, hcp]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricStarFaces
section
/-!
# Face-chain coordinates for barycentric stars

The actual barycentric subdivision inherits the face and
original-vertex-star descriptions of positive-center derived
subdivisions. See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Barycentric faces are exactly the centroid images of
nonempty coarse face chains. See Hudson pp. 8--9 and M76
derivation 271. -/
theorem barycentricSubdivision_faces (t : Finset E) :
    t ∈ K.barycentricSubdivision.faces ↔
      ∃ a : Finset K.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        t = a.image (fun s => s.val.centroid ℝ id) := by
  unfold barycentricSubdivision
  exact K.derivedSubdivision_faces _ _ t

/-- A barycentric face belongs to the closed star of an
original vertex exactly when every face of its coarse chain
contains that vertex. See Hudson pp. 8--9 and M76 derivation 271. -/
theorem barycentricSubdivision_closedStar_faces {p : E}
    (hp : {p} ∈ K.faces) (t : Finset E) :
    t ∈ (K.barycentricSubdivision.closedStar p).faces ↔
      ∃ a : Finset K.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        t = a.image (fun s => s.val.centroid ℝ id) ∧ ∀ s ∈ a, p ∈ s.val := by
  unfold barycentricSubdivision
  exact K.derivedSubdivision_closedStar_faces _ _ hp t

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricFullSubcomplex
section
/-!
# Fullness of barycentrically subdivided subcomplexes

The centroid of a coarse face retains its exact face label.
Consequently subdivision preserves subcomplex inclusion and
makes every subcomplex full. These are the face-chain inputs
for a finite polyhedron neighborhood retraction. See Hudson
1969, pp. 8--9, 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

omit [Fintype K.faces] in
/-- Centroids retain the exact nonempty face of a finite
complex. See Hudson pp. 8--9 and M76 derivation 270. -/
theorem faceCentroid_injective [Finite K.faces] :
    Function.Injective (fun s : K.faces => s.val.centroid ℝ id) := by
  apply K.positiveFaceCenter_injective
  intro s
  have hs := K.nonempty_of_mem_faces s.property
  refine ⟨s.val.centroidWeights ℝ, ?_,
    s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩
  · intro v _
    simp only [Finset.centroidWeights_apply, inv_pos]
    exact_mod_cast hs.card_pos
  · rw [Finset.centroid_eq_inv_card_smul_sum _ hs]
    simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]

/-- Barycentric faces are centroid images of chains of actual
coarse finite vertex sets. See Hudson pp. 8--9 and M76
derivation 270. -/
theorem barycentricSubdivision_faces_of_face_chains [DecidableEq E] (t : Finset E) :
    t ∈ K.barycentricSubdivision.faces ↔
      ∃ a : Finset (Finset E), a.Nonempty ∧ (∀ s ∈ a, s ∈ K.faces) ∧
        (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧
        t = a.image (fun s => s.centroid ℝ id) := by
  classical
  rw [K.barycentricSubdivision_faces]
  constructor
  · rintro ⟨a, ha, hchain, rfl⟩
    refine ⟨a.image Subtype.val, ha.image _, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact i.property
    · intro s hs u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact hchain i hi j hj
    · rw [Finset.image_image]
      rfl
  · rintro ⟨a, ha, hfaces, hchain, rfl⟩
    let v : a → K.faces := fun s => ⟨s.val, hfaces s.val s.property⟩
    refine ⟨a.attach.image v, ha.attach.image v, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact hchain s.val s.property u.val u.property
    · rw [Finset.image_image]
      change a.image (fun s => s.centroid ℝ id) =
        a.attach.image ((fun s => s.centroid ℝ id) ∘ ((↑) : a → Finset E))
      rw [← Finset.image_image, Finset.attach_image_val]

/-- Barycentric subdivision preserves inclusion of the actual
finite subcomplexes. See Hudson pp. 8--9 and M76 derivation 270. -/
theorem barycentricSubdivision_mono {L : SimplicialComplex ℝ E} [Fintype L.faces]
    (hKL : K ≤ L) : K.barycentricSubdivision ≤ L.barycentricSubdivision := by
  classical
  intro t ht
  obtain ⟨a, ha, hfaces, hchain, rfl⟩ :=
    (K.barycentricSubdivision_faces_of_face_chains t).mp ht
  exact (L.barycentricSubdivision_faces_of_face_chains _).mpr
    ⟨a, ha, fun s hs => hKL (hfaces s hs), hchain, rfl⟩

/-- The vertices of the barycentric subdivision are exactly
the centroids of its original nonempty faces. See Hudson
pp. 8--9 and M76 derivation 270. -/
theorem mem_barycentricSubdivision_vertices_iff (x : E) :
    x ∈ K.barycentricSubdivision.vertices ↔
      ∃ s ∈ K.faces, s.centroid ℝ id = x := by
  classical
  constructor
  · intro hx
    obtain ⟨a, ha, hfaces, _, heq⟩ :=
      (K.barycentricSubdivision_faces_of_face_chains {x}).mp hx
    obtain ⟨s, hs⟩ := ha
    refine ⟨s, hfaces s hs, ?_⟩
    apply Finset.mem_singleton.mp
    rw [heq]
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    apply (K.barycentricSubdivision_faces_of_face_chains _).mpr
    refine ⟨{s}, Finset.singleton_nonempty s, ?_, ?_, ?_⟩
    · intro u hu
      simpa only [Finset.mem_singleton.mp hu] using hs
    · intro u hu v hv
      have hu' := Finset.mem_singleton.mp hu
      have hv' := Finset.mem_singleton.mp hv
      subst u
      subst v
      exact Or.inl Subset.rfl
    · rw [Finset.image_singleton]

omit [Fintype K.faces] in
/-- A coarse face centroid is a vertex of the subdivided
subcomplex exactly when that same original face belongs to
the subcomplex. See Hudson pp. 8--9 and M76 derivation 270. -/
theorem faceCentroid_mem_barycentricSubdivision_iff [Finite K.faces]
    {L : SimplicialComplex ℝ E} [Fintype L.faces] (hLK : L ≤ K)
    (s : K.faces) :
    s.val.centroid ℝ id ∈ L.barycentricSubdivision.vertices ↔ s.val ∈ L.faces := by
  constructor
  · intro hx
    obtain ⟨t, ht, hts⟩ := (L.mem_barycentricSubdivision_vertices_iff _).mp hx
    have heq : (⟨t, hLK ht⟩ : K.faces) = s := K.faceCentroid_injective hts
    exact congrArg Subtype.val heq ▸ ht
  · intro hs
    exact (L.mem_barycentricSubdivision_vertices_iff _).mpr ⟨s.val, hs, rfl⟩

/-- Every face of the barycentric subdivision whose vertices
belong to the subdivided subcomplex is itself in that
subcomplex. See Hudson pp. 8--9 and M76 derivation 270. -/
theorem barycentricSubdivision_full {L : SimplicialComplex ℝ E} [Fintype L.faces]
    (hLK : L ≤ K) {t : Finset E} (ht : t ∈ K.barycentricSubdivision.faces)
    (hverts : ∀ v ∈ t, v ∈ L.barycentricSubdivision.vertices) :
    t ∈ L.barycentricSubdivision.faces := by
  classical
  obtain ⟨a, ha, hfaces, hchain, rfl⟩ :=
    (K.barycentricSubdivision_faces_of_face_chains t).mp ht
  apply (L.barycentricSubdivision_faces_of_face_chains _).mpr
  refine ⟨a, ha, ?_, hchain, rfl⟩
  intro s hs
  apply (K.faceCentroid_mem_barycentricSubdivision_iff hLK ⟨s, hfaces s hs⟩).mp
  exact hverts _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.FiniteCycleLabels
section
/-!
# Cyclic labels for finite connected graphs of degree two

Mathlib's cycle theorem supplies a simple closed walk covering the
connected component. Removing its repeated endpoint gives cyclic
labels for every vertex and exactly the graph's edges. This is the
finite incidence step for the circle links in Cairns 1940, pp. 802,
807; see M76 derivation 41.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- A finite connected simple graph with two neighbors at each
vertex admits a cyclic labelling of all vertices. Every graph edge
is a consecutive cyclic pair, with either orientation allowed.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem exists_cyclic_labels_of_two_neighbors (G : SimpleGraph V) (hc : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 2) :
    ∃ (n : ℕ) (e : Fin (n + 3) ≃ V), ∀ x y,
      G.Adj x y ↔ ∃ i, (e i = x ∧ e (i + 1) = y) ∨
        (e i = y ∧ e (i + 1) = x) := by
  classical
  let := Fintype.ofFinite V
  let := hc.nonempty
  let a : V := Classical.arbitrary V
  have hcycles : G.IsCycles := fun {v} _ => hdegree v
  have ha : (G.neighborSet a).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [hdegree]; norm_num)
  obtain ⟨p, hp, hvertices⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk a) (show a ∈ (G.connectedComponentMk a).supp from rfl) ha
  have hall : ∀ x, x ∈ p.toSubgraph.verts := by
    intro x
    rw [hvertices, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc x a)
  let n := p.length - 3
  have hlength : n + 3 = p.length := Nat.sub_add_cancel hp.three_le_length
  let v : Fin (n + 3) → V := fun i => p.getVert i.val
  have hvinj : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) hij
  have hvsurj : Function.Surjective v := by
    intro x
    obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp
      (p.mem_verts_toSubgraph.mp (hall x))
    by_cases hilt : i < p.length
    · exact ⟨⟨i, by omega⟩, hi⟩
    · have hieq : i = p.length := by omega
      have hax : a = x := by simpa only [hieq, Walk.getVert_length] using hi
      exact ⟨0, (p.getVert_zero).trans hax⟩
  have hnext : ∀ i : Fin (n + 3), v (i + 1) = p.getVert (i.val + 1) := by
    intro i
    by_cases hi : i.val + 1 < n + 3
    · change p.getVert (i + 1).val = p.getVert (i.val + 1)
      rw [Fin.val_add_one_of_lt' hi]
    · have he : i.val + 1 = p.length := by omega
      have hzero : i + 1 = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
        rw [he, ← hlength, Nat.mod_self]
      rw [hzero, he, Walk.getVert_length]
      exact p.getVert_zero
  let e : Fin (n + 3) ≃ V := Equiv.ofBijective v ⟨hvinj, hvsurj⟩
  refine ⟨n, e, ?_⟩
  intro x y
  rw [← hp.adj_toSubgraph_iff_of_isCycles hcycles (hall x) y, p.toSubgraph_adj_iff]
  constructor
  · rintro ⟨i, hi, hil⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    change (v ⟨i, by omega⟩ = x ∧ v (⟨i, by omega⟩ + 1) = y) ∨
      (v ⟨i, by omega⟩ = y ∧ v (⟨i, by omega⟩ + 1) = x)
    rw [hnext]
    exact Sym2.eq_iff.mp hi
  · rintro ⟨i, hi⟩
    refine ⟨i.val, ?_, by omega⟩
    apply Sym2.eq_iff.mpr
    change (v i = x ∧ v (i + 1) = y) ∨ (v i = y ∧ v (i + 1) = x) at hi
    rwa [hnext] at hi

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.ComplexCycleLabels
section
/-!
# Cyclic labels from one-dimensional complex incidence

The graph of distinct two-vertex faces determines a complex whose
faces have at most two vertices. Finite connected degree-two incidence
therefore gives exact cyclic labels for all its faces. See Cairns
1940, pp. 802, 807, and M76 derivation 41.
-/

set_option autoImplicit false

namespace AbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The graph whose edges are the distinct two-vertex faces.
Higher-dimensional faces do not themselves contribute extra edges.
See Cairns pp. 802, 807 and M76 derivation 41. -/
def edgeGraph (A : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x, y} ∈ A.faces
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If all faces have at most two vertices, they are precisely
the singletons and graph edges.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem mem_faces_iff_singleton_or_edge (A : AbstractSimplicialComplex V)
    (hdim : ∀ s ∈ A.faces, s.card ≤ 2) (s : Finset V) :
    s ∈ A.faces ↔ (∃ x, s = {x}) ∨ ∃ x y, A.edgeGraph.Adj x y ∧ s = {x, y} := by
  constructor
  · intro hs
    have hpos : 0 < s.card := Finset.card_pos.mpr (A.isRelLowerSet_faces hs).1
    have hle := hdim s hs
    by_cases hone : s.card = 1
    · exact Or.inl (Finset.card_eq_one.mp hone)
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
      exact Or.inr ⟨x, y, ⟨hxy, hs⟩, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩)
    · exact A.singleton_mem x
    · exact hxy.2

variable [Finite V]

/-- Finite connected degree-two incidence supplies a vertex
bijection preserving every cyclic singleton and edge face, in both
directions. The explicit size bound excludes higher faces.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem exists_cyclic_face_labels (A : AbstractSimplicialComplex V)
    (hdim : ∀ s ∈ A.faces, s.card ≤ 2) (hc : A.edgeGraph.Connected)
    (hdegree : ∀ v, (A.edgeGraph.neighborSet v).ncard = 2) :
    ∃ (n : ℕ) (e : Fin (n + 3) ≃ V), ∀ s : Finset (Fin (n + 3)),
      s.map e.toEmbedding ∈ A.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1} := by
  obtain ⟨n, e, he⟩ := A.edgeGraph.exists_cyclic_labels_of_two_neighbors hc hdegree
  refine ⟨n, e, ?_⟩
  intro s
  constructor
  · intro hs
    have hne : s.Nonempty := Finset.map_nonempty.mp (A.isRelLowerSet_faces hs).1
    refine ⟨hne, ?_⟩
    rcases (A.mem_faces_iff_singleton_or_edge hdim _).mp hs with
      ⟨x, hx⟩ | ⟨x, y, hxy, hxyface⟩
    · have hsx : s = {e.symm x} := by
        apply Finset.map_injective e.toEmbedding
        simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, e.apply_symm_apply] using hx
      exact ⟨e.symm x, hsx ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    · obtain ⟨i, hi⟩ := (he x y).mp hxy
      have hpair : ({x, y} : Finset V) = {e i, e (i + 1)} := by
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      have hsi : s = {i, i + 1} := by
        apply Finset.map_injective e.toEmbedding
        simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using
          hxyface.trans hpair
      exact ⟨i, hsi ▸ Finset.Subset.refl _⟩
  · rintro ⟨hne, i, hsi⟩
    have hi : A.edgeGraph.Adj (e i) (e (i + 1)) :=
      (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    apply (A.isRelLowerSet_faces hi.2).2 _ (Finset.map_nonempty.mpr hne)
    simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hsi : s.map e.toEmbedding ⊆
        ({i, i + 1} : Finset (Fin (n + 3))).map e.toEmbedding)

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.ConnectedComplexGraph
section
/-!
# Connected geometric carriers and their edge graphs

On a finite complex, a vertex component's zero-one indicator extends
to a continuous facewise constant function. A preconnected carrier
forces it to be constant, so the edge graph is preconnected. See
Cairns 1940, pp. 802, 807, and M76 derivation 41.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- A finite face collection has only finitely many actual vertices.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem finite_vertices_of_finite_faces (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) : K.vertices.Finite :=
  hfinite.preimage Finset.singleton_injective.injOn

/-- Two actual vertices of one face are reachable in the edge
graph, using their two-vertex subface when distinct.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem reachable_vertices_of_mem_face (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (u v : K.vertices)
    (hu : u.val ∈ s) (hv : v.val ∈ s) :
    K.vertexAbstractComplex.edgeGraph.Reachable u v := by
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.refl u
  · apply SimpleGraph.Adj.reachable
    refine ⟨huv, ?_⟩
    change ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
    exact K.down_closed hs (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro hu hv) (Finset.insert_nonempty _ _)

variable [FiniteDimensional ℝ E]

/-- A preconnected finite geometric carrier has a preconnected
edge graph. The proof extends a vertex component indicator and uses
connectedness of its continuous zero-one-valued image.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem preconnected_edgeGraph_of_isPreconnected (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (hc : IsPreconnected K.space) :
    K.vertexAbstractComplex.edgeGraph.Preconnected := by
  classical
  intro u v
  let G := K.vertexAbstractComplex.edgeGraph
  let r : E → ℝ := fun x => if hx : x ∈ K.vertices then
    if G.Reachable u ⟨x, hx⟩ then 0 else 1 else 0
  have hr (x : K.vertices) : r x = if G.Reachable u x then 0 else 1 := by
    simp only [r, dif_pos x.property]
  have hrrange : ∀ x, r x ∈ ({0, 1} : Set ℝ) := by
    intro x
    dsimp only [r]
    split_ifs <;> simp
  obtain ⟨f, hf, hfv⟩ := K.exists_affineOnFaces_eqOn_vertices r
  have hfrange : MapsTo f K.space ({0, 1} : Set ℝ) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    have hsvertices : (s : Set E) ⊆ K.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem hs
    let a' : K.vertices := ⟨a, hsvertices ha⟩
    obtain ⟨b, hb⟩ := hf s hs
    have heq : EqOn b.toAffineMap (AffineMap.const ℝ E (r a)) (s : Set E) := by
      intro y hy
      let y' : K.vertices := ⟨y, hsvertices hy⟩
      have hya : G.Reachable y' a' := K.reachable_vertices_of_mem_face hs y' a' hy ha
      have hre : G.Reachable u y' ↔ G.Reachable u a' :=
        ⟨fun h => h.trans hya, fun h => h.trans hya.symm⟩
      have hray : r y = r a := by
        change r y' = r a'
        rw [hr, hr, hre]
      exact (hb (subset_convexHull ℝ _ hy)).symm.trans ((hfv (hsvertices hy)).trans hray)
    have hfx : f x = r a := (hb hxs).trans
      (AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _ hxs))
    rw [hfx]
    exact hrrange a
  have hconst : f u = f v := hc.constant_of_mapsTo ((finite_singleton (1 : ℝ)).insert 0).isDiscrete
    (hf.continuousOn hfinite) hfrange
      (vertices_subset_space u.property) (vertices_subset_space v.property)
  rw [hfv u.property, hfv v.property, hr, hr,
    if_pos (SimpleGraph.Reachable.refl u)] at hconst
  by_contra hnot
  rw [if_neg hnot] at hconst
  exact zero_ne_one hconst

/-- A connected finite geometric carrier has a connected edge
graph on its actual vertices, including the required nonemptiness.
See Cairns pp. 802, 807 and M76 derivation 41. -/
theorem connected_edgeGraph_of_isConnected (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (hc : IsConnected K.space) :
    K.vertexAbstractComplex.edgeGraph.Connected := by
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨s, hs, _⟩ := mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvK : v ∈ K.vertices := by
    rw [vertices_eq]
    exact mem_iUnion₂.mpr ⟨s, hs, hv⟩
  let : Nonempty K.vertices := ⟨⟨v, hvK⟩⟩
  exact ⟨K.preconnected_edgeGraph_of_isPreconnected hfinite hc.2⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Barycentric.Mathlib.BarycentricEdgeLabels
section
/-!
# Exact original face labels for the centroid edge graph

Every derived vertex retains its unique original nonempty face. Its graph
edges are precisely the distinct comparable face labels. These literal
labels identify the two colored graphs with the subdivisions of the original
primal and complementary trees. See Hudson pp. 8--9, Putman, Theorem 5.1,
pp. 15--16, and M76 Dehn derivation 021, section 1.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- Distinct comparable original nonempty faces form the edges of the
face-inclusion graph. See Dehn derivation 021, section 1. -/
def faceInclusionGraph (A : PreAbstractSimplicialComplex V) : SimpleGraph A.faces where
  Adj s t := s ≠ t ∧ (s.val ⊆ t.val ∨ t.val ⊆ s.val)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end PreAbstractSimplicialComplex

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The actual centroid map bijects original faces with the vertices of
the same barycentric subdivision. See Dehn derivation 021, section 1. -/
noncomputable def faceCentroidVertexEquiv : K.faces ≃ K.barycentricSubdivision.vertices :=
  Equiv.ofBijective
    (fun s => ⟨s.val.centroid ℝ id,
      (K.mem_barycentricSubdivision_vertices_iff _).mpr ⟨s.val, s.property, rfl⟩⟩)
    ⟨fun _ _ h => K.faceCentroid_injective (congrArg Subtype.val h), by
      intro p
      obtain ⟨s, hs, hsp⟩ := (K.mem_barycentricSubdivision_vertices_iff p.val).mp p.property
      exact ⟨⟨s, hs⟩, Subtype.ext hsp⟩⟩

/-- The vertex label equivalence uses the literal original face centroid.
See Dehn derivation 021, section 1. -/
theorem faceCentroidVertexEquiv_apply_val (s : K.faces) :
    (K.faceCentroidVertexEquiv s).val = s.val.centroid ℝ id := rfl

variable [DecidableEq E]

/-- Two actual original face centroids span a derived face exactly when
their whole original faces are comparable. See Hudson pp. 8--9 and Dehn 021. -/
theorem barycentric_centroid_pair_face_iff (s t : K.faces) :
    ({s.val.centroid ℝ id, t.val.centroid ℝ id} : Finset E) ∈
        K.barycentricSubdivision.faces ↔ s.val ⊆ t.val ∨ t.val ⊆ s.val := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, hchain, hfa⟩ := (K.barycentricSubdivision_faces _).mp h
    have hs : s ∈ a := by
      obtain ⟨u, hu, hus⟩ := Finset.mem_image.mp
        (hfa ▸ Finset.mem_insert_self (s.val.centroid ℝ id) {t.val.centroid ℝ id})
      have he : u = s := K.faceCentroid_injective hus
      exact he ▸ hu
    have ht : t ∈ a := by
      obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp
        (hfa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (t.val.centroid ℝ id)))
      have he : u = t := K.faceCentroid_injective hut
      exact he ▸ hu
    exact hchain s hs t ht
  · intro h
    apply (K.barycentricSubdivision_faces _).mpr
    refine ⟨{s, t}, Finset.insert_nonempty s {t}, ?_, ?_⟩
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inl le_rfl
      · exact h
      · exact h.elim Or.inr Or.inl
      · exact Or.inl le_rfl
    · simp only [Finset.image_insert, Finset.image_singleton]

/-- The entire actual centroid edge graph is the original face-inclusion
graph under the literal centroid vertex equivalence. Both adjacency
directions retain the full original labels. See Dehn 021, section 1. -/
noncomputable def faceCentroidGraphIso :
    K.toPreAbstractSimplicialComplex.faceInclusionGraph ≃g
      K.barycentricSubdivision.vertexAbstractComplex.edgeGraph where
  toEquiv := K.faceCentroidVertexEquiv
  map_rel_iff' := by
    intro s t
    constructor
    · intro h
      refine ⟨fun he => h.1 (congrArg K.faceCentroidVertexEquiv he), ?_⟩
      have hface := h.2
      change ({K.faceCentroidVertexEquiv s, K.faceCentroidVertexEquiv t} :
        Finset K.barycentricSubdivision.vertices).map (Function.Embedding.subtype _) ∈
          K.barycentricSubdivision.faces at hface
      have hpair : ({s.val.centroid ℝ id, t.val.centroid ℝ id} : Finset E) ∈
          K.barycentricSubdivision.faces := by
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
          K.faceCentroidVertexEquiv_apply_val] using hface
      exact (K.barycentric_centroid_pair_face_iff s t).mp hpair
    · intro h
      refine ⟨fun he => h.1 (K.faceCentroidVertexEquiv.injective he), ?_⟩
      change ({K.faceCentroidVertexEquiv s, K.faceCentroidVertexEquiv t} :
        Finset K.barycentricSubdivision.vertices).map (Function.Embedding.subtype _) ∈
          K.barycentricSubdivision.faces
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
        K.faceCentroidVertexEquiv_apply_val] using
        (K.barycentric_centroid_pair_face_iff s t).mpr h.2

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.OriginalFaceLabels
section
/-!
# Whole original face labels on the actual vertex type

Forgetting the vertex subtype bijects the faces of the actual vertex
complex with the original geometric faces. It preserves full inclusion
and gives the literal face-label graph of the centroid subdivision.
See Putman, Theorem 5.1, pp. 15--16, and Dehn derivation 021, section 1.
-/

set_option autoImplicit false

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E)

/-- Forgetting the actual vertex subtype bijects the entire original
face collections. See Dehn derivation 021, section 1. -/
noncomputable def allVertexFacesEquiv : K.vertexAbstractComplex.faces ≃ K.faces :=
  Equiv.ofBijective
    (fun s => ⟨s.val.map (Function.Embedding.subtype _), s.property⟩)
    ⟨fun _ _ h => Subtype.ext
      (Finset.map_injective (Function.Embedding.subtype _) (congrArg Subtype.val h)), by
      intro t
      have ht : ∃ s ∈ K.vertexAbstractComplex.faces,
          (t.val : Set E) = Subtype.val '' (s : Set K.vertices) :=
        K.faces_eq_vertexAbstractComplex_images.subset t.property
      obtain ⟨s, hs, he⟩ := ht
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      apply Finset.coe_injective
      simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using he.symm⟩

/-- The original face-label equivalence retains every actual vertex.
See Dehn derivation 021, section 1. -/
theorem allVertexFacesEquiv_apply_val (s : K.vertexAbstractComplex.faces) :
    (K.allVertexFacesEquiv s).val = s.val.map (Function.Embedding.subtype _) := rfl

/-- The label equivalence preserves the entire inclusion relation,
not just face cardinality. See Dehn derivation 021, section 1. -/
theorem allVertexFacesEquiv_subset_iff (s t : K.vertexAbstractComplex.faces) :
    (K.allVertexFacesEquiv s).val ⊆ (K.allVertexFacesEquiv t).val ↔ s.val ⊆ t.val :=
  Finset.map_subset_map

/-- The two full original face-inclusion graphs are isomorphic by
forgetting only the vertex subtype. See Dehn derivation 021, section 1. -/
noncomputable def vertexFaceGraphIso :
    K.vertexAbstractComplex.toPreAbstractSimplicialComplex.faceInclusionGraph ≃g
      K.toPreAbstractSimplicialComplex.faceInclusionGraph where
  toEquiv := K.allVertexFacesEquiv
  map_rel_iff' := by
    intro s t
    change (K.allVertexFacesEquiv s ≠ K.allVertexFacesEquiv t ∧
      ((K.allVertexFacesEquiv s).val ⊆ (K.allVertexFacesEquiv t).val ∨
        (K.allVertexFacesEquiv t).val ⊆ (K.allVertexFacesEquiv s).val)) ↔
      s ≠ t ∧ (s.val ⊆ t.val ∨ t.val ⊆ s.val)
    rw [K.allVertexFacesEquiv.injective.ne_iff, K.allVertexFacesEquiv_subset_iff,
      K.allVertexFacesEquiv_subset_iff]

variable [Fintype K.faces] [DecidableEq E]

/-- The actual original vertex-face labels identify the whole centroid
edge graph with the whole face-inclusion graph. See Dehn 021, section 1. -/
noncomputable def vertexFaceCentroidGraphIso :
    K.vertexAbstractComplex.toPreAbstractSimplicialComplex.faceInclusionGraph ≃g
      K.barycentricSubdivision.vertexAbstractComplex.edgeGraph :=
  K.vertexFaceGraphIso.trans K.faceCentroidGraphIso

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricRealization
section
/-!
# The barycentric realization homeomorphism

Summing the weighted actual vertices identifies the compact
barycentric carrier with an independent geometric complex in its
original topology. See Cairns 1940, pp. 798--799, 804, and M76
derivation 50.
-/

set_option autoImplicit false

open Set Geometry

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A face simplex is the image of its own standard simplex by
zero extension. See Cairns pp. 802--803 and M76 derivation 50. -/
theorem barycentricFace_eq_image (s : Finset ι) :
    barycentricFace s = faceInclusion s '' stdSimplex ℝ s := by
  apply Subset.antisymm
  · intro q hq
    let r : s → ℝ := fun i => q i
    have he : faceInclusion s r = q := by
      ext i
      by_cases hi : i ∈ s
      · exact faceInclusion_apply_mem s r hi
      · rw [faceInclusion_apply_notMem s r hi, hq.2 i hi]
    refine ⟨r, ⟨fun i => hq.1.1 i, ?_⟩, he⟩
    rw [← sum_faceInclusion s r, he]
    exact hq.1.2
  · rintro _ ⟨q, hq, rfl⟩
    exact faceInclusion_mem_barycentricFace s (le_refl (0 : ℝ)) hq

omit [Fintype ι] in
/-- Zero extension carries a face vertex to its matching global
barycentric vertex. See Cairns pp. 802--803 and M76 derivation 50. -/
theorem faceInclusion_single (s : Finset ι) (i : s) :
    faceInclusion s (Pi.single i 1) = Pi.single i.val 1 := by
  ext j
  by_cases hj : j ∈ s
  · rw [faceInclusion_apply_mem s _ hj]
    simp only [Pi.single_apply, Subtype.ext_iff]
  · rw [faceInclusion_apply_notMem s _ hj]
    have hne : i.val ≠ j := fun he => hj (he ▸ i.property)
    simp [hne]

/-- The global face simplex is the convex hull of its labelled
coordinate vertices. See Cairns pp. 802--803 and M76 derivation 50. -/
theorem barycentricFace_eq_convexHull (s : Finset ι) :
    barycentricFace s = convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (s : Set ι)) := by
  rw [barycentricFace_eq_image, ← convexHull_rangle_single_eq_stdSimplex ℝ s]
  change (faceInclusion s).toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull, ← range_comp]
  congr 1
  ext q
  change (∃ i : s, faceInclusion s (Pi.single i 1) = q) ↔ ∃ i ∈ s, Pi.single i 1 = q
  simp only [faceInclusion_single, Subtype.exists, exists_prop]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite barycentric synthesis into the actual vertex positions.
See Cairns pp. 798--799 and M76 derivation 50. -/
noncomputable def barycentricMap (v : ι → E) : (ι → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

omit [DecidableEq ι] in
/-- Barycentric synthesis is the weighted sum of actual vertices.
See Cairns pp. 798--799 and M76 derivation 50. -/
theorem barycentricMap_apply (v : ι → E) (q : ι → ℝ) :
    barycentricMap v q = ∑ i, q i • v i := by
  simp only [barycentricMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

/-- Coordinate vertices synthesize to the actual vertices.
See Cairns pp. 798--799 and M76 derivation 50. -/
theorem barycentricMap_single (v : ι → E) (i : ι) : barycentricMap v (Pi.single i 1) = v i := by
  simp [barycentricMap_apply, Pi.single_apply, ite_smul]

omit [DecidableEq ι] in
/-- Synthesis maps a face onto the convex hull of its actual
vertices. See Cairns pp. 798--799 and M76 derivation 50. -/
theorem image_barycentricFace (v : ι → E) (s : Finset ι) :
    barycentricMap v '' barycentricFace s = convexHull ℝ (v '' (s : Set ι)) := by
  classical
  rw [barycentricFace_eq_convexHull]
  change (barycentricMap v).toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull, image_image]
  change convexHull ℝ ((fun i => barycentricMap v (Pi.single i 1)) '' (s : Set ι)) = _
  simp only [barycentricMap_single]

omit [DecidableEq ι] in
/-- Affine independence gives unique barycentric coordinates on
the standard simplex. See Cairns p. 798 and M76 derivation 50. -/
theorem injOn_barycentricMap (v : ι → E) (hv : AffineIndependent ℝ v) :
    InjOn (barycentricMap v) (stdSimplex ℝ ι) := by
  intro q hq r hr he
  funext i
  exact hv.eq_of_sum_eq_sum (hq.2.trans hr.2.symm)
    (by simpa only [barycentricMap_apply] using he) i (Finset.mem_univ i)

end StdSimplexCore

namespace Geometry.SimplicialComplex

open StdSimplexCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Synthesis of the actual vertex labels maps the entire
barycentric carrier onto the geometric carrier.
See Cairns pp. 798--799 and M76 derivation 50. -/
theorem image_barycentricSpace (K : SimplicialComplex ℝ E) [Fintype K.vertices] :
    barycentricMap ((↑) : K.vertices → E) ''
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace = K.space := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq
    refine mem_space_iff.mpr ⟨s.map (Function.Embedding.subtype _), hs, ?_⟩
    rw [Finset.coe_map, Function.Embedding.coe_subtype,
      ← image_barycentricFace ((↑) : K.vertices → E) s]
    exact mem_image_of_mem _ hqs
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨s, hs, he⟩ := K.faces_eq_vertexAbstractComplex_images ▸ ht
    rw [he, ← image_barycentricFace ((↑) : K.vertices → E) s] at hxt
    obtain ⟨q, hq, rfl⟩ := hxt
    exact ⟨q, mem_iUnion₂.mpr ⟨s, hs, hq⟩, rfl⟩

/-- An independent finite geometric complex is homeomorphic to
the barycentric carrier on its actual vertices, including the
empty complex. See Cairns p. 798 and M76 derivation 50. -/
noncomputable def barycentricHomeomorph (K : SimplicialComplex ℝ E) [Fintype K.vertices]
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) :
    K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace ≃ₜ K.space := by
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let v := ((↑) : K.vertices → E)
  have hinj : InjOn (barycentricMap v) A.barycentricSpace :=
    (injOn_barycentricMap v hK).mono (by
      intro q hq
      obtain ⟨s, _, hqs⟩ := mem_iUnion₂.mp hq
      exact hqs.1)
  let : CompactSpace A.barycentricSpace :=
    isCompact_iff_compactSpace.mp A.isCompact_barycentricSpace
  let e : A.barycentricSpace ≃ₜ barycentricMap v '' A.barycentricSpace :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn (barycentricMap v) A.barycentricSpace hinj)
      (((barycentricMap v).continuous.comp continuous_subtype_val).subtype_mk _)
  exact e.trans (Homeomorph.setCongr K.image_barycentricSpace)

/-- The realization homeomorphism retains the explicit barycentric
formula. See Cairns p. 798 and M76 derivation 50. -/
theorem barycentricHomeomorph_apply (K : SimplicialComplex ℝ E) [Fintype K.vertices]
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E))
    (q : K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace) :
    (K.barycentricHomeomorph hK q : E) = barycentricMap ((↑) : K.vertices → E) q := rfl

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.FiniteBarycentricCoordinates
section
/-!+# Barycentric coordinates of arbitrary finite geometric complexes

Simplexwise affine extension of the coordinate vertices gives a
left inverse to barycentric synthesis. Thus global independence
of all geometric vertices is unnecessary. See Hudson 1969,
pp. 12--19, Alexander 1924, p. 6 and M76 derivation 92.
-/

set_option autoImplicit false

open Set Geometry
open scoped BigOperators

namespace StdSimplexCore

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine maps commute with barycentric synthesis when the
coordinate sum is one. See Hudson p. 15 and M76 derivation 92. -/
theorem map_barycentricMap (A : E →ᵃ[ℝ] F) (v : ι → E)
    {q : ι → ℝ} (hq : ∑ i, q i = 1) :
    A (barycentricMap v q) = ∑ i, q i • A (v i) := by
  classical
  have h := Finset.univ.map_affineCombination v q hq A
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hq,
    Function.comp_apply, barycentricMap_apply] using h

end StdSimplexCore

namespace Geometry.SimplicialComplex

open StdSimplexCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Coordinate-vertex interpolation is a left inverse to
synthesis on the entire barycentric carrier. This uses the
complex intersection law, not global vertex independence.
See Hudson pp. 15--19 and M76 derivation 92. -/
theorem exists_barycentric_leftInverse (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    ∃ f : E → (K.vertices → ℝ), K.AffineOnFaces f ∧
      LeftInvOn f (barycentricMap ((↑) : K.vertices → E))
        K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace := by
  classical
  let v : E → (K.vertices → ℝ) := Function.extend ((↑) : K.vertices → E)
    (fun i => Pi.single i 1) (fun _ => 0)
  obtain ⟨f, hf, hfv⟩ := K.exists_affineOnFaces_eqOn_vertices v
  have hv (i : K.vertices) : f i = Pi.single i 1 := by
    rw [hfv i.property]
    exact Subtype.val_injective.extend_apply _ _ i
  refine ⟨f, hf, ?_⟩
  intro q hq
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq
  obtain ⟨a, ha⟩ := hf (s.map (Function.Embedding.subtype _)) hs
  have hx : barycentricMap ((↑) : K.vertices → E) q ∈
      convexHull ℝ ((s.map (Function.Embedding.subtype _)) : Set E) := by
    rw [Finset.coe_map, Function.Embedding.coe_subtype, ← image_barycentricFace]
    exact mem_image_of_mem _ hqs
  rw [ha hx]
  change a.toAffineMap (barycentricMap ((↑) : K.vertices → E) q) = q
  rw [map_barycentricMap a.toAffineMap _ hqs.1.2]
  change (∑ i : K.vertices, q i • a (i : E)) = q
  have hsum : (∑ i : K.vertices, q i • a (i : E)) = ∑ i, q i • Pi.single i 1 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · have his : (i : E) ∈ s.map (Function.Embedding.subtype _) :=
        Finset.mem_map.mpr ⟨i, hi, rfl⟩
      rw [← ha (subset_convexHull ℝ _ his), hv]
    · rw [hqs.2 i hi, zero_smul, zero_smul]
  rw [hsum]
  ext i
  simp [Pi.single_apply, Pi.smul_apply, Finset.sum_apply]

/-- Barycentric synthesis on a finite geometric complex is
injective without a global vertex-independence premise.
See Hudson pp. 15--19 and M76 derivation 92. -/
theorem injOn_barycentricMap_vertexComplex (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    InjOn (barycentricMap ((↑) : K.vertices → E))
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace := by
  obtain ⟨_, _, hleft⟩ := K.exists_barycentric_leftInverse
  exact hleft.injOn

/-- The actual geometric carrier is homeomorphic to its finite
barycentric realization, retaining the original subspace topology.
Empty complexes are included. See Hudson pp. 15--19 and M76
derivation 92. -/
noncomputable def finiteBarycentricHomeomorph (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace ≃ₜ K.space := by
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let v := ((↑) : K.vertices → E)
  let : CompactSpace A.barycentricSpace :=
    isCompact_iff_compactSpace.mp A.isCompact_barycentricSpace
  let e : A.barycentricSpace ≃ₜ barycentricMap v '' A.barycentricSpace :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn (barycentricMap v) A.barycentricSpace
        K.injOn_barycentricMap_vertexComplex)
      (((barycentricMap v).continuous.comp continuous_subtype_val).subtype_mk _)
  exact e.trans (Homeomorph.setCongr K.image_barycentricSpace)

/-- The realization homeomorphism is the original weighted
vertex sum. See Hudson p. 15 and M76 derivation 92. -/
theorem finiteBarycentricHomeomorph_apply (K : SimplicialComplex ℝ E)
    [Fintype K.vertices]
    (q : K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace) :
    (K.finiteBarycentricHomeomorph q : E) = barycentricMap ((↑) : K.vertices → E) q := rfl

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.GeometricOpenStars
section
/-!
# Actual geometric open stars retain every containing face

The inverse of the original finite barycentric homeomorphism defines
the open stars. Its exact support on every original face forces a
positive vertex coordinate to be a vertex of that same entire face.
This supplies the pair approximation in Hatcher, Theorem 3.1, p. 45,
reconstructed in Dehn derivations 022 section 3 and 023 sections 1--2.
-/

set_option autoImplicit false

open Set StdSimplexCore

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.vertices]

/-- The actual positive-coordinate star in the original geometric
carrier and its original subspace topology. See Dehn 023, section 1. -/
def geometricOpenVertexStar (i : K.vertices) : Set K.space :=
  K.finiteBarycentricHomeomorph.symm ⁻¹'
    K.vertexAbstractComplex.toPreAbstractSimplicialComplex.openVertexStar i

/-- Each actual geometric positive-coordinate star is relatively open.
See Dehn derivation 023, section 1. -/
theorem isOpen_geometricOpenVertexStar (i : K.vertices) :
    IsOpen (K.geometricOpenVertexStar i) :=
  (K.vertexAbstractComplex.toPreAbstractSimplicialComplex.isOpen_openVertexStar i).preimage
    K.finiteBarycentricHomeomorph.symm.continuous

/-- The actual geometric stars cover the whole original carrier,
including all points on proper faces. See Dehn 023, section 1. -/
theorem exists_mem_geometricOpenVertexStar (x : K.space) :
    ∃ i, x ∈ K.geometricOpenVertexStar i :=
  K.vertexAbstractComplex.toPreAbstractSimplicialComplex.exists_mem_openVertexStar
    (K.finiteBarycentricHomeomorph.symm x)

/-- A positive coordinate belongs to every original face containing
the point. The exact inverse barycentric support proves this without
global affine independence. See Dehn derivation 023, section 1. -/
theorem mem_face_of_mem_geometricOpenVertexStar {x : K.space} {t : Finset E}
    (ht : t ∈ K.faces) (hxt : x.val ∈ convexHull ℝ (t : Set E))
    {i : K.vertices} (hi : x ∈ K.geometricOpenVertexStar i) : i.val ∈ t := by
  classical
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let s := K.allVertexFacesEquiv.symm ⟨t, ht⟩
  have hmap : s.val.map (Function.Embedding.subtype _) = t :=
    congrArg (fun q : K.faces => q.val) (K.allVertexFacesEquiv.apply_symm_apply ⟨t, ht⟩)
  have hset : (s.val.map (Function.Embedding.subtype _) : Set E) =
      Subtype.val '' (s.val : Set K.vertices) :=
    Finset.coe_map (Function.Embedding.subtype _) s.val
  have hx : x.val ∈ barycentricMap ((↑) : K.vertices → E) '' barycentricFace s.val := by
    rw [image_barycentricFace, ← hset, hmap]
    exact hxt
  obtain ⟨q, hq, hqx⟩ := hx
  let r : A.barycentricSpace := ⟨q, A.barycentricFace_subset_barycentricSpace s.property hq⟩
  have hrx : K.finiteBarycentricHomeomorph r = x := Subtype.ext hqx
  have hcoords : K.finiteBarycentricHomeomorph.symm x = r := by
    rw [← hrx, Homeomorph.symm_apply_apply]
  have hpos : 0 < (K.finiteBarycentricHomeomorph.symm x).val i := hi
  rw [hcoords] at hpos
  have his : i ∈ s.val :=
    A.mem_face_of_mem_openVertexStar (q := r) hq hpos
  rw [← hmap]
  exact Finset.mem_map.mpr ⟨i, his, rfl⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.CarrierSimplicialApproximation
section
/-!
# Actual simplicial approximation retaining every containing target face

Whole closed-star control selects actual target vertices. Interpolation
on the actual fine source complex then preserves every original target
face containing the image point, including all marked subcomplexes.
See Hatcher, Theorem 3.1, p. 45, and the explicit PL reconstruction in
Dehn derivations 022 section 3 and 023 section 2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Construct one finite source subdivision and an actual face-affine
map preserving every target face containing each original image point.
The entire carrier and all target subcomplexes are retained.
See Dehn derivation 023, section 2. -/
theorem exists_carrier_simplicial_approximation
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P : SimplicialComplex ℝ G) (hP : P.faces.Finite)
    (f : C(K.space, P.space)) :
    ∃ (g : E → G) (L : SimplicialComplex ℝ E),
      L.faces.Finite ∧ L.IsSubdivision K ∧ L.AffineOnFaces g ∧
      ∀ (x : K.space) (t : Finset G), t ∈ P.faces →
        (f x : G) ∈ convexHull ℝ (t : Set G) → g x ∈ convexHull ℝ (t : Set G) := by
  classical
  let : Fintype P.vertices := (P.finite_vertices_of_finite_faces hP).fintype
  let U : P.vertices → Set K.space := fun i => f ⁻¹' P.geometricOpenVertexStar i
  have hU (i : P.vertices) : IsOpen (U i) :=
    (P.isOpen_geometricOpenVertexStar i).preimage f.continuous
  have hcover (x : K.space) : ∃ i, x ∈ U i := P.exists_mem_geometricOpenVertexStar (f x)
  obtain ⟨L, hL, hLK, hstars⟩ := K.exists_finite_subdivision_stars hK U hU hcover
  choose a ha using fun p : L.vertices => hstars p.val p.property
  let v : E → G := Function.extend ((↑) : L.vertices → E)
    (fun p => (a p : G)) (fun _ => 0)
  obtain ⟨g, hg, hgv⟩ := L.exists_affineOnFaces_eqOn_vertices v
  have hga (p : L.vertices) : g p = (a p : G) :=
    (hgv p.property).trans (Subtype.val_injective.extend_apply _ _ p)
  refine ⟨g, L, hL, hLK, hg, ?_⟩
  intro x t ht hxt
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hLK.space_eq.symm.subset x.property)
  apply hg.mapsTo_convexHull hs _ hxs
  rintro y ⟨p, hp, rfl⟩
  have hpL : p ∈ L.vertices := L.down_closed hs
    (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
  let pv : L.vertices := ⟨p, hpL⟩
  have hxstar : x.val ∈ (L.closedFaceStar {p}).space := by
    apply (L.closedFaceStar {p}).convexHull_subset_space (s := s) _ hxs
    refine ⟨hs, ?_⟩
    simpa only [Finset.singleton_union, Finset.insert_eq_of_mem hp] using hs
  change g pv ∈ t
  rw [hga pv]
  exact P.mem_face_of_mem_geometricOpenVertexStar ht hxt (ha pv x hxstar)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.VertexInducedSubcomplex
section
/-!
# Subcomplexes induced by a set of vertices

Retaining precisely the faces whose vertices lie in a given
set constructs the full induced subcomplex on those vertices.
This is used for the derived neighborhood retraction. See
Hudson 1969, pp. 8--9 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Retain exactly the original faces all of whose vertices
belong to the prescribed set. See Hudson pp. 8--9 and M76
derivation 270. -/
def vertexSubcomplex (K : SimplicialComplex ℝ E) (V : Set E) :
    SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∀ v ∈ s, v ∈ V}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun v hv => hs.2 v (hts hv)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- A vertex-induced subcomplex is contained in its original
complex. See Hudson pp. 8--9 and M76 derivation 270. -/
theorem vertexSubcomplex_le (K : SimplicialComplex ℝ E) (V : Set E) :
    K.vertexSubcomplex V ≤ K := fun _ hs => hs.1

/-- The retained vertices are precisely the original vertices
in the prescribed set. See Hudson pp. 8--9 and derivation 270. -/
theorem vertexSubcomplex_vertices (K : SimplicialComplex ℝ E) (V : Set E) :
    (K.vertexSubcomplex V).vertices = K.vertices ∩ V := by
  ext v
  change ({v} ∈ K.faces ∧ ∀ x ∈ ({v} : Finset E), x ∈ V) ↔
    ({v} ∈ K.faces ∧ v ∈ V)
  simp only [Finset.mem_singleton, forall_eq]

/-- A vertex-induced subcomplex of a finite complex is finite.
See Hudson pp. 8--9 and M76 derivation 270. -/
theorem vertexSubcomplex_finite (K : SimplicialComplex ℝ E) (V : Set E)
    (hK : K.faces.Finite) : (K.vertexSubcomplex V).faces.Finite :=
  hK.subset (K.vertexSubcomplex_le V)

/-- A subcomplex whose vertices are all retained lies in the
vertex-induced subcomplex. See Hudson pp. 8--9 and derivation 270. -/
theorem le_vertexSubcomplex {K L : SimplicialComplex ℝ E} {V : Set E}
    (hLK : L ≤ K) (hLV : L.vertices ⊆ V) : L ≤ K.vertexSubcomplex V := by
  intro s hs
  refine ⟨hLK hs, fun v hv => ?_⟩
  apply hLV
  exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricNeighborhoodCarrier
section
/-!
# The actual carrier of a barycentric neighborhood

Retain the barycentric vertices whose coarse faces meet the
original subcomplex vertices. Every fine simplex meeting the
original carrier is retained. The discarded finite union of
closed simplices gives an open neighborhood of that carrier.
See Hudson 1969, pp. 8--9 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The actual derived neighborhood retains coarse face
centroids precisely when those faces have a vertex in the
original subcomplex. See Hudson pp. 8--9 and derivation 270. -/
noncomputable def barycentricNeighborhood (L : SimplicialComplex ℝ E) :
    SimplicialComplex ℝ E :=
  K.barycentricSubdivision.vertexSubcomplex
    {x | ∃ s ∈ K.faces, (∃ v ∈ s, v ∈ L.vertices) ∧ s.centroid ℝ id = x}

/-- The derived neighborhood is a finite subcomplex of the
same barycentric subdivision. See Hudson pp. 8--9 and
M76 derivation 270. -/
theorem barycentricNeighborhood_finite (L : SimplicialComplex ℝ E) :
    (K.barycentricNeighborhood L).faces.Finite :=
  K.barycentricSubdivision.vertexSubcomplex_finite _ K.barycentricSubdivision_finite

/-- Derived neighborhood faces are original barycentric
faces. See Hudson pp. 8--9 and M76 derivation 270. -/
theorem barycentricNeighborhood_le (L : SimplicialComplex ℝ E) :
    K.barycentricNeighborhood L ≤ K.barycentricSubdivision :=
  K.barycentricSubdivision.vertexSubcomplex_le _

/-- Every barycentric simplex meeting the original subcomplex
carrier is retained in the derived neighborhood. See Hudson
pp. 8--9 and M76 derivation 270. -/
theorem mem_barycentricNeighborhood_of_inter_nonempty
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K)
    {t : Finset E} (ht : t ∈ K.barycentricSubdivision.faces)
    (hne : (convexHull ℝ (t : Set E) ∩ L.space).Nonempty) :
    t ∈ (K.barycentricNeighborhood L).faces := by
  classical
  let : Fintype L.faces := Fintype.ofFinite L.faces
  obtain ⟨x, hxt, hxL⟩ := hne
  have hxL' : x ∈ L.barycentricSubdivision.space :=
    L.barycentricSubdivision_isSubdivision.space_eq.symm ▸ hxL
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hxL'
  have hux : x ∈ convexHull ℝ ((t : Set E) ∩ (u : Set E)) :=
    K.barycentricSubdivision.inter_subset_convexHull ht
      (L.barycentricSubdivision_mono hLK hu) ⟨hxt, hxu⟩
  obtain ⟨z, hzt, hzu⟩ := convexHull_nonempty_iff.mp ⟨x, hux⟩
  have hzL : z ∈ L.barycentricSubdivision.vertices :=
    L.barycentricSubdivision.down_closed hu (Finset.singleton_subset_iff.mpr hzu)
      (Finset.singleton_nonempty z)
  obtain ⟨a, ha, hfaces, hchain, heq⟩ :=
    (K.barycentricSubdivision_faces_of_face_chains t).mp ht
  obtain ⟨tau, htau, hctau⟩ := Finset.mem_image.mp (heq ▸ hzt)
  have htauL : tau ∈ L.faces :=
    (K.faceCentroid_mem_barycentricSubdivision_iff hLK ⟨tau, hfaces tau htau⟩).mp
      (hctau.symm ▸ hzL)
  refine ⟨ht, ?_⟩
  intro y hy
  obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp (heq ▸ hy)
  refine ⟨s, hfaces s hs, ?_, hcs⟩
  rcases hchain s hs tau htau with hst | hts
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hfaces s hs)
    exact ⟨v, hv, L.down_closed htauL (Finset.singleton_subset_iff.mpr (hst hv))
      (Finset.singleton_nonempty v)⟩
  · obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces htauL
    exact ⟨v, hts hv, L.down_closed htauL (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)⟩

/-- The actual derived neighborhood contains the entire
original subcomplex carrier. See Hudson pp. 8--9 and
M76 derivation 270. -/
theorem space_subset_barycentricNeighborhood
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K) :
    L.space ⊆ (K.barycentricNeighborhood L).space := by
  intro x hx
  have hxK : x ∈ K.space := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact K.convexHull_subset_space (hLK hs) hxs
  have hxK' : x ∈ K.barycentricSubdivision.space :=
    K.barycentricSubdivision_isSubdivision.space_eq.symm ▸ hxK
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxK'
  exact (K.barycentricNeighborhood L).convexHull_subset_space
    (K.mem_barycentricNeighborhood_of_inter_nonempty hLK ht ⟨x, hxt, hx⟩) hxt

/-- An ambient open set contains the original subcomplex and
meets the original complex only inside its derived neighborhood.
No ambient interior of the original complex is assumed.
See Hudson pp. 8--9 and M76 derivation 270. -/
theorem exists_open_barycentricNeighborhood
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K) :
    ∃ U : Set E, IsOpen U ∧ L.space ⊆ U ∧
      U ∩ K.space ⊆ (K.barycentricNeighborhood L).space := by
  classical
  let B : Set (Finset E) :=
    {t | t ∈ K.barycentricSubdivision.faces ∧ t ∉ (K.barycentricNeighborhood L).faces}
  have hB : B.Finite := K.barycentricSubdivision_finite.subset (fun _ ht => ht.1)
  let bad : Set E := ⋃ t ∈ B, convexHull ℝ (t : Set E)
  have hbad : IsClosed bad := hB.isClosed_biUnion
    (fun t _ => t.finite_toSet.isClosed_convexHull ℝ)
  refine ⟨badᶜ, hbad.isOpen_compl, ?_, ?_⟩
  · intro x hx hxb
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxb
    exact ht.2 (K.mem_barycentricNeighborhood_of_inter_nonempty hLK ht.1 ⟨x, hxt, hx⟩)
  · rintro x ⟨hx, hxK⟩
    have hxK' : x ∈ K.barycentricSubdivision.space :=
      K.barycentricSubdivision_isSubdivision.space_eq.symm ▸ hxK
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxK'
    have htN : t ∈ (K.barycentricNeighborhood L).faces := by
      by_contra hnot
      exact hx (mem_iUnion₂.mpr ⟨t, ⟨ht, hnot⟩, hxt⟩)
    exact (K.barycentricNeighborhood L).convexHull_subset_space htN hxt

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricNeighborhoodRetraction
section
/-!
# Affine retraction of a derived neighborhood

For a full subcomplex, send each retained coarse-face centroid
to the centroid of its original vertices in the subcomplex.
Comparable face labels put each entire image simplex in one
target simplex. The map fixes the complete original subcomplex.
See Hudson 1969, pp. 8--9, 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The actual derived neighborhood of a full subcomplex has
a face-affine retraction fixing every point of the original
carrier. No nonempty target is assumed. See Hudson pp. 8--9,
15--19 and M76 derivation 270. -/
theorem exists_barycentricNeighborhood_retraction
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    ∃ r : E → E, (K.barycentricNeighborhood L).AffineOnFaces r ∧
      MapsTo r (K.barycentricNeighborhood L).space L.space ∧ EqOn r id L.space := by
  classical
  let : Fintype L.faces := Fintype.ofFinite L.faces
  let q (s : Finset E) := s.filter (fun v => v ∈ L.vertices)
  have hqne {s : Finset E} (hs : ∃ v ∈ s, v ∈ L.vertices) : (q s).Nonempty := by
    obtain ⟨v, hv, hvL⟩ := hs
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvL⟩⟩
  have hqface {s : Finset E} (hs : s ∈ K.faces) (hmeet : ∃ v ∈ s, v ∈ L.vertices) :
      q s ∈ L.faces := by
    apply hfull _ (K.down_closed hs (Finset.filter_subset _ _) (hqne hmeet))
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  let v : E → E := fun x =>
    if hx : ∃ s : K.faces, s.val.centroid ℝ id = x then (q hx.choose.val).centroid ℝ id
    else 0
  have hv (s : K.faces) : v (s.val.centroid ℝ id) = (q s.val).centroid ℝ id := by
    dsimp only [v]
    split_ifs with hx
    · have heq : hx.choose = s := K.faceCentroid_injective hx.choose_spec
      rw [heq]
    · exact (hx ⟨s, rfl⟩).elim
  obtain ⟨r, hr, hrverts⟩ := K.barycentricSubdivision.exists_affineOnFaces_eqOn_vertices v
  have hrv (s : K.faces) : r (s.val.centroid ℝ id) = (q s.val).centroid ℝ id :=
    (hrverts ((K.mem_barycentricSubdivision_vertices_iff _).mpr
      ⟨s.val, s.property, rfl⟩)).trans (hv s)
  have hrN : (K.barycentricNeighborhood L).AffineOnFaces r :=
    hr.of_face_containment (fun t ht => ⟨t, ht.1, Subset.rfl⟩)
  refine ⟨r, hrN, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hfaces, hchain, heq⟩ :=
      (K.barycentricSubdivision_faces_of_face_chains t).mp ht.1
    have hmeet (s : Finset E) (hs : s ∈ a) : ∃ z ∈ s, z ∈ L.vertices := by
      have hcenter : s.centroid ℝ id ∈ t :=
        heq.symm ▸ Finset.mem_image.mpr ⟨s, hs, rfl⟩
      obtain ⟨u, hu, humeet, hcu⟩ := ht.2 _ hcenter
      have hus : (⟨u, hu⟩ : K.faces) = ⟨s, hfaces s hs⟩ := K.faceCentroid_injective hcu
      have hus' : u = s := congrArg Subtype.val hus
      simpa only [hus'] using humeet
    obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
    have hqm : q m ∈ L.faces := hqface (hfaces m hm) (hmeet m hm)
    have himage : r '' (t : Set E) ⊆ convexHull ℝ (q m : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (heq ▸ hz)
      rw [hrv ⟨s, hfaces s hs⟩]
      have hsm : s ⊆ m := by
        rcases hchain s hs m hm with h | h
        · exact h
        · exact hmax hs h
      have hqm_sub : q s ⊆ q m := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hsm hz'.1, hz'.2⟩
      exact convexHull_mono hqm_sub ((q s).centroid_mem_convexHull (hqne (hmeet s hs)))
    apply L.convexHull_subset_space hqm
    apply convexHull_min himage (convex_convexHull ℝ _)
    rw [← hr.image_convexHull ht.1]
    exact mem_image_of_mem r hxt
  · have hrL : L.barycentricSubdivision.AffineOnFaces r :=
      hr.of_face_containment
        (fun t ht => ⟨t, L.barycentricSubdivision_mono hLK ht, Subset.rfl⟩)
    have heq : EqOn r id L.barycentricSubdivision.space :=
      hrL.eqOn_of_eqOn_vertices
        (L.barycentricSubdivision.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)) (by
          intro x hx
          obtain ⟨s, hs, hcs⟩ := (L.mem_barycentricSubdivision_vertices_iff x).mp hx
          have hqs : q s = s := Finset.filter_eq_self.mpr (fun z hz =>
            L.down_closed hs (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty z))
          simpa only [hqs, hcs, id_eq] using hrv ⟨s, hLK hs⟩)
    rwa [L.barycentricSubdivision_isSubdivision.space_eq] at heq

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.FinitePolyhedronNeighborhoodRetraction
section
/-!
# Finite PL neighborhood retractions onto actual polyhedra

Barycentric subdivision first makes a subcomplex full. A second
subdivision gives its actual finite neighborhood and affine
retraction. Aligning an ambient triangulation with all target
simplices then gives a retraction from an ambient neighborhood
onto any prescribed finite polyhedron. See Hudson 1969,
pp. 8--9, 12--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every finite subcomplex has an actual finite relative
neighborhood with a finite PL retraction fixing its entire
carrier. Fullness is obtained internally by subdivision.
See Hudson pp. 8--9, 15--19 and M76 derivation 270. -/
theorem exists_subcomplex_neighborhood_retraction
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L ≤ K) :
    ∃ (N : SimplicialComplex ℝ E) (r : E → E) (U : Set E),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen U ∧ L.space ⊆ U ∧
      U ∩ K.space ⊆ N.space ∧ N.AffineOnFaces r ∧
      MapsTo r N.space L.space ∧ EqOn r id L.space := by
  classical
  let : Fintype K.faces := hK.fintype
  let : Fintype L.faces := hL.fintype
  let K' := K.barycentricSubdivision
  let L' := L.barycentricSubdivision
  let : Fintype K'.faces := K.barycentricSubdivision_finite.fintype
  let : Fintype L'.faces := L.barycentricSubdivision_finite.fintype
  have hLK' : L' ≤ K' := L.barycentricSubdivision_mono hLK
  have hfull : ∀ s ∈ K'.faces, (∀ v ∈ s, v ∈ L'.vertices) → s ∈ L'.faces :=
    fun _ hs hv => K.barycentricSubdivision_full hLK hs hv
  obtain ⟨r, hr, hmap, hfix⟩ := K'.exists_barycentricNeighborhood_retraction hLK' hfull
  obtain ⟨U, hU, hLU, hUN⟩ := K'.exists_open_barycentricNeighborhood hLK'
  let N := K'.barycentricNeighborhood L'
  have hK'space : K'.space = K.space := K.barycentricSubdivision_isSubdivision.space_eq
  have hL'space : L'.space = L.space := L.barycentricSubdivision_isSubdivision.space_eq
  refine ⟨N, r, U, K'.barycentricNeighborhood_finite L', ?_, hU, ?_, ?_, hr, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    have hx' : x ∈ K'.barycentricSubdivision.space :=
      K'.barycentricSubdivision.convexHull_subset_space
        (K'.barycentricNeighborhood_le L' hs) hxs
    rwa [K'.barycentricSubdivision_isSubdivision.space_eq, hK'space] at hx'
  · rwa [hL'space] at hLU
  · rwa [hK'space] at hUN
  · rwa [hL'space] at hmap
  · rwa [hL'space] at hfix

/-- A finite polyhedron inside a finite carrier becomes the
exact carrier of a subcomplex after subdividing the ambient
complex. All original ambient points are retained. See Hudson
pp. 12--14 and M76 derivation 270. -/
theorem exists_subdivision_with_polyhedron_subcomplex
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) :
    ∃ R L : SimplicialComplex ℝ E, R.faces.Finite ∧ R.IsSubdivision K ∧
      L ≤ R ∧ L.space = J.space := by
  classical
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces =>
    t.val.exists_affine_halfspaces_convexHull (J.indep t.property)
  let Htotal := Finset.univ.biUnion H
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hK hn Htotal
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ R.faces ∧ convexHull ℝ (s : Set E) ⊆ J.space}
      indep := fun hs => R.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨R.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨R.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => R.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨R, L, hR, hRK, fun _ hs => hs.1, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  · intro hx
    have hxR : x ∈ R.space := hRK.space_eq.symm ▸ hJK hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    let i : J.faces := ⟨t, ht⟩
    have hHi : ∀ A ∈ H i, R.RespectsAffineHyperplane A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxH : ∀ A ∈ H i, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
      rw [← hH i]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.exists_face_in_halfspaces (H i) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH i]
      exact hsH v hv
    have hsJ : convexHull ℝ (s : Set E) ⊆ J.space :=
      (convexHull_min hst (convex_convexHull ℝ _)).trans (J.convexHull_subset_space ht)
    exact mem_space_iff.mpr ⟨s, ⟨hs, hsJ⟩, hxs⟩

/-- A finite polyhedron has an actual compact polyhedral
neighborhood inside every prescribed open neighborhood, with
a finite PL retraction fixing the whole original polyhedron.
See Hudson pp. 8--9, 12--19 and M76 derivation 270. -/
theorem exists_finitePL_neighborhood_retraction
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) {W : Set E}
    (hW : IsOpen W) (hJW : J.space ⊆ W) :
    ∃ (N : SimplicialComplex ℝ E) (r : E → E),
      N.faces.Finite ∧ J.space ⊆ interior N.space ∧ N.space ⊆ W ∧
      N.AffineOnFaces r ∧ MapsTo r N.space J.space ∧ EqOn r id J.space := by
  obtain ⟨K, hK, hJK, hKW⟩ := exists_finite_neighborhood_subset_normed
    (J.isCompact_space_of_finite hJ) hW hJW
  obtain ⟨R, L, hR, hRK, hLR, hLJ⟩ :=
    K.exists_subdivision_with_polyhedron_subcomplex J hK hJ (hJK.trans interior_subset)
  have hL : L.faces.Finite := hR.subset hLR
  obtain ⟨N, r, U, hN, hNR, hU, hLU, hUN, hr, hmap, hfix⟩ :=
    R.exists_subcomplex_neighborhood_retraction L hR hL hLR
  refine ⟨N, r, hN, ?_, hNR.trans (hRK.space_eq.subset.trans hKW), hr, ?_, ?_⟩
  · have hinside : U ∩ interior R.space ⊆ N.space :=
      fun _ hx => hUN ⟨hx.1, interior_subset hx.2⟩
    intro x hx
    apply interior_maximal hinside (hU.inter isOpen_interior)
    refine ⟨hLU (hLJ.symm ▸ hx), ?_⟩
    rw [hRK.space_eq]
    exact hJK hx
  · rwa [hLJ] at hmap
  · rwa [hLJ] at hfix

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.MarkedSimplicialApproximation
section
/-!
# Actual finite PL pair approximation in an open boundary mark

An actual fine target subdivision retains the whole marked polyhedron
by explicit subpolyhedron alignment. The carrier approximation then
keeps every straight boundary track in the original open mark.
See Hatcher, Theorem 3.1, p. 45, and the precise PL reconstruction in
Dehn derivations 022 section 3 and 023 sections 2--3.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A continuous finite polyhedral pair has an actual finite PL
approximation whose entire straight homotopy stays in the target,
and whose whole marked-source tracks stay in the original relatively
open target mark. No PL source-boundary premise is used.
See Dehn derivation 023, sections 2--3. -/
theorem exists_marked_finitePL_approximation
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P Z : SimplicialComplex ℝ G) (hP : P.faces.Finite) (hZP : Z ≤ P)
    (f : C(K.space, P.space)) (B : Set K.space) (hB : IsCompact B)
    (O : Set G) (hO : IsOpen ((Subtype.val : Z.space → G) ⁻¹' O))
    (hBO : MapsTo (fun x : K.space => (f x : G)) B (O ∩ Z.space)) :
    ∃ g : E → G, FinitePiecewiseAffineOn g K.space ∧
      (∀ x : K.space, segment ℝ (f x : G) (g x) ⊆ P.space) ∧
      ∀ x ∈ B, segment ℝ (f x : G) (g x) ⊆ O ∩ Z.space := by
  classical
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.mp hO
  have himage : IsCompact ((fun x : K.space => (f x : G)) '' B) :=
    hB.image (continuous_subtype_val.comp f.continuous)
  have himageU : (fun x : K.space => (f x : G)) '' B ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    have h : (⟨(f x : G), (hBO hx).2⟩ : Z.space) ∈
        (Subtype.val : Z.space → G) ⁻¹' O := (hBO hx).1
    rw [← hUO] at h
    exact h
  obtain ⟨rho, hrho, hrhoU⟩ := himage.exists_thickening_subset_open hU himageU
  let n := hP.toFinset.sup Finset.card
  have hn (s : Finset G) (hs : s ∈ P.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hP.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨P₀, hP₀, hP₀P, _, hmesh⟩ :=
    P.exists_finite_subdivision_mesh hP hn (half_pos hrho)
  have hZP₀ : Z.space ⊆ P₀.space := fun _ hx =>
    hP₀P.space_eq.symm.subset (space_subset_of_le hZP hx)
  obtain ⟨R, Z', hR, hRP₀, hZ'R, hZ'⟩ :=
    P₀.exists_subdivision_with_polyhedron_subcomplex Z hP₀ (hP.subset hZP) hZP₀
  have hRP : R.IsSubdivision P := hRP₀.trans hP₀P
  have hdiam (t : Finset G) (ht : t ∈ R.faces) :
      diam (convexHull ℝ (t : Set G)) ≤ rho / 2 := by
    obtain ⟨s, hs, hts⟩ := hRP₀.face_subset t ht
    exact (diam_mono hts (s.finite_toSet.isCompact_convexHull ℝ).isBounded).trans (hmesh s hs)
  let fR : C(K.space, R.space) :=
    ⟨fun x => ⟨(f x : G), hRP.space_eq.symm.subset (f x).property⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  obtain ⟨g, L, hL, hLK, hg, hcarrier⟩ :=
    K.exists_carrier_simplicial_approximation hK R hR fR
  refine ⟨g, ⟨L, hL, hLK.space_eq, hg⟩, ?_, ?_⟩
  · intro x
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (fR x).property
    have hgt := hcarrier x t ht hxt
    exact ((convex_convexHull ℝ (t : Set G)).segment_subset hxt hgt).trans
      (fun _ hy => hRP.space_eq.subset (R.convexHull_subset_space ht hy))
  · intro x hx y hy
    have hxZ' : (fR x : G) ∈ Z'.space := by
      rw [hZ']
      exact (hBO hx).2
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxZ'
    have hgt := hcarrier x t (hZ'R ht) hxt
    have hyt : y ∈ convexHull ℝ (t : Set G) :=
      (convex_convexHull ℝ (t : Set G)).segment_subset hxt hgt hy
    have hyZ : y ∈ Z.space := hZ'.subset (Z'.convexHull_subset_space ht hyt)
    have hdist : dist y (f x : G) < rho :=
      ((dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hyt hxt).trans
        (hdiam t (hZ'R ht))).trans_lt (half_lt_self hrho)
    have hyU : y ∈ U := hrhoU (mem_thickening_iff.mpr
      ⟨(f x : G), mem_image_of_mem (fun x : K.space => (f x : G)) hx, hdist⟩)
    have hyO : (⟨y, hyZ⟩ : Z.space) ∈ (Subtype.val : Z.space → G) ⁻¹' O := by
      rw [← hUO]
      exact hyU
    exact ⟨hyO, hyZ⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polyhedra.Mathlib.MarkedPolyhedronHomotopy
section
/-!
# An actual homotopy for the marked finite PL approximation

The constructed straight tracks define a homotopy into the entire
original target carrier. Every marked-source track stays in the same
relatively open target mark, including the two time endpoints.
See Hatcher, Theorem 3.1, p. 45, and the PL reconstruction in Dehn
derivations 022 section 3 and 023 sections 2--3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Construct an actual finite PL map and a homotopy of the original
continuous map to its carrier restriction, retaining the whole compact
source mark in the original relatively open target mark throughout.
See Dehn derivation 023, sections 2--3. -/
theorem exists_marked_finitePL_homotopy
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P Z : SimplicialComplex ℝ G) (hP : P.faces.Finite) (hZP : Z ≤ P)
    (f : C(K.space, P.space)) (B : Set K.space) (hB : IsCompact B)
    (O : Set G) (hO : IsOpen ((Subtype.val : Z.space → G) ⁻¹' O))
    (hBO : MapsTo (fun x : K.space => (f x : G)) B (O ∩ Z.space)) :
    ∃ (g : E → G) (a : C(K.space, P.space)),
      FinitePiecewiseAffineOn g K.space ∧
      (∀ x : K.space, (a x : G) = g x) ∧
      ∃ H : f.Homotopy a,
        ∀ (t : unitInterval) (x : K.space), x ∈ B → (H (t, x) : G) ∈ O ∩ Z.space := by
  obtain ⟨g, hg, hall, hmark⟩ :=
    K.exists_marked_finitePL_approximation hK P Z hP hZP f B hB O hO hBO
  have hgc : Continuous (fun x : K.space => g x) :=
    hg.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
  let a : C(K.space, P.space) :=
    ⟨fun x => ⟨g x, hall x (right_mem_segment ℝ _ _)⟩, hgc.subtype_mk _⟩
  let fG : C(K.space, G) :=
    ⟨fun x => (f x : G), continuous_subtype_val.comp f.continuous⟩
  let gG : C(K.space, G) := ⟨fun x => g x, hgc⟩
  let H₀ := ContinuousMap.Homotopy.affine fG gG
  have hsegment (z : unitInterval × K.space) :
      H₀ z ∈ segment ℝ (f z.2 : G) (g z.2) :=
    lineMap_mem_segment ℝ _ _ z.1.property
  let H : f.Homotopy a :=
    { toFun := fun z => ⟨H₀ z, hall z.2 (hsegment z)⟩
      continuous_toFun := H₀.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (H₀.map_zero_left x)
      map_one_left := fun x => Subtype.ext (H₀.map_one_left x) }
  exact ⟨g, a, hg, fun _ => rfl, H, fun t x hx => hmark x hx (hsegment (t, x))⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalMarkedPLApproximation
section
/-!
# The original continuous pair becomes a chartwise PL pair

The actual compact image constructs the finite scalar pair. Its
literal inverse transports the constructed PL approximation and the
whole marked homotopy back to the original domain and open boundary
mark. Original affine chart projections prove chartwise PL regularity
on the complete source. See Hatcher, Theorem 3.1, p. 45, and Dehn
derivations 022 section 3 and 023 section 4.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {U M E ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An arbitrary original continuous pair admits an actual chartwise
PL approximation and a whole homotopy in the original region, with
every marked-source track in the original relatively open boundary
mark. The source point only totalizes values off the source carrier.
No initial PL or properness premise is used. See Dehn 023, section 4. -/
theorem exists_original_marked_PL_approximation
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {R : Set M} (hR : IsClosed R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite) (v₀ : S.space)
    (f : C(S.space, R)) (B : Set S.space) (hB : IsCompact B)
    (F : Set M) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' F))
    (hBF : MapsTo (fun x : S.space => (f x : M)) B F) :
    ∃ (g : U → M) (a : C(S.space, R)),
      PolyhedralPLInCharts e g S.space ∧
      (∀ x : S.space, g x = (a x : M)) ∧
      ∃ H : f.Homotopy a,
        ∀ (t : unitInterval) (x : S.space), x ∈ B → (H (t, x) : M) ∈ F := by
  classical
  let : CompactSpace S.space := isCompact_iff_compactSpace.mp (S.isCompact_space_of_finite hS)
  let fM : C(S.space, M) := ⟨fun x => (f x : M), continuous_subtype_val.comp f.continuous⟩
  have himage : IsCompact (range fM) := isCompact_range fM.continuous
  have himageR : range fM ⊆ R := by
    rintro y ⟨x, rfl⟩
    exact (f x).property
  obtain ⟨s, G, C, P, Z, H, _, hAC, hP, hZP, _, _, _, _, hH,
      hboundaryModel, hcharts⟩ :=
    exists_compact_original_PL_pair_model e hcompat hcover hR himage himageR hboundary
  have hfC (x : S.space) : (f x : M) ∈ C := interior_subset (hAC ⟨x, rfl⟩)
  let fC : C(S.space, (C ∩ R : Set M)) :=
    ⟨fun x => ⟨(f x : M), hfC x, (f x).property⟩, fM.continuous.subtype_mk _⟩
  let fP : C(S.space, P.space) :=
    ⟨fun x => H (fC x), H.continuous.comp fC.continuous⟩
  let back : C(P.space, R) :=
    ⟨fun y => ⟨(H.symm y : M), (H.symm y).property.2⟩,
      (continuous_subtype_val.comp H.symm.continuous).subtype_mk _⟩
  have hback (y : P.space) : G (H.symm y) = (y : (s → ℝ × E) × ℝ) :=
    (hH (H.symm y)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply y))
  have hbackBoundary (y : P.space) :
      (y : (s → ℝ × E) × ℝ) ∈ Z.space ↔ (H.symm y : M) ∈ frontier R := by
    simpa only [Homeomorph.apply_symm_apply] using hboundaryModel (H.symm y)
  let u : ((s → ℝ × E) × ℝ) → M := Function.extend
    (Subtype.val : P.space → (s → ℝ × E) × ℝ)
    (fun y => (H.symm y : M)) (fun _ => (f v₀ : M))
  have hu (y : P.space) : u y = (H.symm y : M) :=
    Subtype.val_injective.extend_apply _ _ y
  let iZ : C(Z.space, P.space) :=
    ⟨fun z => ⟨z.val, SimplicialComplex.space_subset_of_le hZP z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let zback : C(Z.space, frontier R) :=
    ⟨fun z => ⟨(H.symm (iZ z) : M), (hbackBoundary (iZ z)).mp z.property⟩,
      (continuous_subtype_val.comp (H.symm.continuous.comp iZ.continuous)).subtype_mk _⟩
  let O : Set ((s → ℝ × E) × ℝ) := u ⁻¹' F
  have hO : IsOpen ((Subtype.val : Z.space → (s → ℝ × E) × ℝ) ⁻¹' O) := by
    have heq : (Subtype.val : Z.space → (s → ℝ × E) × ℝ) ⁻¹' O =
        zback ⁻¹' ((Subtype.val : frontier R → M) ⁻¹' F) := by
      ext z
      change u (iZ z) ∈ F ↔ (H.symm (iZ z) : M) ∈ F
      rw [hu (iZ z)]
    rw [heq]
    exact hFopen.preimage zback.continuous
  have hBO : MapsTo (fun x : S.space => (fP x : (s → ℝ × E) × ℝ)) B (O ∩ Z.space) := by
    intro x hx
    refine ⟨?_, (hboundaryModel (fC x)).mpr (hF (hBF hx))⟩
    change u (fP x) ∈ F
    rw [hu]
    change (H.symm (H (fC x)) : M) ∈ F
    rw [H.symm_apply_apply]
    exact hBF hx
  obtain ⟨q, aP, hq, haP, eta, heta⟩ :=
    S.exists_marked_finitePL_homotopy hS P Z hP hZP fP B hB O hO hBO
  let g : U → M := u ∘ q
  let a : C(S.space, R) := back.comp aP
  have hga (x : S.space) : g x = (a x : M) := by
    change u (q x) = (H.symm (aP x) : M)
    rw [← haP x, hu]
  have hgc : ContinuousOn g S.space := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp a.continuous).congr (fun x => (hga x).symm))
  have hgC : MapsTo g S.space C := by
    intro x hx
    rw [hga ⟨x, hx⟩]
    exact (H.symm (aP ⟨x, hx⟩)).property.1
  have hGg : EqOn (G ∘ g) q S.space := by
    intro x hx
    change G (g x) = q x
    rw [hga ⟨x, hx⟩]
    exact (hback (aP ⟨x, hx⟩)).trans (haP ⟨x, hx⟩)
  have hg : PolyhedralPLInCharts e g S.space :=
    polyhedralPLInCharts_of_affine_projections e G C hcharts S hS hgc hgC hq hGg
  have hstart : back.comp fP = f := by
    ext x
    change (H.symm (H (fC x)) : M) = (f x : M)
    rw [H.symm_apply_apply]
    rfl
  let etaM : f.Homotopy a := ((ContinuousMap.Homotopy.refl back).comp eta).cast hstart rfl
  refine ⟨g, a, hg, hga, etaM, ?_⟩
  intro t x hx
  have h := (heta t x hx).1
  change u (eta (t, x)) ∈ F at h
  rw [hu] at h
  exact h

end OpenPartialHomeomorph
end
