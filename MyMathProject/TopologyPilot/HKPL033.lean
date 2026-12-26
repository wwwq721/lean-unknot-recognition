-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Join
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL029
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL032

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.ContinuousInverseFamily
section
/-!
# Joint continuity of uniformly controlled inverse families

A uniform inverse distance bound transfers joint continuity
to inverses. This supplies the isotopy condition for the small
supported deformations in Alexander 1924, p. 7 and M76
derivation 143.
-/

set_option autoImplicit false

open Filter
open scoped Topology NNReal

namespace Homeomorph

/-- Jointly continuous homeomorphisms with one uniform inverse
distance bound have jointly continuous inverses. No compactness
of the parameter or ambient spaces is needed. See derivation 143. -/
theorem continuous_symm_family_of_antilipschitz {T X Y : Type*}
    [TopologicalSpace T] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (H : T → X ≃ₜ Y) (hH : Continuous (fun p : T × X => H p.1 p.2))
    {K : ℝ≥0} (hK : ∀ t, AntilipschitzWith K (H t)) :
    Continuous (fun p : T × Y => (H p.1).symm p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let x : X := (H p.1).symm p.2
  have hc : Continuous (fun q : T × Y => (K : ℝ) * dist q.2 (H q.1 x)) :=
    continuous_const.mul (continuous_snd.dist (hH.comp (continuous_fst.prodMk continuous_const)))
  have ht : Tendsto (fun q : T × Y => (K : ℝ) * dist q.2 (H q.1 x)) (𝓝 p) (𝓝 0) := by
    simpa [x] using hc.continuousAt.tendsto (x := p)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro q
  simpa only [Homeomorph.apply_symm_apply] using (hK q.1).le_mul_dist ((H q.1).symm q.2) x

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Isotopy.SmallSupportedPLIsotopy
section
/-!
# Jointly continuous small supported PL deformations

Uniform inverse distance control makes the inverse family jointly
continuous as well. The signed family has the exact displacement
formula and fixes the full exterior of the carrier interior.
See Alexander 1924, p. 7, Hudson 1969, pp. 15--19 and
M76 derivation 143.
-/

set_option autoImplicit false

open Set Geometry
open scoped NNReal

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A frontier-zero finite PL displacement on a convex carrier
gives a small signed ambient isotopy with jointly continuous
forward and inverse families and finite PL carrier restrictions.
At parameter zero the displayed formula is the identity.
See M76 derivation 143. -/
theorem FinitePiecewiseAffineOn.exists_small_supported_isotopy
    {f : E → E} {C : Set E} (hf : FinitePiecewiseAffineOn f C) (hcv : Convex ℝ C)
    (hzero : ∀ x ∈ frontier C, f x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
      Continuous (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
      Continuous (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
      (∀ (t : Icc (-ε) ε) (x : E), H t x = x + (t : ℝ) • C.indicator f x) ∧
      ∀ t : Icc (-ε) ε, (∀ x, x ∉ interior C → H t x = x) ∧ H t '' C = C ∧
        ∃ e : C ≃ₜ C, e.IsFinitePL ∧ ∀ x : C, (e x : E) = H t x := by
  classical
  obtain ⟨δ, hδ, hdeform⟩ := hf.exists_small_supported_deformation hcv hzero
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith hcv
  have hcopy := hf
  obtain ⟨K, hK, hKC, _⟩ := hcopy
  have hCc : IsClosed C := by
    rw [← hKC]
    exact (K.isCompact_space_of_finite hK).isClosed
  have hu := hL.indicator_of_eq_zero_frontier hCc hzero
  let η : ℝ := ((L : ℝ) + 1)⁻¹ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : η * ((L : ℝ) + 1) = 1 / 2 := by
    have hpos : 0 < (L : ℝ) + 1 := by positivity
    dsimp [η]
    field_simp
  let ε := Min.min δ η
  have hε : 0 < ε := lt_min hδ hη
  have htδ (t : Icc (-ε) ε) : |(t : ℝ)| ≤ δ :=
    (abs_le.mpr t.property).trans (min_le_left _ _)
  choose H hH using fun t : Icc (-ε) ε => hdeform t (htδ t)
  have hformula (t : Icc (-ε) ε) (x : E) :
      H t x = x + (t : ℝ) • C.indicator f x := by
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      exact (hH t).1 x hx
    · rw [indicator_of_notMem hx, smul_zero, add_zero]
      exact (hH t).2.1 x (fun hi => hx (interior_subset hi))
  have hcont : Continuous (fun p : Icc (-ε) ε × E => H p.1 p.2) := by
    simp_rw [hformula]
    exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul
      (hu.continuous.comp continuous_snd))
  have hanti (t : Icc (-ε) ε) : AntilipschitzWith 2 (H t) := by
    have htη : |(t : ℝ)| ≤ η := (abs_le.mpr t.property).trans (min_le_right _ _)
    have hsmall : |(t : ℝ)| * (L : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right htη L.coe_nonneg).trans (by nlinarith)
    have heq : (H t : E → E) = fun x => x + (t : ℝ) • C.indicator f x :=
      funext (hformula t)
    rw [heq]
    exact hu.antilipschitzWith_id_add_smul hsmall
  exact ⟨ε, hε, H, hcont, Homeomorph.continuous_symm_family_of_antilipschitz H hcont hanti,
    hformula, fun t => (hH t).2⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.ProtectedVertexMotion
section
/-!
# An actual small ambient move of one unprotected vertex

The finite affine family determines a direction. The proved
supported-isotopy bound then determines a positive allowed
parameter. The resulting actual homeomorphisms fix the entire
protected carrier and frontier, with uniformly small displacement.
See Hudson1969, Lemma4.5, pp.96--97, and Dehn029, section2.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.SimplicialComplex

/-- Move one actual vertex off a finite affine family by an
arbitrarily small ambient isotopy with finite PL slices. The
whole protected subcomplex, all other original vertices and the
entire exterior of the carrier interior are fixed. Each slice
is affine on the same original faces. See Dehn029, section2. -/
theorem exists_small_protected_vertex_motion
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (hfront : frontier J.space ⊆ Q.space)
    {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices)
    (A : ι → AffineSubspace ℝ E) (hA : ∀ i, A i ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : I → E ≃ₜ E,
      Continuous (fun p : I × E => H p.1 p.2) ∧
      Continuous (fun p : I × E => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, x ∉ interior J.space → H t x = x) ∧
      (∀ t x, x ∈ Q.space → H t x = x) ∧
      (∀ t w, w ∈ J.vertices → w ≠ v → H t w = w) ∧
      (∀ t, H t '' J.space = J.space ∧
        ∃ e : J.space ≃ₜ J.space, e.IsFinitePL ∧ ∀ x : J.space, (e x : E) = H t x) ∧
      (∀ t x, dist (H t x) x < ε) ∧
      (∀ i, H 1 v ∉ A i) ∧ ∀ t, J.AffineOnFaces (H t) := by
  obtain ⟨u, hu⟩ := AffineSubspace.exists_avoiding_directions A hA
  obtain ⟨f, hf, hfv, hfw, hfb, hfQ⟩ :=
    J.exists_protected_vertex_displacement Q hQJ hv hvQ u
  have hfzero : ∀ x ∈ frontier J.space, f x = 0 := fun _ hx => hfQ (hfront hx)
  obtain ⟨δ, hδ, G, hGcont, hGinv, hGformula, hGrest⟩ :=
    (hf.finitePiecewiseAffineOn hJ).exists_small_supported_isotopy hcv hfzero
  have hbound : 0 < min δ (ε / (‖u‖ + 1)) :=
    lt_min hδ (div_pos hε (by positivity))
  obtain ⟨a, ha, havoid⟩ := AffineSubspace.exists_pos_small_line_avoiding A v u hu hbound
  have haδ : a ≤ δ := ha.2.le.trans (min_le_left _ _)
  have haε : a * (‖u‖ + 1) < ε :=
    (lt_div_iff₀ (by positivity)).mp (ha.2.trans_le (min_le_right _ _))
  have hanorm : a * ‖u‖ < ε := by nlinarith [ha.1]
  have htime (t : I) : 0 ≤ (t : ℝ) * a ∧ (t : ℝ) * a ≤ a := by
    constructor
    · exact mul_nonneg t.property.1 ha.1.le
    · nlinarith [t.property.2, ha.1]
  let θ : I → Icc (-δ) δ := fun t =>
    ⟨(t : ℝ) * a, ⟨(neg_nonpos.mpr hδ.le).trans (htime t).1,
      (htime t).2.trans haδ⟩⟩
  have hθ : Continuous θ :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  let H : I → E ≃ₜ E := fun t => G (θ t)
  have hformula (t : I) (x : E) (hx : x ∈ J.space) :
      H t x = x + ((t : ℝ) * a) • f x := by
    simpa only [H, θ, indicator_of_mem hx] using hGformula (θ t) x
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hGcont.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · exact hGinv.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · intro x
    change G (θ 0) x = x
    rw [hGformula]
    change x + ((0 : ℝ) * a) • J.space.indicator f x = x
    simp only [zero_mul, zero_smul, add_zero]
  · intro t x hx
    exact (hGrest (θ t)).1 x hx
  · intro t x hx
    rw [hformula t x (space_subset_of_le hQJ hx), hfQ hx, smul_zero, add_zero]
  · intro t w hw hwv
    rw [hformula t w (J.vertices_subset_space hw), hfw w hw hwv, smul_zero, add_zero]
  · intro t
    exact (hGrest (θ t)).2
  · intro t x
    by_cases hx : x ∈ J.space
    · rw [hformula t x hx, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (htime t).1]
      exact ((mul_le_mul_of_nonneg_left (hfb x hx) (htime t).1).trans
        (mul_le_mul_of_nonneg_right (htime t).2 (norm_nonneg u))).trans_lt hanorm
    · have hfix : H t x = x :=
        (hGrest (θ t)).1 x (fun hi => hx (interior_subset hi))
      rw [hfix, dist_self]
      exact hε
  · intro i
    have hval : H 1 v = v + a • u := by
      simpa only [Set.Icc.coe_one, one_mul, hfv] using
        hformula 1 v (J.vertices_subset_space hv)
    rw [hval]
    exact havoid i
  · intro t s hs
    obtain ⟨b, hb⟩ := hf s hs
    refine ⟨ContinuousAffineMap.id ℝ E + ((t : ℝ) * a) • b, ?_⟩
    intro x hx
    change H t x = x + ((t : ℝ) * a) • b x
    rw [hformula t x (J.convexHull_subset_space hs hx), hb hx]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.ProtectedMotionImage
section
/-!
# The same protected subcomplex after an actual vertex motion

An endpoint fixes the entire protected carrier. Its actual embedded
image therefore contains the same protected faces, and the next
face-affine endpoint composes on the original triangulation.
See Hudson1969, Lemma4.5, and Dehn029, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {J Q : SimplicialComplex ℝ E} {f g : E → E}

/-- A face-affine embedding fixing a whole subcomplex retains
its literal faces in the actual image complex. See Dehn029,
section3; no new protected carrier is chosen. -/
theorem AffineOnFaces.protected_le_embeddedImage
    (hf : J.AffineOnFaces f) (hinj : InjOn f J.space)
    (hQJ : Q ≤ J) (hfix : EqOn f id Q.space) :
    Q ≤ hf.embeddedImage hinj := by
  classical
  intro s hs
  change s ∈ (hf.embeddedImage hinj).faces
  rw [hf.embeddedImage_faces hinj]
  refine ⟨s, hQJ hs, ?_⟩
  calc
    s.image f = s.image id := by
      apply Finset.image_congr
      intro x hx
      exact hfix (Q.subset_space hs hx)
    _ = s := Finset.image_id

/-- A second face-affine map on the actual embedded image
composes on the original faces. See Dehn029, section3. -/
theorem AffineOnFaces.comp_on_embeddedImage
    (hf : J.AffineOnFaces f) (hinj : InjOn f J.space)
    (hg : (hf.embeddedImage hinj).AffineOnFaces g) :
    J.AffineOnFaces (g ∘ f) := by
  classical
  apply hf.comp_of_face_images hg
  intro s hs
  refine ⟨s.image f, ?_, ?_⟩
  · rw [hf.embeddedImage_faces hinj]
    exact mem_image_of_mem _ hs
  · rw [Finset.coe_image]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.FiniteProtectedVertexMotion
section
/-!
# Actual finite protected vertex selection

Successive moves use the actual endpoint image complex. Earlier
selected images are retained as vertices fixed by later moves.
The prefix formula records every proper affine span avoided at
each step. See Hudson1969, Lemma4.5, and Dehn029, section3.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

/-- Move a finite ordered list of unprotected vertices by an
actual small ambient motion. At the endpoint each selected
vertex avoids every proper affine span generated by the fixed
finite set and earlier selected images. The original faces,
whole carrier and whole protection are retained as in Dehn029,
section3. Only the endpoint is asserted affine on original faces. -/
theorem exists_finite_protected_vertex_motion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (hfront : frontier J.space ⊆ Q.space)
    (l : List E) (hl : l.Nodup)
    (hvertices : ∀ v ∈ l, v ∈ J.vertices)
    (hfree : ∀ v ∈ l, v ∉ Q.vertices)
    (T : Set E) (hT : T.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : PLCarrierMotion J.space Q.space ε,
      J.AffineOnFaces (H.map 1) ∧
      (∀ t w, w ∈ J.vertices → w ∉ l → H.map t w = w) ∧
      ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
        ∀ S : Finset E,
          (S : Set E) ⊆ T ∪ H.map 1 '' {w | w ∈ p} →
          affineSpan ℝ (S : Set E) ≠ ⊤ →
          H.map 1 v ∉ affineSpan ℝ (S : Set E) := by
  classical
  induction l generalizing J T ε with
  | nil =>
    refine ⟨PLCarrierMotion.refl J hJ Q.space hε, ?_, ?_, ?_⟩
    · exact J.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)
    · intro t w _ _
      rfl
    · intro p v q hp
      have := congrArg List.length hp
      simp only [List.length_nil, List.length_append, List.length_cons] at this
      omega
  | cons v l ih =>
    have hnodup := List.nodup_cons.mp hl
    have hv : v ∈ J.vertices := hvertices v (List.mem_cons_self ..)
    have hvQ : v ∉ Q.vertices := hfree v (List.mem_cons_self ..)
    have hhalf : 0 < ε / 2 := half_pos hε
    let B : Finset (Finset E) := hT.toFinset.powerset.filter
      (fun S => affineSpan ℝ (S : Set E) ≠ ⊤)
    let A : B → AffineSubspace ℝ E := fun S => affineSpan ℝ (S.val : Set E)
    have hA : ∀ i, A i ≠ ⊤ := fun i => (Finset.mem_filter.mp i.property).2
    obtain ⟨F, hFcont, hFinv, hFzero, hFout, hFQ, hFother,
      hFC, hFsmall, hFavoid, hFaff⟩ :=
      exists_small_protected_vertex_motion J Q hJ hcv hQJ hfront hv hvQ A hA hhalf
    have hfirstAvoid (S : Finset E) (hST : (S : Set E) ⊆ T)
        (hproper : affineSpan ℝ (S : Set E) ≠ ⊤) :
        F 1 v ∉ affineSpan ℝ (S : Set E) := by
      have hSB : S ∈ B := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hproper⟩
        intro x hx
        exact hT.mem_toFinset.mpr (hST hx)
      exact hFavoid ⟨S, hSB⟩
    have htailFix (t : I) (w : E) (hw : w ∈ l) : F t w = w := by
      apply hFother t w (hvertices w (List.mem_cons_of_mem _ hw))
      intro he
      exact hnodup.1 (he ▸ hw)
    have hinj : InjOn (F 1) J.space := (F 1).injective.injOn
    let J' := (hFaff 1).embeddedImage hinj
    have hJ' : J'.faces.Finite := (hFaff 1).embeddedImage_finite hinj hJ
    have hspace : J'.space = J.space :=
      ((hFaff 1).embeddedImage_space hinj).trans (hFC 1).1
    have hQJ' : Q ≤ J' :=
      (hFaff 1).protected_le_embeddedImage hinj hQJ (hFQ 1)
    have hcv' : Convex ℝ J'.space := hspace.symm ▸ hcv
    have hfront' : frontier J'.space ⊆ Q.space := hspace.symm ▸ hfront
    have hvertices' (w : E) (hw : w ∈ l) : w ∈ J'.vertices := by
      rw [(hFaff 1).embeddedImage_vertices hinj]
      exact ⟨w, hvertices w (List.mem_cons_of_mem _ hw), htailFix 1 w hw⟩
    have hfree' (w : E) (hw : w ∈ l) : w ∉ Q.vertices :=
      hfree w (List.mem_cons_of_mem _ hw)
    obtain ⟨G, hGaff, hGother, hGavoid⟩ := ih J' hJ' hcv' hQJ' hfront'
      hnodup.2 hvertices' hfree' (insert (F 1 v) T) (hT.insert _) hhalf
    have hnewVertex : F 1 v ∈ J'.vertices := by
      rw [(hFaff 1).embeddedImage_vertices hinj]
      exact mem_image_of_mem _ hv
    have hnewNotTail : F 1 v ∉ l := by
      intro hm
      have he : v = F 1 v := (F 1).injective (htailFix 1 (F 1 v) hm).symm
      exact hnodup.1 (he.symm ▸ hm)
    let F₀ : PLCarrierMotion J.space Q.space (ε / 2) :=
      { map := F
        continuous_map := hFcont
        continuous_symm := hFinv
        zero := hFzero
        outside := hFout
        fixed_protected := hFQ
        carrier := fun t => (hFC t).1
        finitePL := fun t => (hFC t).2
        small := hFsmall }
    let G₀ : PLCarrierMotion J.space Q.space (ε / 2) :=
      { map := G.map
        continuous_map := G.continuous_map
        continuous_symm := G.continuous_symm
        zero := G.zero
        outside := by simpa only [hspace] using G.outside
        fixed_protected := G.fixed_protected
        carrier := by simpa only [hspace] using G.carrier
        finitePL := by
          rw [← hspace]
          exact G.finitePL
        small := G.small }
    let f : E → E := fun x => G.map 1 (F 1 x)
    have hhead : f v = F 1 v := hGother 1 _ hnewVertex hnewNotTail
    have htail (w : E) (hw : w ∈ l) : f w = G.map 1 w := by
      change G.map 1 (F 1 w) = G.map 1 w
      rw [htailFix 1 w hw]
    rw [show ε = ε / 2 + ε / 2 by ring]
    refine ⟨F₀.trans G₀, ?_, ?_, ?_⟩
    · exact (hFaff 1).comp_on_embeddedImage hinj hGaff
    · intro t w hw hwl
      have hwv : w ≠ v := by
        intro he
        exact hwl (List.mem_cons.mpr (Or.inl he))
      have hwtail : w ∉ l := fun hm => hwl (List.mem_cons_of_mem _ hm)
      have hw' : w ∈ J'.vertices := by
        rw [(hFaff 1).embeddedImage_vertices hinj]
        exact ⟨w, hw, hFother 1 w hw hwv⟩
      change G.map t (F t w) = w
      rw [hFother t w hw hwv, hGother t w hw' hwtail]
    · intro p x q he S hS hproper
      change (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} at hS
      change f x ∉ affineSpan ℝ (S : Set E)
      cases p with
      | nil =>
        have hx : v = x := (List.cons.inj he).1
        have hST : (S : Set E) ⊆ T := by
          simpa only [List.not_mem_nil, ofPred_false, image_empty, union_empty] using hS
        rw [← hx, hhead]
        exact hfirstAvoid S hST hproper
      | cons u p =>
        have he' : v = u ∧ l = p ++ x :: q := List.cons.inj he
        obtain ⟨rfl, heTail⟩ := he'
        have hp (w : E) (hw : w ∈ p) : w ∈ l := by
          rw [heTail]
          exact List.mem_append_left _ hw
        have hx : x ∈ l := by simp [heTail]
        have hST : (S : Set E) ⊆ insert (F 1 v) T ∪ G.map 1 '' {w | w ∈ p} := by
          intro y hy
          rcases hS hy with hy | ⟨w, hw, hwy⟩
          · exact Or.inl (Or.inr hy)
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact Or.inl (Or.inl (hwy.symm.trans hhead))
            · exact Or.inr ⟨w, hw, (htail w (hp w hw)).symm.trans hwy⟩
        rw [htail x hx]
        exact hGavoid p x q heTail S hST hproper

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.IntrinsicHullAffineExclusion
section
/-!
# The relative interior avoids the opposite affine span

Move an intrinsic-interior point a short distance away from the
distinguished vertex. The convex-join formula then forces that
vertex into the alleged opposite affine span, a contradiction.
This is the positive-coordinate step of Hudson1969, Lemma4.5,
used in Dehn029, section4.
-/

set_option autoImplicit false

open Set

namespace AffineSubspace

/-- When all generators except one lie in an affine subspace,
the intrinsic interior of their convex hull avoids that subspace
if the remaining generator does. See Dehn029, section4. -/
theorem disjoint_intrinsicInterior_convexHull_of_insert
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) {s : Set E} {v : E}
    (hv : v ∈ s) (hsv : s ⊆ insert v (A : Set E)) (hvA : v ∉ A) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ s)) (A : Set E) := by
  apply Set.disjoint_left.mpr
  intro x hx hxA
  have hxC := intrinsicInterior_subset hx
  have hvC := subset_convexHull ℝ s hv
  have hd : x - v ∈ (affineSpan ℝ (convexHull ℝ s)).direction :=
    (affineSpan ℝ _).vsub_mem_direction (subset_affineSpan ℝ _ hxC)
      (subset_affineSpan ℝ _ hvC)
  obtain ⟨r, hr, hz⟩ := Set.exists_pos_smul_add_mem_of_intrinsicInterior hx hd
  have hz' := convexHull_mono hsv hz
  rw [convexHull_insert ⟨x, hxA⟩, A.convex.convexHull_eq] at hz'
  obtain ⟨u, hu, y, hy, hzseg⟩ := mem_convexJoin.mp hz'
  have hu' : u = v := hu
  subst u
  obtain ⟨a, b, ha, _, hab, he⟩ := hzseg
  have heq : (a + r) • (v - x) = (-b) • (y - x) := by
    calc
      (a + r) • (v - x) =
          (a • v + b • y) - (r • (x - v) + x) - b • (y - x) +
            (1 - a - b) • x := by module
      _ = (-b) • (y - x) := by
        rw [he, sub_self, show 1 - a - b = 0 by linarith]
        simp only [zero_sub, zero_smul, add_zero, neg_smul]
  have hdir : (a + r) • (v - x) ∈ A.direction := by
    rw [heq]
    exact A.direction.smul_mem _ (A.vsub_mem_direction hy hxA)
  have hne : a + r ≠ 0 := (add_pos_of_nonneg_of_pos ha hr).ne'
  have hvdir : v - x ∈ A.direction := (A.direction.smul_mem_iff hne).mp hdir
  apply hvA
  simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using
    A.vadd_mem_of_mem_direction hvdir hxA

/-- Excluding one generator from the affine span of all other
source and target generators makes the full source relative
interior disjoint from the target convex hull. See Dehn029,
section4. No independence of the whole union is assumed. -/
theorem disjoint_intrinsicInterior_convexHulls_of_excluded_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set E} {v : E} (hv : v ∈ s)
    (hvA : v ∉ affineSpan ℝ ((s \ {v}) ∪ t)) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ s)) (convexHull ℝ t) := by
  let A := affineSpan ℝ ((s \ {v}) ∪ t)
  have hs : s ⊆ insert v (A : Set E) := by
    intro x hx
    by_cases he : x = v
    · exact Or.inl he
    · exact Or.inr (subset_affineSpan ℝ _ (Or.inl ⟨hx, he⟩))
  have hdis := A.disjoint_intrinsicInterior_convexHull_of_insert hv hs hvA
  apply hdis.mono_right
  exact convexHull_min (fun _ hx => subset_affineSpan ℝ _ (Or.inr hx)) A.convex

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteAffineFacePosition
section
/-!
# The last selected vertex gives the literal face alternative

Every other source image is either an earlier selected image or
an unchanged original vertex. The finite avoidance certificate
therefore applies to their union with the actual target face.
See Hudson1969, Lemma4.5, and Dehn029, section4.
-/

set_option autoImplicit false

open Set

namespace List

/-- Split a finite list at its last member belonging to a given
set, retaining the complete prefix and suffix. See Dehn029,
section4, for the last moved vertex of an actual face. -/
theorem exists_split_last_mem_set {α : Type*} (l : List α) (s : Set α)
    (h : ∃ v ∈ l, v ∈ s) :
    ∃ (p : List α) (v : α) (q : List α),
      l = p ++ v :: q ∧ v ∈ s ∧ ∀ w ∈ q, w ∉ s := by
  classical
  induction l with
  | nil =>
    obtain ⟨v, hv, _⟩ := h
    exact (List.not_mem_nil hv).elim
  | cons a l ih =>
    by_cases ht : ∃ v ∈ l, v ∈ s
    · obtain ⟨p, v, q, he, hv, hq⟩ := ih ht
      exact ⟨a :: p, v, q, by simp only [cons_append, he], hv, hq⟩
    · have ha : a ∈ s := by
        obtain ⟨v, hv, hs⟩ := h
        rcases mem_cons.mp hv with rfl | hv
        · exact hs
        · exact (ht ⟨v, hv, hs⟩).elim
      exact ⟨[], a, l, rfl, ha, fun w hw hs => ht ⟨w, hw, hs⟩⟩

end List

namespace Geometry

/-- The concrete prefix avoidance certificate gives full affine
span or disjoint source relative interior for each actual pair
of finite faces. Target points stay fixed comparison points.
See Dehn029, section4. -/
theorem affine_span_eq_top_or_disjoint_of_ordered_vertex_avoidance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List E) (f : E → E) (T : Set E)
    (havoid : ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
      ∀ S : Finset E, (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} →
        affineSpan ℝ (S : Set E) ≠ ⊤ → f v ∉ affineSpan ℝ (S : Set E))
    (s t : Finset E) (hfree : ∃ v ∈ l, v ∈ s)
    (hfixed : ∀ w ∈ s, w ∉ l → f w ∈ T) (ht : (t : Set E) ⊆ T) :
    affineSpan ℝ (f '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (f '' (s : Set E))))
        (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨p, v, q, he, hv, hq⟩ := l.exists_split_last_mem_set (s : Set E) hfree
  let S : Finset E := (s.erase v).image f ∪ t
  have hSfull : (S : Set E) ⊆ f '' (s : Set E) ∪ (t : Set E) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inl (mem_image_of_mem f (Finset.mem_erase.mp hw).2)
    · exact Or.inr hy
  by_cases htop : affineSpan ℝ (S : Set E) = ⊤
  · left
    apply top_unique
    rw [← htop]
    exact affineSpan_mono ℝ hSfull
  · right
    have hST : (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hwv := Finset.mem_erase.mp hw
        by_cases hwl : w ∈ l
        · have hwp : w ∈ p := by
            rw [he] at hwl
            rcases List.mem_append.mp hwl with hp | hq'
            · exact hp
            · rcases List.mem_cons.mp hq' with hewv | hwq
              · exact (hwv.1 hewv).elim
              · exact (hq w hwq hwv.2).elim
          exact Or.inr ⟨w, hwp, rfl⟩
        · exact Or.inl (hfixed w hwv.2 hwl)
      · exact Or.inl (ht hy)
    have hexcluded := havoid p v q he S hST htop
    apply AffineSubspace.disjoint_intrinsicInterior_convexHulls_of_excluded_vertex
      (mem_image_of_mem f hv)
    intro hmem
    apply hexcluded
    apply affineSpan_mono ℝ ?_ hmem
    rintro y (⟨⟨w, hw, rfl⟩, hne⟩ | hy)
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_erase.mpr ⟨?_, hw⟩, rfl⟩
      intro hewv
      exact hne (congrArg f hewv)
    · exact Finset.mem_union.mpr (Or.inr hy)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ProtectedFiniteComplexPosition
section
/-!
# Actual protected general position for finitely many complexes

The selected vertices are precisely those of the source outside
its full protected subcomplex. All original and target vertices
enter the finite avoidance set. Each actual face pair then has
the literal full-span or disjoint-relative-interior alternative.
See Hudson1969, Lemma4.5, and Dehn029, sections3--4.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

/-- Construct an arbitrarily small actual ambient motion putting
every unprotected source face in general position with every
face of a finite family of target complexes. The whole protected
carrier and ambient frontier stay fixed. Targets remain their
original geometric carriers. See Dehn029, sections3--4. -/
theorem exists_protected_finite_complex_position
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q K K₀ : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (hfront : frontier J.space ⊆ Q.space) (hKJ : K ≤ J)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces)
    (hprotected : K₀.space ⊆ Q.space)
    (hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : PLCarrierMotion J.space Q.space ε,
      J.AffineOnFaces (H.map 1) ∧
      (∀ t x, x ∈ K₀.space → H.map t x = x) ∧
      ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
        affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
            (convexHull ℝ (t : Set E)) := by
  classical
  have hK : K.faces.Finite := hJ.subset hKJ
  let V : Set E := K.vertices \ K₀.vertices
  have hV : V.Finite := (K.finite_vertices_of_finite_faces hK).sdiff
  let l : List E := hV.toFinset.toList
  have hmem (v : E) : v ∈ l ↔ v ∈ V := by
    simp only [l, Finset.mem_toList, hV.mem_toFinset]
  have hvertices (v : E) (hv : v ∈ l) : v ∈ J.vertices :=
    hKJ ((hmem v).mp hv).1
  have hfree' (v : E) (hv : v ∈ l) : v ∉ Q.vertices := by
    have h := (hmem v).mp hv
    exact hfree v h.1 h.2
  let T : Set E := J.vertices ∪ ⋃ i, (L i).vertices
  have hT : T.Finite := (J.finite_vertices_of_finite_faces hJ).union
    (Set.finite_iUnion fun i => (L i).finite_vertices_of_finite_faces (hL i))
  obtain ⟨H, hHaff, hHfixed, hHavoid⟩ :=
    exists_finite_protected_vertex_motion J Q hJ hcv hQJ hfront l
      hV.toFinset.nodup_toList hvertices hfree' T hT hε
  refine ⟨H, hHaff, fun t x hx => H.fixed_protected t x (hprotected hx), ?_⟩
  intro i s hs hs₀ t ht
  have hfaceVertex (w : E) (hw : w ∈ s) : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have hexists : ∃ v ∈ s, v ∉ K₀.vertices := by
    by_contra h
    push Not at h
    exact hs₀ (hfull s hs h)
  have hselected : ∃ v ∈ l, v ∈ s := by
    obtain ⟨v, hv, hv₀⟩ := hexists
    exact ⟨v, (hmem v).mpr ⟨hfaceVertex v hv, hv₀⟩, hv⟩
  apply affine_span_eq_top_or_disjoint_of_ordered_vertex_avoidance l
    (H.map 1) T hHavoid s t hselected
  · intro w hw hwl
    have hwJ : w ∈ J.vertices := hKJ (hfaceVertex w hw)
    rw [hHfixed 1 w hwJ hwl]
    exact Or.inl hwJ
  · intro w hw
    exact Or.inr (mem_iUnion.mpr ⟨i, (L i).down_closed ht
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineRelativeParameterAvoidance
section
/-!
# Actual parameter avoidance inside an affine subspace

Pull the forbidden affine subspaces back along the actual translation
of the direction space. This keeps the chosen direction tangent to
the given affine subspace, including its zero-dimensional case.
See Hudson1969, Lemma4.5, pp.96--97, and Dehn030, section2.
-/

set_option autoImplicit false

open Set

namespace AffineSubspace

/-- A finite family that does not contain the actual affine subspace
admits one direction in its direction space and arbitrarily small
positive parameters avoiding every forbidden member. The pullback
family and all parameters are constructed. See Dehn030, section2. -/
theorem exists_relative_direction_parameters
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (A : AffineSubspace ℝ E) {v : E} (hv : v ∈ A)
    (B : ι → AffineSubspace ℝ E) (hB : ∀ i, ¬A ≤ B i) :
    ∃ u : A.direction, ∀ {ε : ℝ}, 0 < ε →
      ∃ a : ℝ, a ∈ Ioo 0 ε ∧ ∀ i, v + a • (u : E) ∉ B i := by
  let av : A.direction →ᵃ[ℝ] E :=
    AffineMap.const ℝ A.direction v + A.direction.subtype.toAffineMap
  let C : ι → AffineSubspace ℝ A.direction := fun i => (B i).comap av
  have hC : ∀ i, C i ≠ ⊤ := by
    intro i hi
    apply hB i
    intro x hx
    let q : A.direction := ⟨x - v, vsub_mem_direction hx hv⟩
    have hq : q ∈ C i := by
      rw [hi]
      trivial
    have hmem : av q ∈ B i := (mem_comap.mp hq)
    have heq : av q = x := by
      change v + (x - v) = x
      abel
    exact heq ▸ hmem
  obtain ⟨u, hu⟩ := exists_avoiding_directions C hC
  refine ⟨u, ?_⟩
  intro ε hε
  obtain ⟨a, ha, havoid⟩ := exists_pos_small_line_avoiding C (0 : A.direction) u hu hε
  refine ⟨a, ha, ?_⟩
  intro i hi
  apply havoid i
  change av ((0 : A.direction) + a • u) ∈ B i
  change v + (((0 : A.direction) + a • u : A.direction) : E) ∈ B i
  simpa only [zero_add, Submodule.coe_smul] using hi

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineLevelVertexMotion
section
/-!
# One actual vertex move preserving an affine level

The displacement is tangent to a prescribed affine subspace at every
point and time. The forbidden family is pulled back to that affine
subspace before choosing the actual parameter. See Dehn030, sections
2--3.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.SimplicialComplex

/-- Move one vertex inside a prescribed affine subspace while avoiding
finite forbidden affine subspaces. Every displacement is in the
subspace direction, and the usual protected-carrier and finite-PL
fields are retained. See Dehn030, section2. -/
theorem exists_small_affine_level_vertex_motion
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (hfront : frontier J.space ⊆ Q.space)
    {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices)
    (A : AffineSubspace ℝ E) (hvA : v ∈ A)
    (B : ι → AffineSubspace ℝ E) (hB : ∀ i, ¬A ≤ B i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : I → E ≃ₜ E,
      Continuous (fun p : I × E => H p.1 p.2) ∧
      Continuous (fun p : I × E => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, x ∉ interior J.space → H t x = x) ∧
      (∀ t x, x ∈ Q.space → H t x = x) ∧
      (∀ t w, w ∈ J.vertices → w ≠ v → H t w = w) ∧
      (∀ t, H t '' J.space = J.space ∧
        ∃ e : J.space ≃ₜ J.space, e.IsFinitePL ∧
          ∀ x : J.space, (e x : E) = H t x) ∧
      (∀ t x, dist (H t x) x < ε) ∧
      (∀ t x, H t x - x ∈ A.direction) ∧
      (∀ i, H 1 v ∉ B i) ∧ ∀ t, J.AffineOnFaces (H t) := by
  obtain ⟨u, hu⟩ := A.exists_relative_direction_parameters hvA B hB
  obtain ⟨g, hg, hgv, hgw, hgb, hgQ⟩ :=
    J.exists_protected_vertex_height Q hQJ hv hvQ
  let f : E → E := fun x => g x • (u : E)
  have hf : J.AffineOnFaces f :=
    hg.postcomp ((ContinuousLinearMap.id ℝ ℝ).smulRight (u : E)).toContinuousAffineMap
  have hfzero : ∀ x ∈ frontier J.space, f x = 0 := by
    intro x hx
    change g x • (u : E) = 0
    rw [hgQ (hfront hx)]
    simp
  obtain ⟨δ, hδ, G, hGcont, hGinv, hGformula, hGrest⟩ :=
    (hf.finitePiecewiseAffineOn hJ).exists_small_supported_isotopy hcv hfzero
  have hbound : 0 < min δ (ε / (‖(u : E)‖ + 1)) :=
    lt_min hδ (div_pos hε (by positivity))
  obtain ⟨a, ha, havoid⟩ := hu hbound
  have haδ : a ≤ δ := ha.2.le.trans (min_le_left _ _)
  have hanorm : a * ‖(u : E)‖ < ε := by
    have hsmall := ha.2.trans_le (min_le_right δ (ε / (‖(u : E)‖ + 1)))
    have hmul : a * (‖(u : E)‖ + 1) < ε :=
      (lt_div_iff₀ (by positivity)).mp hsmall
    nlinarith [ha.1]
  have htime (t : I) : 0 ≤ (t : ℝ) * a ∧ (t : ℝ) * a ≤ a := by
    constructor
    · exact mul_nonneg t.property.1 ha.1.le
    · nlinarith [t.property.2, ha.1]
  let θ : I → Icc (-δ) δ := fun t =>
    ⟨(t : ℝ) * a, ⟨(neg_nonpos.mpr hδ.le).trans (htime t).1,
      (htime t).2.trans haδ⟩⟩
  have hθ : Continuous θ :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  let H : I → E ≃ₜ E := fun t => G (θ t)
  have hformula (t : I) (x : E) (hx : x ∈ J.space) :
      H t x = x + ((t : ℝ) * a) • f x := by
    simpa only [H, θ, f, indicator_of_mem hx] using hGformula (θ t) x
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hGcont.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · exact hGinv.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · intro x
    change G (θ 0) x = x
    rw [hGformula]
    change x + ((0 : ℝ) * a) • J.space.indicator f x = x
    simp only [zero_mul, zero_smul, add_zero]
  · intro t x hx
    exact (hGrest (θ t)).1 x hx
  · intro t x hx
    rw [hformula t x (space_subset_of_le hQJ hx)]
    change x + ((t : ℝ) * a) • (g x • (u : E)) = x
    rw [hgQ hx]
    simp
  · intro t w hw hwv
    rw [hformula t w (J.vertices_subset_space hw)]
    change w + ((t : ℝ) * a) • (g w • (u : E)) = w
    rw [hgw w hw hwv]
    simp
  · intro t
    exact (hGrest (θ t)).2
  · intro t x
    by_cases hx : x ∈ J.space
    · have hfnorm : ‖f x‖ ≤ ‖(u : E)‖ := by
        change ‖g x • (u : E)‖ ≤ ‖(u : E)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgb hx).1]
        nlinarith [(hgb hx).2, norm_nonneg (u : E)]
      rw [hformula t x hx, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (htime t).1]
      have hmul : ((t : ℝ) * a) * ‖f x‖ ≤ a * ‖(u : E)‖ := by
        calc
          ((t : ℝ) * a) * ‖f x‖ ≤ ((t : ℝ) * a) * ‖(u : E)‖ :=
            mul_le_mul_of_nonneg_left hfnorm (htime t).1
          _ ≤ a * ‖(u : E)‖ := by
            exact mul_le_mul_of_nonneg_right (htime t).2 (norm_nonneg (u : E))
      exact hmul.trans_lt hanorm
    · have hfix : H t x = x :=
        (hGrest (θ t)).1 x (fun hi => hx (interior_subset hi))
      rw [hfix, dist_self]
      exact hε
  · intro t x
    by_cases hx : x ∈ J.space
    · rw [hformula t x hx, add_sub_cancel_left]
      exact A.direction.smul_mem _ (A.direction.smul_mem _ u.property)
    · have hfix : H t x = x :=
        (hGrest (θ t)).1 x (fun hi => hx (interior_subset hi))
      rw [hfix, sub_self]
      exact A.direction.zero_mem
  · intro i
    have hval : H 1 v = v + a • (u : E) := by
      simpa only [Set.Icc.coe_one, one_mul, one_smul, f, hgv] using
        hformula 1 v (J.vertices_subset_space hv)
    rw [hval]
    exact havoid i
  · intro t s hs
    obtain ⟨b, hb⟩ := hf s hs
    refine ⟨ContinuousAffineMap.id ℝ E + ((t : ℝ) * a) • b, ?_⟩
    intro x hx
    change H t x = x + ((t : ℝ) * a) • b x
    rw [hformula t x (J.convexHull_subset_space hs hx), hb hx]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.FiniteAffineLevelVertexMotion
section
/-!
# Actual finite vertex motion inside an affine level

The checked finite selection induction is repeated with every
displacement constrained to one affine direction space. Endpoint
images remain in the affine level, so all relative span tests are
performed inside that level. See Dehn030, sections3--4.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

/-- Move a finite ordered list of vertices in an affine level while
avoiding every proper affine span relative to that level. The
protected carrier, full frontier, finite-PL endpoint and uniform
smallness fields are retained from the actual finite motion. -/
theorem exists_finite_affine_level_vertex_motion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (hfront : frontier J.space ⊆ Q.space)
    (A : AffineSubspace ℝ E)
    (l : List E) (hl : l.Nodup)
    (hvertices : ∀ v ∈ l, v ∈ J.vertices)
    (hverticesA : ∀ v ∈ l, v ∈ A)
    (hfree : ∀ v ∈ l, v ∉ Q.vertices)
    (T : Set E) (hT : T.Finite) (hTA : T ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : PLCarrierMotion J.space Q.space ε,
      J.AffineOnFaces (H.map 1) ∧
      (∀ t w, w ∈ J.vertices → w ∉ l → H.map t w = w) ∧
      (∀ t x, H.map t x - x ∈ A.direction) ∧
      ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
        ∀ S : Finset E,
          (S : Set E) ⊆ T ∪ H.map 1 '' {w | w ∈ p} →
          ¬A ≤ affineSpan ℝ (S : Set E) →
          H.map 1 v ∉ affineSpan ℝ (S : Set E) := by
  classical
  induction l generalizing J T ε with
  | nil =>
    refine ⟨PLCarrierMotion.refl J hJ Q.space hε, ?_, ?_, ?_, ?_⟩
    · exact J.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)
    · intro t w _ _
      rfl
    · intro t x
      change x - x ∈ A.direction
      rw [sub_self]
      exact A.direction.zero_mem
    · intro p v q hp
      have hn := congrArg List.length hp
      simp only [List.length_nil, List.length_append, List.length_cons] at hn
      omega
  | cons v l ih =>
    have hnodup := List.nodup_cons.mp hl
    have hv : v ∈ J.vertices := hvertices v (List.mem_cons_self ..)
    have hvA : v ∈ A := hverticesA v (List.mem_cons_self ..)
    have hvQ : v ∉ Q.vertices := hfree v (List.mem_cons_self ..)
    have hhalf : 0 < ε / 2 := half_pos hε
    let B : Finset (Finset E) := hT.toFinset.powerset.filter
      (fun S => ¬A ≤ affineSpan ℝ (S : Set E))
    let Af : B → AffineSubspace ℝ E :=
      fun S => affineSpan ℝ (S.val : Set E)
    have hAf : ∀ i, ¬A ≤ Af i := fun i =>
      (Finset.mem_filter.mp i.property).2
    obtain ⟨F, hFcont, hFinv, hFzero, hFout, hFQ, hFother,
      hFC, hFsmall, hFdir, hFavoid, hFaff⟩ :=
      exists_small_affine_level_vertex_motion J Q hJ hcv hQJ hfront hv hvQ A hvA Af hAf hhalf
    have hfirstAvoid (S : Finset E) (hST : (S : Set E) ⊆ T)
        (hproper : ¬A ≤ affineSpan ℝ (S : Set E)) :
        F 1 v ∉ affineSpan ℝ (S : Set E) := by
      have hSB : S ∈ B := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hproper⟩
        intro x hx
        exact hT.mem_toFinset.mpr (hST hx)
      exact hFavoid ⟨S, hSB⟩
    have htailFix (t : I) (w : E) (hw : w ∈ l) : F t w = w := by
      apply hFother t w (hvertices w (List.mem_cons_of_mem _ hw))
      intro he
      exact hnodup.1 (he ▸ hw)
    have hFlevel (t : I) (x : E) (hx : x ∈ A) : F t x ∈ A := by
      have hd := hFdir t x
      have hm := A.vadd_mem_of_mem_direction hd hx
      simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using hm
    have hinj : InjOn (F 1) J.space := (F 1).injective.injOn
    let J' := (hFaff 1).embeddedImage hinj
    have hJ' : J'.faces.Finite := (hFaff 1).embeddedImage_finite hinj hJ
    have hspace : J'.space = J.space :=
      ((hFaff 1).embeddedImage_space hinj).trans (hFC 1).1
    have hQJ' : Q ≤ J' :=
      (hFaff 1).protected_le_embeddedImage hinj hQJ (hFQ 1)
    have hcv' : Convex ℝ J'.space := hspace.symm ▸ hcv
    have hfront' : frontier J'.space ⊆ Q.space := hspace.symm ▸ hfront
    have hvertices' (w : E) (hw : w ∈ l) : w ∈ J'.vertices := by
      rw [(hFaff 1).embeddedImage_vertices hinj]
      exact ⟨w, hvertices w (List.mem_cons_of_mem _ hw), htailFix 1 w hw⟩
    have hverticesA' (w : E) (hw : w ∈ l) : w ∈ A :=
      hverticesA w (List.mem_cons_of_mem _ hw)
    have hfree' (w : E) (hw : w ∈ l) : w ∉ Q.vertices :=
      hfree w (List.mem_cons_of_mem _ hw)
    have hTA' : insert (F 1 v) T ⊆ A := by
      intro x hx
      rcases hx with rfl | hx
      · exact hFlevel 1 v hvA
      · exact hTA hx
    obtain ⟨G, hGaff, hGother, hGdir, hGavoid⟩ := ih J' hJ' hcv' hQJ' hfront'
      hnodup.2 hvertices' hverticesA' hfree' (insert (F 1 v) T) (hT.insert _)
        hTA' hhalf
    have hnewVertex : F 1 v ∈ J'.vertices := by
      rw [(hFaff 1).embeddedImage_vertices hinj]
      exact mem_image_of_mem _ hv
    have hnewNotTail : F 1 v ∉ l := by
      intro hm
      have he : v = F 1 v := (F 1).injective (htailFix 1 (F 1 v) hm).symm
      exact hnodup.1 (he.symm ▸ hm)
    have hhead : G.map 1 (F 1 v) = F 1 v :=
      hGother 1 (F 1 v) hnewVertex hnewNotTail
    let F₀ : PLCarrierMotion J.space Q.space (ε / 2) :=
      { map := F
        continuous_map := hFcont
        continuous_symm := hFinv
        zero := hFzero
        outside := hFout
        fixed_protected := hFQ
        carrier := fun t => (hFC t).1
        finitePL := fun t => (hFC t).2
        small := hFsmall }
    let G₀ : PLCarrierMotion J.space Q.space (ε / 2) :=
      { map := G.map
        continuous_map := G.continuous_map
        continuous_symm := G.continuous_symm
        zero := G.zero
        outside := by simpa only [hspace] using G.outside
        fixed_protected := G.fixed_protected
        carrier := by simpa only [hspace] using G.carrier
        finitePL := by
          rw [← hspace]
          exact G.finitePL
        small := G.small }
    rw [show ε = ε / 2 + ε / 2 by ring]
    refine ⟨F₀.trans G₀, ?_, ?_, ?_, ?_⟩
    · exact (hFaff 1).comp_on_embeddedImage hinj hGaff
    · intro t w hw hwl
      have hwv : w ≠ v := by
        intro he
        exact hwl (List.mem_cons.mpr (Or.inl he))
      have hwtail : w ∉ l := fun hm => hwl (List.mem_cons_of_mem _ hm)
      have hw' : w ∈ J'.vertices := by
        rw [(hFaff 1).embeddedImage_vertices hinj]
        exact ⟨w, hw, hFother 1 w hw hwv⟩
      change G.map t (F t w) = w
      rw [hFother t w hw hwv, hGother t w hw' hwtail]
    · intro t x
      have hfx := hFdir t x
      have hgx := hGdir t (F t x)
      change G.map t (F t x) - x ∈ A.direction
      rw [show G.map t (F t x) - x =
        (G.map t (F t x) - F t x) + (F t x - x) by abel]
      exact A.direction.add_mem hgx hfx
    · intro p x q he S hS hproper
      change (S : Set E) ⊆ T ∪ (G.map 1 ∘ F 1) '' {w | w ∈ p} at hS
      change G.map 1 (F 1 x) ∉ affineSpan ℝ (S : Set E)
      cases p with
      | nil =>
        have hx : v = x := (List.cons.inj he).1
        have hST : (S : Set E) ⊆ T := by
          simpa only [List.not_mem_nil, ofPred_false, image_empty, union_empty] using hS
        rw [← hx, hhead]
        exact hfirstAvoid S hST hproper
      | cons u p =>
        have he' : v = u ∧ l = p ++ x :: q := List.cons.inj he
        obtain ⟨rfl, heTail⟩ := he'
        have hp (w : E) (hw : w ∈ p) : w ∈ l := by
          rw [heTail]
          exact List.mem_append_left _ hw
        have hx : x ∈ l := by simp [heTail]
        have hST : (S : Set E) ⊆ insert (F 1 v) T ∪ G.map 1 '' {w | w ∈ p} := by
          intro y hy
          rcases hS hy with hy | ⟨w, hw, hwy⟩
          · exact Or.inl (Or.inr hy)
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact Or.inl (Or.inl (hwy.symm.trans hhead))
            · exact Or.inr ⟨w, hw,
                (congrArg (G.map 1) (htailFix 1 w (hp w hw))).symm.trans hwy⟩
        have hres := hGavoid p x q heTail S hST hproper
        change G.map 1 (F 1 x) ∉ affineSpan ℝ (S : Set E)
        rw [htailFix 1 x hx]
        exact hres

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.AffineLevelFacePosition
section
/-!
# Actual face alternatives inside an affine level

The last selected vertex argument is reused with an affine plane in
place of the ambient space. Every source and target vertex is required
to lie in that plane, so the alternative is relative to its actual
affine span. See Dehn030, section4.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- The finite ordered avoidance certificate yields the full-span or
relative-interior alternative when all source and target vertices lie
in one affine subspace. See Dehn030, section4. -/
theorem affine_level_span_eq_or_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) (l : List E) (f : E → E) (T : Set E)
    (havoid : ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
      ∀ S : Finset E, (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} →
        ¬A ≤ affineSpan ℝ (S : Set E) → f v ∉ affineSpan ℝ (S : Set E))
    (s t : Finset E) (hfree : ∃ v ∈ l, v ∈ s)
    (hfixed : ∀ w ∈ s, w ∉ l → f w ∈ T)
    (ht : (t : Set E) ⊆ T)
    (hsA : ∀ w ∈ s, f w ∈ A) (htA : ∀ w ∈ t, w ∈ A) :
    affineSpan ℝ (f '' (s : Set E) ∪ (t : Set E)) = A ∨
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (f '' (s : Set E))))
        (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨p, v, q, he, hv, hq⟩ := l.exists_split_last_mem_set (s : Set E) hfree
  let S : Finset E := (s.erase v).image f ∪ t
  have hSfull : (S : Set E) ⊆ f '' (s : Set E) ∪ (t : Set E) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inl (mem_image_of_mem f (Finset.mem_erase.mp hw).2)
    · exact Or.inr hy
  by_cases htop : A ≤ affineSpan ℝ (S : Set E)
  · left
    apply le_antisymm
    · apply affineSpan_le.mpr
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩ | hz
      · exact hsA z hz
      · exact htA y hz
    · exact htop.trans (affineSpan_mono ℝ hSfull)
  · right
    have hST : (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hwv := Finset.mem_erase.mp hw
        by_cases hwl : w ∈ l
        · have hwp : w ∈ p := by
            rw [he] at hwl
            rcases List.mem_append.mp hwl with hp | hq'
            · exact hp
            · rcases List.mem_cons.mp hq' with hewv | hwq
              · exact (hwv.1 hewv).elim
              · exact (hq w hwq hwv.2).elim
          exact Or.inr ⟨w, hwp, rfl⟩
        · exact Or.inl (hfixed w hwv.2 hwl)
      · exact Or.inl (ht hy)
    have hexcluded := havoid p v q he S hST htop
    apply AffineSubspace.disjoint_intrinsicInterior_convexHulls_of_excluded_vertex
      (mem_image_of_mem f hv)
    intro hmem
    apply hexcluded
    apply affineSpan_mono ℝ ?_ hmem
    rintro y (⟨⟨w, hw, rfl⟩, hne⟩ | hy)
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_erase.mpr ⟨?_, hw⟩, rfl⟩
      intro hewv
      exact hne (congrArg f hewv)
    · exact Finset.mem_union.mpr (Or.inr hy)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineLevelComplexPosition
section
/-!
# Actual protected face position within an affine level

The selected vertices and all fixed comparison vertices lie in the
prescribed affine subspace. The ambient carrier may extend beyond it.
The constructed ambient motion retains the entire protected carrier
and every affine level parallel to the subspace. See Dehn030, section4.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

/-- Construct an actual small protected motion for finite complexes
whose carriers lie in one affine subspace. Each displacement is tangent
to that subspace, and every unprotected source face satisfies the
relative full-span or disjoint-interior alternative against every
original target face. See Dehn030, section4. -/
theorem exists_protected_affine_level_complex_position
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q K K₀ : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (hfront : frontier J.space ⊆ Q.space) (hKJ : K ≤ J)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces)
    (hprotected : K₀.space ⊆ Q.space)
    (hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices)
    (A : AffineSubspace ℝ E) (hKA : K.space ⊆ A)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    (hLA : ∀ i, (L i).space ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : PLCarrierMotion J.space Q.space ε,
      J.AffineOnFaces (H.map 1) ∧
      (∀ t x, x ∈ K₀.space → H.map t x = x) ∧
      (∀ t x, H.map t x - x ∈ A.direction) ∧
      ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
        affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = A ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
            (convexHull ℝ (t : Set E)) := by
  classical
  have hK : K.faces.Finite := hJ.subset hKJ
  let V : Set E := K.vertices \ K₀.vertices
  have hV : V.Finite := (K.finite_vertices_of_finite_faces hK).sdiff
  let l : List E := hV.toFinset.toList
  have hmem (v : E) : v ∈ l ↔ v ∈ V := by
    simp only [l, Finset.mem_toList, hV.mem_toFinset]
  have hvertices (v : E) (hv : v ∈ l) : v ∈ J.vertices :=
    hKJ ((hmem v).mp hv).1
  have hverticesA (v : E) (hv : v ∈ l) : v ∈ A :=
    hKA (K.vertices_subset_space ((hmem v).mp hv).1)
  have hfree' (v : E) (hv : v ∈ l) : v ∉ Q.vertices := by
    have h := (hmem v).mp hv
    exact hfree v h.1 h.2
  let T : Set E := K.vertices ∪ ⋃ i, (L i).vertices
  have hT : T.Finite := (K.finite_vertices_of_finite_faces hK).union
    (Set.finite_iUnion fun i => (L i).finite_vertices_of_finite_faces (hL i))
  have hTA : T ⊆ A := by
    intro x hx
    rcases hx with hx | hx
    · exact hKA (K.vertices_subset_space hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hLA i ((L i).vertices_subset_space hi)
  obtain ⟨H, hHaff, hHfixed, hHdir, hHavoid⟩ :=
    exists_finite_affine_level_vertex_motion J Q hJ hcv hQJ hfront A l
      hV.toFinset.nodup_toList hvertices hverticesA hfree' T hT hTA hε
  have hHlevel (x : E) (hx : x ∈ A) : H.map 1 x ∈ A := by
    simpa only [vadd_eq_add, sub_add_cancel] using
      A.vadd_mem_of_mem_direction (hHdir 1 x) hx
  refine ⟨H, hHaff, fun t x hx => H.fixed_protected t x (hprotected hx), hHdir, ?_⟩
  intro i s hs hs₀ t ht
  have hfaceVertex (w : E) (hw : w ∈ s) : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have htargetVertex (w : E) (hw : w ∈ t) : w ∈ (L i).vertices :=
    (L i).down_closed ht (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have hexists : ∃ v ∈ s, v ∉ K₀.vertices := by
    by_contra h
    push Not at h
    exact hs₀ (hfull s hs h)
  have hselected : ∃ v ∈ l, v ∈ s := by
    obtain ⟨v, hv, hv₀⟩ := hexists
    exact ⟨v, (hmem v).mpr ⟨hfaceVertex v hv, hv₀⟩, hv⟩
  apply affine_level_span_eq_or_disjoint A l (H.map 1) T hHavoid s t hselected
  · intro w hw hwl
    rw [hHfixed 1 w (hKJ (hfaceVertex w hw)) hwl]
    exact Or.inl (hfaceVertex w hw)
  · intro w hw
    exact Or.inr (mem_iUnion.mpr ⟨i, htargetVertex w hw⟩)
  · intro w hw
    exact hHlevel w (hKA (K.vertices_subset_space (hfaceVertex w hw)))
  · intro w hw
    exact hLA i ((L i).vertices_subset_space (htargetVertex w hw))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineLevelComplex
section
/-!
# Exact finite triangulations of arbitrary affine levels

Impose the two opposite weak halfspace inequalities. This
allows exceptional, empty and constant levels, with no claimed
dimension decrease. See Hudson 1969, pp. 12--14 and M76
derivation 167.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every affine level of a finite polyhedron has an exact
finite triangulation, including constant and exceptional levels.
See Hudson pp. 12--14 and M76 derivation 167. -/
theorem exists_finite_affineLevel_complex (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (c : ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | A x = c} := by
  classical
  let B := A - AffineMap.const ℝ E c
  obtain ⟨L, hL, hspace⟩ := K.exists_finite_triangulation_inter_halfspaces hK {B, -B}
  have hlevel : {x : E | ∀ C ∈ ({B, -B} : Finset (E →ᵃ[ℝ] ℝ)), C x ≤ 0} =
      {x | A x = c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, mem_ofPred_eq]
    change (A x - c ≤ 0 ∧ -(A x - c) ≤ 0) ↔ A x = c
    constructor
    · rintro ⟨h₁, h₂⟩
      linarith
    · intro h
      constructor <;> linarith
  exact ⟨L, hL, hspace.trans (congrArg (K.space ∩ ·) hlevel)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgery
section
/-!
# Concrete geometric preparation for double-arc surgery

The protected branch refinement and its finite height margin are chosen
before the motion size. The actual vertex-motion producer then preserves
all old nonzero signs and removes every free zero vertex. The whole plane
comparison complex and the actual moved source complex are constructed.
The affine-level version retains the whole moving branch and protected
collar while preserving the region height at every ambient point. These
are the concrete motions in Dehn039, sections 3--5. Protected-link and
boundary crossing charts, the marked tube and surgery remain later parts
of the original-input producer; no ordinary crossing or count is inferred
here.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace PoincareMT.M76.Dehn

private theorem exists_finite_nonzero_height_margin {E : Type*}
    (V : Set E) (hV : V.Finite) (height : E → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V, height v ≠ 0 → δ ≤ |height v| := by
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨1, by norm_num, fun _ hv => hv.elim⟩
  | @insert a V _ha _hV ih =>
    obtain ⟨δ, hδ, hbound⟩ := ih
    by_cases hzero : height a = 0
    · refine ⟨δ, hδ, ?_⟩
      intro v hv hvzero
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact (hvzero hzero).elim
      · exact hbound v hv hvzero
    · refine ⟨min δ |height a|, lt_min hδ (abs_pos.mpr hzero), ?_⟩
      intro v hv hvzero
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound v hv hvzero)

private theorem height_signs_of_small_displacement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : (‖ell‖ + 1) * ε < δ / 2)
    {x y : E} (hxy : dist y x < ε) (hbound : δ ≤ |ell x|) :
    |ell y - ell x| < |ell x| / 2 ∧
      (0 < ell y ↔ 0 < ell x) ∧ (ell y < 0 ↔ ell x < 0) := by
  have hnorm := ell.dist_le_opNorm y x
  have hdist : |ell y - ell x| ≤ ‖ell‖ * dist y x := by
    simpa only [Real.dist_eq] using hnorm
  have hmul : ‖ell‖ * dist y x ≤ (‖ell‖ + 1) * dist y x :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hsmall : |ell y - ell x| < δ / 2 :=
    (hdist.trans hmul).trans_lt
      ((mul_lt_mul_of_pos_left hxy (by positivity)).trans hε)
  have hhalf : |ell y - ell x| < |ell x| / 2 :=
    hsmall.trans_le (by linarith)
  have hxzero : ell x ≠ 0 := by
    intro hx
    rw [hx, abs_zero] at hbound
    linarith
  refine ⟨hhalf, ?_⟩
  have habs := abs_lt.mp hhalf
  rcases lt_or_gt_of_ne hxzero with hx | hx
  · rw [abs_of_neg hx] at habs
    have hy : ell y < 0 := by linarith
    exact ⟨iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hx.le),
      iff_of_true hy hx⟩
  · rw [abs_of_pos hx] at habs
    have hy : 0 < ell y := by linarith
    exact ⟨iff_of_true hy hx,
      iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hx.le)⟩

private theorem nonzero_of_plane_face_position
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0)
    (L : SimplicialComplex ℝ E) {f : E → E} {v : E}
    (hL : L.space ⊆ {x | ell x = 0})
    (hmem : ell (f v) = 0 → f v ∈ L.space)
    (hposition : ∀ t ∈ L.faces,
      affineSpan ℝ (f '' ({v} : Set E) ∪ (t : Set E)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (f '' ({v} : Set E))))
          (convexHull ℝ (t : Set E))) : ell (f v) ≠ 0 := by
  intro hzero
  obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.mp (hmem hzero)
  rcases hposition t ht with hspan | hdisjoint
  · let A : AffineSubspace ℝ E := ell.toLinearMap.ker.toAffineSubspace
    have hle : affineSpan ℝ (f '' ({v} : Set E) ∪ (t : Set E)) ≤ A := by
      apply affineSpan_le.mpr
      intro x hx
      change ell x = 0
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · rw [mem_singleton_iff.mp hw]
        exact hzero
      · exact hL (L.subset_space ht hx)
    rw [hspan] at hle
    apply hell
    ext x
    exact hle (show x ∈ (⊤ : AffineSubspace ℝ E) from mem_univ x)
  · have hv : f v ∈ intrinsicInterior ℝ (convexHull ℝ (f '' ({v} : Set E))) := by
      simp only [image_singleton, convexHull_singleton, intrinsicInterior_singleton,
        mem_singleton_iff]
    exact Set.disjoint_left.mp hdisjoint hv hvt

/-- Construct the actual interior branch motion with its affine
refinement and positive height margin fixed before every requested
motion size. Exactly the old protected zero vertices survive. The
actual embedded image retains the entire protected subcomplex.
See Dehn039, sections 3--4; this does not assert ordinary crossings. -/
theorem exists_protected_branch_repair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (hP₀P : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (hfront : P.space ∩ frontier J.space ⊆ P₀.space)
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0) :
    ∃ R K K₀ L : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {x | ell x = 0} ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ R.vertices, ell v ≠ 0 → δ ≤ |ell v|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space P₀.space ε,
          R.AffineOnFaces (H.map 1) ∧
          (∀ v ∈ R.vertices, ell v ≠ 0 → ∀ t,
            |ell (H.map t v) - ell v| < |ell v| / 2 ∧
              (0 < ell (H.map t v) ↔ 0 < ell v) ∧
              (ell (H.map t v) < 0 ↔ ell v < 0)) ∧
          (∀ v ∈ K.vertices,
            ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0) ∧
          (∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
            s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0) ∧
          (∃ A : SimplicialComplex ℝ E, A.faces.Finite ∧
            A.space = H.map 1 '' P.space ∧ K₀ ≤ A) ∧
          ∀ s ∈ K.faces, s ∉ K₀.faces → ∀ t ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
                (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀, hK₀s,
    hfull, hQ, hQs, hfree⟩ :=
    J.exists_protected_carrier_refinement P P₀ hJ hP hP₀ hcv hP₀P hPJ hfront
  obtain ⟨L, hL, hLs⟩ :=
    J.exists_finite_affineLevel_complex hJ ell.toLinearMap.toAffineMap 0
  obtain ⟨δ, hδ, hmargin⟩ :=
    exists_finite_nonzero_height_margin R.vertices
      (R.finite_vertices_of_finite_faces hR) ell
  refine ⟨R, K, K₀, L, hR, hRJ, hK, hKs, hK₀, hK₀s, hfull,
    hL, hLs, δ, hδ, hmargin, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hηbound⟩ := exists_pos_mul_lt (half_pos hδ) (‖ell‖ + 1)
  let ζ := min ε η
  have hζ : 0 < ζ := lt_min hε hη
  have hζbound : (‖ell‖ + 1) * ζ < δ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right ε η) (by positivity)).trans_lt hηbound
  have hRs : R.space = J.space := hRJ.space_eq
  have hRcv : Convex ℝ R.space := hRs.symm ▸ hcv
  have hRQfront : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have hK₀Q : K₀.space ⊆ Q.space := by
    rw [hK₀s, hQs]
    exact subset_union_left
  obtain ⟨H, hHaff, hHfixed, hHfaces⟩ :=
    SimplicialComplex.exists_protected_finite_complex_position R Q K K₀ hR hRcv
      hQ hRQfront hK hfull hK₀Q hfree (fun _ : Unit => L) (fun _ => hL) hζ
  let F : PLCarrierMotion J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      fixed_protected := fun t x hx => hHfixed t x (hK₀s.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      finitePL := by
        rw [← hRs]
        exact H.finitePL
      small := fun t x => (H.small t x).trans_le (min_le_left ε η) }
  have hsigns (v : E) (hv : v ∈ R.vertices) (hvzero : ell v ≠ 0) (t : I) :
      |ell (H.map t v) - ell v| < |ell v| / 2 ∧
        (0 < ell (H.map t v) ↔ 0 < ell v) ∧
        (ell (H.map t v) < 0 ↔ ell v < 0) :=
    height_signs_of_small_displacement ell hδ hζbound (H.small t v)
      (hmargin v hv hvzero)
  have havoid (v : E) (hv : v ∈ K.vertices) (hv₀ : v ∉ K₀.vertices) :
      ell (H.map 1 v) ≠ 0 := by
    apply nonzero_of_plane_face_position ell hell L
    · intro x hx
      exact (hLs.subset hx).2
    · intro hx
      apply hLs.symm.subset
      refine ⟨?_, hx⟩
      exact hRs.subset ((H.carrier 1).subset
        ⟨v, R.vertices_subset_space (hK hv), rfl⟩)
    · intro t ht
      simpa only [Finset.coe_singleton] using hHfaces () {v} hv hv₀ t ht
  have hzero (v : E) (hv : v ∈ K.vertices) :
      ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0 := by
    constructor
    · intro hz
      have hv₀ : v ∈ K₀.vertices := by
        by_contra hn
        exact havoid v hv hn hz
      refine ⟨hv₀, ?_⟩
      rwa [hHfixed 1 v (K₀.vertices_subset_space hv₀)] at hz
    · rintro ⟨hv₀, hz⟩
      rw [hHfixed 1 v (K₀.vertices_subset_space hv₀)]
      exact hz
  have hfacezero (s : Finset E) (hs : s ∈ K.faces) :
      (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
        s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0 := by
    have hvK (v : E) (hv : v ∈ s) : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    constructor
    · intro hz
      exact ⟨hfull s hs (fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).1),
        fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).2⟩
    · rintro ⟨hs₀, hz⟩ v hv
      rw [hHfixed 1 v (K₀.subset_space hs₀ hv)]
      exact hz v hv
  have hKaff : K.AffineOnFaces (H.map 1) := fun s hs => hHaff s (hK hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  refine ⟨F, hHaff, hsigns, hzero, hfacezero, ?_, hHfaces ()⟩
  refine ⟨hKaff.embeddedImage hinj, hKaff.embeddedImage_finite hinj (hR.subset hK),
    ?_, hKaff.protected_le_embeddedImage hinj hK₀ (fun x hx => hHfixed 1 x hx)⟩
  rw [hKaff.embeddedImage_space hinj, hKs]

/-- Construct the actual boundary-phase motion while retaining the
whole branch B, its rim P, and the whole protected collar C in one fixed
refinement. Region height is preserved at every time and ambient point.
Every old nonzero vertex sign persists; no whole-branch face becomes zero
unless all its old vertices were zero. Free rim zero vertices disappear.
The eventual original consumer must derive the old face and link facts
before inferring any ordinary chart. See Dehn039, sections 3--5. -/
theorem exists_protected_boundary_branch_repair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (J B P C : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hB : B.faces.Finite)
    (hP : P.faces.Finite) (hC : C.faces.Finite)
    (hcv : Convex ℝ J.space) (hPB : P.space ⊆ B.space)
    (hBJ : B.space ⊆ J.space) (hCJ : C.space ⊆ J.space)
    (height ell : E →L[ℝ] ℝ) (hlevel : P.space ⊆ {x | height x = 0})
    (htransverse : ∃ u : E, height u = 0 ∧ ell u ≠ 0) :
    ∃ R W K K₀ L : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision J ∧ W ≤ R ∧ W.space = B.space ∧
      K ≤ W ∧ K.space = P.space ∧ K₀ ≤ K ∧
      K₀.space = P.space ∩ (C.space ∪ frontier J.space) ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {x | height x = 0 ∧ ell x = 0} ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ R.vertices, ell v ≠ 0 → δ ≤ |ell v|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space C.space ε,
          R.AffineOnFaces (H.map 1) ∧
          (∀ t x, height (H.map t x) = height x) ∧
          (∀ v ∈ R.vertices, ell v ≠ 0 → ∀ t,
            |ell (H.map t v) - ell v| < |ell v| / 2 ∧
              (0 < ell (H.map t v) ↔ 0 < ell v) ∧
              (ell (H.map t v) < 0 ↔ ell v < 0)) ∧
          (∀ v ∈ K.vertices,
            ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0) ∧
          (∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
            s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0) ∧
          (∀ s ∈ W.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) →
            ∀ v ∈ s, ell v = 0) ∧
          (∃ W' K' : SimplicialComplex ℝ E,
            W'.faces.Finite ∧ K'.faces.Finite ∧
            W'.space = H.map 1 '' B.space ∧ K'.space = H.map 1 '' P.space ∧
            K' ≤ W' ∧ K₀ ≤ K') ∧
          ∀ s ∈ K.faces, s ∉ K₀.faces → ∀ t ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) =
                height.toLinearMap.ker.toAffineSubspace ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
                (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨D, hD, hDs⟩ := J.exists_finite_convex_frontier_triangulation hJ hcv
  obtain ⟨Q₀, hQ₀, hQ₀s⟩ := C.exists_finite_triangulation_union D hC hD
  have hQ₀J : Q₀.space ⊆ J.space := by
    rw [hQ₀s, hDs]
    exact union_subset hCJ (J.isCompact_space_of_finite hJ).isClosed.frontier_subset
  obtain ⟨P₀, hP₀, hP₀s⟩ := P.exists_finite_triangulation_inter Q₀ hP hQ₀
  let M : Bool × Bool → SimplicialComplex ℝ E
    | (false, false) => B
    | (false, true) => P
    | (true, false) => P₀
    | (true, true) => Q₀
  have hM : ∀ i, (M i).faces.Finite := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> assumption
  have hMJ : ∀ i, (M i).space ⊆ J.space := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · exact hBJ
    · exact hPB.trans hBJ
    · exact fun x hx => hBJ (hPB (hP₀s.subset hx).1)
    · exact hQ₀J
  obtain ⟨R, T, hR, hRJ, hT⟩ :=
    J.exists_subdivision_with_finite_full_polyhedra hJ M hM hMJ
  let W := T (false, false)
  let K := T (false, true)
  let K₀ := T (true, false)
  let Q := T (true, true)
  have hW : W ≤ R := (hT (false, false)).1
  have hK : K ≤ R := (hT (false, true)).1
  have hK₀R : K₀ ≤ R := (hT (true, false)).1
  have hQ : Q ≤ R := (hT (true, true)).1
  have hWs : W.space = B.space := (hT (false, false)).2.1
  have hKs : K.space = P.space := (hT (false, true)).2.1
  have hQs : Q.space = C.space ∪ frontier J.space := by
    rw [(hT (true, true)).2.1, hQ₀s, hDs]
  have hK₀s : K₀.space = P.space ∩ (C.space ∪ frontier J.space) := by
    rw [(hT (true, false)).2.1, hP₀s, hQ₀s, hDs]
  have hKW : K ≤ W := by
    intro s hs
    apply (hT (false, false)).2.2 s (hK hs)
    intro v hv
    apply SimplicialComplex.mem_subcomplex_vertices_of_mem_space hW
    · exact R.down_closed (hK hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · exact hWs.symm.subset (hPB (hKs.subset (K.subset_space hs hv)))
  have hK₀ : K₀ ≤ K := by
    intro s hs
    apply (hT (false, true)).2.2 s (hK₀R hs)
    intro v hv
    apply SimplicialComplex.mem_subcomplex_vertices_of_mem_space hK
    · exact R.down_closed (hK₀R hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · exact hKs.symm.subset (hK₀s.subset (K₀.subset_space hs hv)).1
  have hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces :=
    fun s hs => (hT (true, false)).2.2 s (hK hs)
  have hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices := by
    intro v hv hv₀ hvQ
    apply hv₀
    apply SimplicialComplex.mem_subcomplex_vertices_of_mem_space hK₀R (hK hv)
    exact hK₀s.symm.subset
      ⟨hKs.subset (K.vertices_subset_space hv), hQs.subset (Q.vertices_subset_space hvQ)⟩
  obtain ⟨V, hV, hVs⟩ :=
    J.exists_finite_affineLevel_complex hJ height.toLinearMap.toAffineMap 0
  obtain ⟨L, hL, hLs'⟩ :=
    V.exists_finite_affineLevel_complex hV ell.toLinearMap.toAffineMap 0
  have hLs : L.space = J.space ∩ {x | height x = 0 ∧ ell x = 0} := by
    rw [hLs', hVs]
    ext x
    change ((x ∈ J.space ∧ height x = 0) ∧ ell x = 0) ↔
      (x ∈ J.space ∧ height x = 0 ∧ ell x = 0)
    exact and_assoc
  let A : AffineSubspace ℝ E := height.toLinearMap.ker.toAffineSubspace
  have hKA : K.space ⊆ A := fun x hx => hlevel (hKs.subset hx)
  have hLA : L.space ⊆ A := fun x hx => (hLs.subset hx).2.1
  obtain ⟨δ, hδ, hmargin⟩ :=
    exists_finite_nonzero_height_margin R.vertices
      (R.finite_vertices_of_finite_faces hR) ell
  refine ⟨R, W, K, K₀, L, hR, hRJ, hW, hWs, hKW, hKs, hK₀, hK₀s, hfull,
    hL, hLs, δ, hδ, hmargin, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hηbound⟩ := exists_pos_mul_lt (half_pos hδ) (‖ell‖ + 1)
  let ζ := min ε η
  have hζ : 0 < ζ := lt_min hε hη
  have hζbound : (‖ell‖ + 1) * ζ < δ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right ε η) (by positivity)).trans_lt hηbound
  have hRs : R.space = J.space := hRJ.space_eq
  have hRcv : Convex ℝ R.space := hRs.symm ▸ hcv
  have hRQfront : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have hK₀Q : K₀.space ⊆ Q.space := by
    rw [hK₀s, hQs]
    exact inter_subset_right
  obtain ⟨H, hHaff, hHfixed, hHdir, hHfaces⟩ :=
    SimplicialComplex.exists_protected_affine_level_complex_position R Q K K₀ hR hRcv
      hQ hRQfront hK hfull hK₀Q hfree A hKA (fun _ : Unit => L) (fun _ => hL)
      (fun _ => hLA) hζ
  let F : PLCarrierMotion J.space C.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      fixed_protected := fun t x hx => H.fixed_protected t x (hQs.symm.subset (Or.inl hx))
      carrier := by simpa only [hRs] using H.carrier
      finitePL := by
        rw [← hRs]
        exact H.finitePL
      small := fun t x => (H.small t x).trans_le (min_le_left ε η) }
  have hheight (t : I) (x : E) : height (H.map t x) = height x := by
    have hd : H.map t x - x ∈ height.toLinearMap.ker := by
      simpa only [A, Submodule.toAffineSubspace_direction] using hHdir t x
    have hz : height (H.map t x - x) = 0 := hd
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hsigns (v : E) (hv : v ∈ R.vertices) (hvzero : ell v ≠ 0) (t : I) :
      |ell (H.map t v) - ell v| < |ell v| / 2 ∧
        (0 < ell (H.map t v) ↔ 0 < ell v) ∧
        (ell (H.map t v) < 0 ↔ ell v < 0) :=
    height_signs_of_small_displacement ell hδ hζbound (H.small t v)
      (hmargin v hv hvzero)
  have havoid (v : E) (hv : v ∈ K.vertices) (hv₀ : v ∉ K₀.vertices) :
      ell (H.map 1 v) ≠ 0 := by
    intro hz
    have hvL : H.map 1 v ∈ L.space :=
      hLs.symm.subset ⟨hRs.subset ((H.carrier 1).subset
        ⟨v, R.vertices_subset_space (hK hv), rfl⟩),
        (hheight 1 v).trans (hlevel (hKs.subset (K.vertices_subset_space hv))), hz⟩
    obtain ⟨s, hs, hvs⟩ := SimplicialComplex.mem_space_iff.mp hvL
    have hposition := hHfaces () {v} hv hv₀ s hs
    simp only [Finset.coe_singleton] at hposition
    rcases hposition with hspan | hdisjoint
    · have hle : affineSpan ℝ (H.map 1 '' ({v} : Set E) ∪ (s : Set E)) ≤
          ell.toLinearMap.ker.toAffineSubspace := by
        apply affineSpan_le.mpr
        intro x hx
        change ell x = 0
        rcases hx with ⟨w, hw, rfl⟩ | hx
        · rw [mem_singleton_iff.mp hw]
          exact hz
        · exact (hLs.subset (L.subset_space hs hx)).2.2
      rw [hspan] at hle
      obtain ⟨u, hu, hellu⟩ := htransverse
      exact hellu (hle (show u ∈ A from hu))
    · have hv' : H.map 1 v ∈ intrinsicInterior ℝ
          (convexHull ℝ (H.map 1 '' ({v} : Set E))) := by
        simp only [image_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff]
      exact Set.disjoint_left.mp hdisjoint hv' hvs
  have hzero (v : E) (hv : v ∈ K.vertices) :
      ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0 := by
    constructor
    · intro hz
      have hv₀ : v ∈ K₀.vertices := by
        by_contra hn
        exact havoid v hv hn hz
      refine ⟨hv₀, ?_⟩
      rwa [hHfixed 1 v (K₀.vertices_subset_space hv₀)] at hz
    · rintro ⟨hv₀, hz⟩
      rw [hHfixed 1 v (K₀.vertices_subset_space hv₀)]
      exact hz
  have hfacezero (s : Finset E) (hs : s ∈ K.faces) :
      (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
        s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0 := by
    have hvK (v : E) (hv : v ∈ s) : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    constructor
    · intro hz
      exact ⟨hfull s hs (fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).1),
        fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).2⟩
    · rintro ⟨hs₀, hz⟩ v hv
      rw [hHfixed 1 v (K₀.subset_space hs₀ hv)]
      exact hz v hv
  have hwhole (s : Finset E) (hs : s ∈ W.faces)
      (hz : ∀ v ∈ s, ell (H.map 1 v) = 0) : ∀ v ∈ s, ell v = 0 := by
    intro v hv
    by_contra hn
    have hvR : v ∈ R.vertices := R.down_closed (hW hs)
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hsmall := (hsigns v hvR hn 1).1
    rw [hz v hv, zero_sub, abs_neg] at hsmall
    have hnonneg := abs_nonneg (ell v)
    linarith
  have hWaff : W.AffineOnFaces (H.map 1) := fun s hs => hHaff s (hW hs)
  have hKaff : K.AffineOnFaces (H.map 1) := fun s hs => hHaff s (hK hs)
  have hinjW : InjOn (H.map 1) W.space := (H.map 1).injective.injOn
  have hinjK : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  have himage_le : hKaff.embeddedImage hinjK ≤ hWaff.embeddedImage hinjW := by
    intro s hs
    change s ∈ (hKaff.embeddedImage hinjK).faces at hs
    change s ∈ (hWaff.embeddedImage hinjW).faces
    rw [hKaff.embeddedImage_faces hinjK] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [hWaff.embeddedImage_faces hinjW]
    exact ⟨t, hKW ht, rfl⟩
  refine ⟨F, hHaff, hheight, hsigns, hzero, hfacezero, hwhole, ?_, hHfaces ()⟩
  refine ⟨hWaff.embeddedImage hinjW, hKaff.embeddedImage hinjK,
    hWaff.embeddedImage_finite hinjW (hR.subset hW),
    hKaff.embeddedImage_finite hinjK (hR.subset hK), ?_, ?_, himage_le,
    hKaff.protected_le_embeddedImage hinjK hK₀ (fun x hx => hHfixed 1 x hx)⟩
  · rw [hWaff.embeddedImage_space hinjW, hWs]
  · rw [hKaff.embeddedImage_space hinjK, hKs]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.ConnectedHalfspaceGraph
section
/-!
# Connected strict halfspace carriers and their vertex graphs

A finite closed face cover separates any two different
positive-vertex graph components. Preconnectedness of the
actual strict halfspace carrier excludes that separation.
See Alexander 1924, pp. 6--8, Cairns 1940, pp. 801--802
and M76 derivation 281.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A preconnected actual strict affine halfspace section
of a finite complex has a preconnected induced graph on its
strictly positive vertices. No surface dimension or purity
assumption is needed. See M76 derivation 281. -/
theorem preconnected_positive_vertex_graph_of_isPreconnected
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (hconn : IsPreconnected (K.space ∩ {x | 0 < A x})) :
    (K.vertexAbstractComplex.edgeGraph.induce
      {v : K.vertices | 0 < A (v : E)}).Preconnected := by
  classical
  let G := K.vertexAbstractComplex.edgeGraph.induce {v : K.vertices | 0 < A (v : E)}
  have hvertex (t : Finset E) (ht : t ∈ K.faces) (v : E) (hv : v ∈ t) :
      v ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hface (t : Finset E) (ht : t ∈ K.faces)
      (u v : {v : K.vertices // 0 < A (v : E)})
      (hu : (u.val : E) ∈ t) (hv : (v.val : E) ∈ t) : G.Reachable u v := by
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.rfl
    apply SimpleGraph.Adj.reachable
    have hune : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    refine ⟨hune, ?_⟩
    change ({u.val, v.val} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
    exact K.down_closed ht (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro hu hv) (Finset.insert_nonempty _ _)
  have hpositive {t : Finset E} {x : E}
      (hx : x ∈ convexHull ℝ (t : Set E)) (hxA : 0 < A x) :
      ∃ v ∈ t, 0 < A v := by
    by_contra h
    push_neg at h
    have hbound : convexHull ℝ (t : Set E) ⊆ {y | A y ≤ 0} :=
      convexHull_min (fun y hy => h y hy) ((convex_Iic (0 : ℝ)).affine_preimage A)
    exact hxA.not_ge (hbound hx)
  intro a b
  let Red (t : Finset E) : Prop :=
    ∃ v : {v : K.vertices // 0 < A (v : E)}, (v.val : E) ∈ t ∧ G.Reachable a v
  let U : Set E := ⋃ t ∈ {t | t ∈ K.faces ∧ Red t}, convexHull ℝ (t : Set E)
  let V : Set E := ⋃ t ∈ {t | t ∈ K.faces ∧ ¬ Red t}, convexHull ℝ (t : Set E)
  have hredFinite : {t | t ∈ K.faces ∧ Red t}.Finite := hK.subset (fun _ h => h.1)
  have hotherFinite : {t | t ∈ K.faces ∧ ¬ Red t}.Finite := hK.subset (fun _ h => h.1)
  have hU : IsClosed U := hredFinite.isClosed_biUnion
    (fun t _ => t.finite_toSet.isCompact_convexHull ℝ |>.isClosed)
  have hV : IsClosed V := hotherFinite.isClosed_biUnion
    (fun t _ => t.finite_toSet.isCompact_convexHull ℝ |>.isClosed)
  have hcover : K.space ∩ {x | 0 < A x} ⊆ U ∪ V := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.1
    by_cases hr : Red t
    · exact Or.inl (mem_iUnion₂.mpr ⟨t, ⟨ht, hr⟩, hxt⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨t, ⟨ht, hr⟩, hxt⟩)
  have hdisj : (K.space ∩ {x | 0 < A x}) ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxU, hxV⟩
    obtain ⟨t, ⟨ht, htred⟩, hxt⟩ := mem_iUnion₂.mp hxU
    obtain ⟨u, ⟨hu, hunot⟩, hxu⟩ := mem_iUnion₂.mp hxV
    have hxinter : x ∈ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull ht hu ⟨hxt, hxu⟩
    obtain ⟨v, hv, hvA⟩ := hpositive hxinter hx.2
    have hvt := (Finset.mem_inter.mp hv).1
    have hvu := (Finset.mem_inter.mp hv).2
    let v' : {v : K.vertices // 0 < A (v : E)} := ⟨⟨v, hvertex t ht v hvt⟩, hvA⟩
    obtain ⟨w, hwt, haw⟩ := htred
    exact hunot ⟨v', hvu, haw.trans (hface t ht w v' hwt hvt)⟩
  have haS : (a.val : E) ∈ K.space ∩ {x | 0 < A x} :=
    ⟨K.vertices_subset_space a.val.property, a.property⟩
  have haU : (a.val : E) ∈ U := by
    refine mem_iUnion₂.mpr ⟨{(a.val : E)}, ⟨a.val.property, ?_⟩, ?_⟩
    · exact ⟨a, Finset.mem_singleton_self _, SimpleGraph.Reachable.rfl⟩
    · exact subset_convexHull ℝ _ (Finset.mem_singleton_self _)
  have hside := isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hU hV hcover hdisj
  have hleft : K.space ∩ {x | 0 < A x} ⊆ U := hside.resolve_right (fun h => by
    have hx : (a.val : E) ∈ (K.space ∩ {x | 0 < A x}) ∩ (U ∩ V) :=
      ⟨haS, haU, h haS⟩
    rw [hdisj] at hx
    exact hx)
  have hbU : (b.val : E) ∈ U :=
    hleft ⟨K.vertices_subset_space b.val.property, b.property⟩
  obtain ⟨t, ⟨ht, hred⟩, hbt⟩ := mem_iUnion₂.mp hbU
  have hbmem : (b.val : E) ∈ t := (K.vertex_mem_convexHull_iff b.val.property ht).mp hbt
  obtain ⟨v, hvt, hav⟩ := hred
  exact hav.trans (hface t ht v b hvt hbmem)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.GraphAttachedVertices
section
/-!
# Attaching vertices to a connected induced graph

New vertices with actual neighbors in the original carrier
preserve induced-graph preconnectedness. This permits either
sign choice at the former zero vertices of a surface link.
See Alexander 1924, pp. 6--8 and M76 derivation 281.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

/-- An induced preconnected graph remains preconnected
after adding vertices each adjacent to an original vertex.
The empty original carrier forces the enlarged carrier
empty. See M76 derivation 281. -/
theorem Preconnected.induce_of_attached_vertices
    {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hG : (G.induce s).Preconnected) (hst : s ⊆ t)
    (hattach : ∀ x ∈ t, x ∉ s → ∃ y ∈ s, G.Adj x y) :
    (G.induce t).Preconnected := by
  have hanchor (x : t) : ∃ y : s,
      (G.induce t).Reachable x ⟨y, hst y.property⟩ := by
    by_cases hx : (x : V) ∈ s
    · exact ⟨⟨x, hx⟩, Reachable.rfl⟩
    · obtain ⟨y, hy, hxy⟩ := hattach x x.property hx
      exact ⟨⟨y, hy⟩, (show (G.induce t).Adj x ⟨y, hst hy⟩ from hxy).reachable⟩
  intro a b
  obtain ⟨u, hau⟩ := hanchor a
  obtain ⟨v, hbv⟩ := hanchor b
  exact hau.trans (((hG u v).map (G.induceHomOfLE hst).toHom).trans hbv.symm)

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialSignPerturbation
section
/-!
# Signed vertex connectivity under strict-sign preservation

An actual zero-height vertex approached by positive points
has a positive adjacent original vertex. Consequently a
perturbation preserving all old strict signs attaches each
newly positive vertex to the old positive induced graph.
See Alexander 1924, pp. 6--8 and M76 derivation 281.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- A zero-height actual vertex approached by positive
carrier points has a positive neighbor in the original
edge graph. The entire argument stays in its true closed
star neighborhood. See M76 derivation 281. -/
theorem exists_positive_graph_neighbor_of_mem_closure
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (q : K.vertices) (hq : A q = 0)
    (hacc : (q : E) ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ v : K.vertices, K.vertexAbstractComplex.edgeGraph.Adj q v ∧ 0 < A v := by
  obtain ⟨ε, hε, hnear⟩ := K.exists_ball_inter_space_subset_closedStar hK q.property
  obtain ⟨x, hxball, hxK, hxA⟩ := mem_closure_iff.mp hacc (Metric.ball q ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hnear ⟨hxK, hxball⟩)
  have hpositive : ∃ v ∈ s, 0 < A v := by
    by_contra h
    push_neg at h
    have hbound : convexHull ℝ (s : Set E) ⊆ {y | A y ≤ 0} :=
      convexHull_min (fun y hy => h y hy) ((convex_Iic (0 : ℝ)).affine_preimage A)
    exact (show 0 < A x from hxA).not_ge (hbound hxs)
  obtain ⟨v, hv, hvA⟩ := hpositive
  have hvK : v ∈ K.vertices := K.down_closed hs.1
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hqv : (q : E) ≠ v := by
    intro h
    exact hvA.ne' (h ▸ hq)
  refine ⟨⟨v, hvK⟩, ⟨fun h => hqv (congrArg Subtype.val h), ?_⟩, hvA⟩
  change ({q, (⟨v, hvK⟩ : K.vertices)} : Finset K.vertices).map
    (Function.Embedding.subtype _) ∈ K.faces
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
  apply K.down_closed hs.2 ?_ (Finset.insert_nonempty _ _)
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp hy).symm ▸ hv)

variable [FiniteDimensional ℝ E]

/-- A perturbation preserving both old strict vertex signs
retains positive induced-graph connectivity when every old
zero vertex has actual positive accumulation. The perturbed
function is only used on vertices. See M76 derivation 281. -/
theorem preconnected_positive_vertex_graph_of_sign_preservation
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (f : E → ℝ)
    (hconn : IsPreconnected (K.space ∩ {x | 0 < A x}))
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < f v)
    (hneg : ∀ v ∈ K.vertices, A v < 0 → f v < 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 →
      v ∈ closure (K.space ∩ {x | 0 < A x})) :
    (K.vertexAbstractComplex.edgeGraph.induce
      {v : K.vertices | 0 < f (v : E)}).Preconnected := by
  have hgraph := K.preconnected_positive_vertex_graph_of_isPreconnected hK A hconn
  apply hgraph.induce_of_attached_vertices
  · exact fun v hv => hpos v v.property hv
  · intro q hqf hqnot
    have hqA : A q = 0 := le_antisymm (le_of_not_gt hqnot) (le_of_not_gt (fun h =>
      (hneg q q.property h).not_ge (show 0 ≤ f q from hqf.le)))
    obtain ⟨v, hqv, hvA⟩ := K.exists_positive_graph_neighbor_of_mem_closure hK A q hqA
      (hzero q q.property hqA)
    exact ⟨v, hvA, hqv⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonStrictSigns
section
/-!
# Connected strict signed sides of an actual polygon

The two signed interval interiors are connected, and each
zero endpoint is approached from both interiors. Only the
actual two-zero set and both strict signs are required.
See Alexander 1924, pp. 6--8 and M76 derivation 281.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When both closed signed halves are actual intervals
with the entire zero set as their rim, their strict sides
are connected and both approach every zero point.
See Alexander pp. 6--8 and M76 derivation 281. -/
theorem strict_sign_data_of_finitePL_signed_pairs {c : Set E} (A : E → ℝ)
    (hneg : IsFinitePLBallPair ℝ (c ∩ {x | A x ≤ 0}) (c ∩ {x | A x = 0}))
    (hpos : IsFinitePLBallPair ℝ (c ∩ {x | 0 ≤ A x}) (c ∩ {x | A x = 0})) :
    IsConnected (c ∩ {x | A x < 0}) ∧ IsConnected (c ∩ {x | 0 < A x}) ∧
      ∀ x ∈ c, A x = 0 →
        x ∈ closure (c ∩ {y | A y < 0}) ∧ x ∈ closure (c ∩ {y | 0 < A y}) := by
  have hnset : (c ∩ {x | A x ≤ 0}) \ (c ∩ {x | A x = 0}) =
      c ∩ {x | A x < 0} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (fun h => hx.2 ⟨hx.1.1, h⟩)⟩
    · intro hx
      have hxA : A x < 0 := hx.2
      exact ⟨⟨hx.1, hxA.le⟩, fun h => hxA.ne h.2⟩
  have hpset : (c ∩ {x | 0 ≤ A x}) \ (c ∩ {x | A x = 0}) =
      c ∩ {x | 0 < A x} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (fun h => hx.2 ⟨hx.1.1, h.symm⟩)⟩
    · intro hx
      have hxA : 0 < A x := hx.2
      exact ⟨⟨hx.1, hxA.le⟩, fun h => hxA.ne' h.2⟩
  refine ⟨hnset ▸ hneg.isConnected_sdiff, hpset ▸ hpos.isConnected_sdiff, ?_⟩
  intro x hx hxA
  constructor
  · rw [← hnset, hneg.closure_sdiff]
    exact ⟨hx, hxA.le⟩
  · rw [← hpset, hpos.closure_sdiff]
    exact ⟨hx, hxA.ge⟩

end Set

namespace Polygon

/-- Exactly two zeros and both strict signs on a simple
polygon give connected strict sides and both signed limits
at every zero. Polygon labels play no role in the conclusion.
See Alexander pp. 6--8 and M76 derivation 281. -/
theorem strict_sign_data {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (A : E → ℝ) (hA : ContinuousOn A (P.boundary ℝ))
    (hzero : (P.boundary ℝ ∩ {x | A x = 0}).ncard = 2)
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    IsConnected (P.boundary ℝ ∩ {x | A x < 0}) ∧
      IsConnected (P.boundary ℝ ∩ {x | 0 < A x}) ∧
      ∀ x ∈ P.boundary ℝ, A x = 0 →
        x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}) ∧
          x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}) := by
  obtain ⟨a, b, hab, hmarks⟩ := ncard_eq_two.mp hzero
  obtain ⟨hn, hp⟩ := P.isFinitePLBallPair_signed_halves hP hinj A hA hab hmarks hneg hpos
  rw [← hmarks] at hn hp
  exact Set.strict_sign_data_of_finitePL_signed_pairs A hn hp

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.ConnectedSignedPolygonZeros
section
/-!
# Two polygon zeros from connected signed sides

Opposite-sign marks give two distinct zeros by intermediate
value on the two actual arcs. Cutting at those zeros and
using preconnectedness places the strict signs on opposite
arcs, leaving exactly the two common endpoints as zeros.
See Alexander 1924, pp. 6--8 and M76 derivation 281.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Opposite signs of a continuous scalar on a simple
polygon give two distinct actual zero points, one in each
arc between the two signed marks. See M76 derivation 281. -/
theorem exists_two_zero_points_of_both_signs (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (A : E → ℝ) (hA : ContinuousOn A (P.boundary ℝ))
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    ∃ a b : E, a ≠ b ∧ a ∈ P.boundary ℝ ∧ A a = 0 ∧
      b ∈ P.boundary ℝ ∧ A b = 0 := by
  obtain ⟨u, hu, huA⟩ := hneg
  obtain ⟨v, hv, hvA⟩ := hpos
  have huv : u ≠ v := by
    intro h
    exact lt_asymm (h ▸ huA) hvA
  obtain ⟨U, V, hU, hV, hcover, hinter⟩ := P.exists_arcs_at_marks hP hinj hu hv huv
  have hUs : U ⊆ P.boundary ℝ := subset_union_left.trans hcover.subset
  have hVs : V ⊆ P.boundary ℝ := subset_union_right.trans hcover.subset
  obtain ⟨a, ha, haA⟩ := hU.isConnected.isPreconnected.intermediate_value
    (hU.1 (by simp : u ∈ ({u, v} : Set E)))
    (hU.1 (by simp : v ∈ ({u, v} : Set E))) (hA.mono hUs) ⟨huA.le, hvA.le⟩
  obtain ⟨b, hb, hbA⟩ := hV.isConnected.isPreconnected.intermediate_value
    (hV.1 (by simp : u ∈ ({u, v} : Set E)))
    (hV.1 (by simp : v ∈ ({u, v} : Set E))) (hA.mono hVs) ⟨huA.le, hvA.le⟩
  refine ⟨a, b, ?_, hUs ha, haA, hVs hb, hbA⟩
  intro hab
  have hmark := hinter.subset ⟨ha, hab.symm ▸ hb⟩
  have heq : a = u ∨ a = v := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hmark
  rcases heq with rfl | rfl
  · exact huA.ne haA
  · exact hvA.ne' haA

/-- Two marked zeros are the entire zero set when both
strict signed sides are preconnected and both approach
every zero point. No finiteness assumption on the zero set
is required. See Alexander pp. 6--8 and derivation 281. -/
theorem zero_section_eq_pair_of_preconnected_signs (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (A : E → ℝ)
    (hneg : IsPreconnected (P.boundary ℝ ∩ {x | A x < 0}))
    (hpos : IsPreconnected (P.boundary ℝ ∩ {x | 0 < A x}))
    (hsigns : ∀ x ∈ P.boundary ℝ, A x = 0 →
      x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}) ∧
        x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}))
    {a b : E} (hab : a ≠ b) (ha : a ∈ P.boundary ℝ) (haA : A a = 0)
    (hb : b ∈ P.boundary ℝ) (hbA : A b = 0) :
    P.boundary ℝ ∩ {x | A x = 0} = {a, b} := by
  obtain ⟨U, V, hU, hV, hcover, hinter⟩ := P.exists_arcs_at_marks hP hinj ha hb hab
  have hUs : U ⊆ P.boundary ℝ := subset_union_left.trans hcover.subset
  have hVs : V ⊆ P.boundary ℝ := subset_union_right.trans hcover.subset
  have hUc := hU.isCompact.isClosed
  have hVc := hV.isCompact.isClosed
  have hmarkzero (x : E) (hx : x ∈ ({a, b} : Set E)) : A x = 0 := by
    have heq : x = a ∨ x = b := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hx
    rcases heq with rfl | rfl
    · exact haA
    · exact hbA
  have hsplit {W : Set E} (hW : IsPreconnected W) (hWs : W ⊆ P.boundary ℝ)
      (hnz : ∀ x ∈ W, A x ≠ 0) : W ⊆ U ∨ W ⊆ V := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hW U V hUc hVc
      (hWs.trans hcover.symm.subset)
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxU, hxV⟩
    exact hnz x hx (hmarkzero x (hinter.subset ⟨hxU, hxV⟩))
  have hnside := hsplit hneg inter_subset_left (fun x hx => (show A x < 0 from hx.2).ne)
  have hpside := hsplit hpos inter_subset_left (fun x hx => (show 0 < A x from hx.2).ne')
  have hnotU : ¬ P.boundary ℝ ⊆ U := by
    obtain ⟨x, hxV, hxmark⟩ := hV.sdiff_nonempty
    exact fun h => hxmark (hinter.subset ⟨h (hVs hxV), hxV⟩)
  have hnotV : ¬ P.boundary ℝ ⊆ V := by
    obtain ⟨x, hxU, hxmark⟩ := hU.sdiff_nonempty
    exact fun h => hxmark (hinter.subset ⟨hxU, h (hUs hxU)⟩)
  have hwhole {Z : Set E} (hZ : IsClosed Z)
      (hnZ : P.boundary ℝ ∩ {x | A x < 0} ⊆ Z)
      (hpZ : P.boundary ℝ ∩ {x | 0 < A x} ⊆ Z) : P.boundary ℝ ⊆ Z := by
    intro x hx
    rcases lt_trichotomy (A x) 0 with hn | hz | hp
    · exact hnZ ⟨hx, hn⟩
    · exact (closure_minimal hpZ hZ) (hsigns x hx hz).2
    · exact hpZ ⟨hx, hp⟩
  have hzeroSubset : P.boundary ℝ ∩ {x | A x = 0} ⊆ {a, b} := by
    rcases hnside with hnU | hnV
    · rcases hpside with hpU | hpV
      · exact (hnotU (hwhole hUc hnU hpU)).elim
      · intro x hx
        obtain ⟨hxn, hxp⟩ := hsigns x hx.1 hx.2
        exact hinter.subset ⟨closure_minimal hnU hUc hxn, closure_minimal hpV hVc hxp⟩
    · rcases hpside with hpU | hpV
      · intro x hx
        obtain ⟨hxn, hxp⟩ := hsigns x hx.1 hx.2
        exact hinter.subset ⟨closure_minimal hpU hUc hxp, closure_minimal hnV hVc hxn⟩
      · exact (hnotV (hwhole hVc hnV hpV)).elim
  refine Subset.antisymm hzeroSubset ?_
  intro x hx
  exact ⟨hUs (hU.1 hx), hmarkzero x hx⟩

/-- Connected strict signed sides and two-sided approaches
at every zero force exactly two zeros whenever both signs
occur on the simple polygon. See M76 derivation 281. -/
theorem ncard_zero_eq_two_of_preconnected_signs (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (A : E → ℝ) (hA : ContinuousOn A (P.boundary ℝ))
    (hneg : IsPreconnected (P.boundary ℝ ∩ {x | A x < 0}))
    (hpos : IsPreconnected (P.boundary ℝ ∩ {x | 0 < A x}))
    (hsigns : ∀ x ∈ P.boundary ℝ, A x = 0 →
      x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}) ∧
        x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}))
    (hnegn : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hposn : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    (P.boundary ℝ ∩ {x | A x = 0}).ncard = 2 := by
  obtain ⟨a, b, hab, ha, haA, hb, hbA⟩ :=
    P.exists_two_zero_points_of_both_signs hP hinj A hA hnegn hposn
  exact ncard_eq_two.mpr ⟨a, b, hab,
    P.zero_section_eq_pair_of_preconnected_signs hP hinj A hneg hpos hsigns hab ha haA hb hbA⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLSegmentHeightChart
section
/-!
# Exact height coordinates on a straight side segment

Two affine interval embeddings with the same parameter give a
finite PL chart whose parameter is actual affine height. Both
endpoint values are retained. See Alexander 1924, pp. 6--7,
Hudson 1969, pp. 15--19 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace AffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A straight segment with distinct endpoint heights has
an actual finite PL chart parametrized by height, sending the
two height endpoints to the two given points. See Alexander
pp. 6--7 and M76 derivation 248. -/
theorem exists_finitePL_segment_height_chart
    (A : E →ᵃ[ℝ] ℝ) {x y : E} {α β : ℝ}
    (hαβ : α < β) (hx : A x = α) (hy : A y = β) :
    ∃ d : Icc α β ≃ₜ segment ℝ x y, d.IsFinitePL ∧
      (∀ t, A (d t) = (t : ℝ)) ∧
      (d ⟨α, ⟨le_rfl, hαβ.le⟩⟩ : E) = x ∧
      (d ⟨β, ⟨hαβ.le, le_rfl⟩⟩ : E) = y := by
  have hxy : x ≠ y := by
    intro heq
    have h := congrArg A heq
    rw [hx, hy] at h
    exact hαβ.ne h
  have hI := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x y
  let g : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap α β
  have hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.affineOnFaces_affine f⟩
  have hg : FinitePiecewiseAffineOn g (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.affineOnFaces_affine g⟩
  have hfimage : f '' Icc (0 : ℝ) 1 = segment ℝ x y := by
    change AffineMap.lineMap (k := ℝ) x y '' Icc (0 : ℝ) 1 = segment ℝ x y
    exact (segment_eq_image_lineMap ℝ x y).symm
  have hgimage : g '' Icc (0 : ℝ) 1 = Icc α β := by
    change AffineMap.lineMap (k := ℝ) α β '' Icc (0 : ℝ) 1 = Icc α β
    rw [← segment_eq_image_lineMap, segment_eq_Icc hαβ.le]
  have hFexists := hf.exists_homeomorph_image (lineMap_injective ℝ hxy).injOn
  rw [hfimage] at hFexists
  obtain ⟨F, hF, hFval⟩ := hFexists
  have hGexists := hg.exists_homeomorph_image (lineMap_injective ℝ hαβ.ne).injOn
  rw [hgimage] at hGexists
  obtain ⟨G, hG, hGval⟩ := hGexists
  have hG0 : G ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = ⟨α, ⟨le_rfl, hαβ.le⟩⟩ := by
    apply Subtype.ext
    rw [hGval]
    exact lineMap_apply_zero α β
  have hG1 : G ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = ⟨β, ⟨hαβ.le, le_rfl⟩⟩ := by
    apply Subtype.ext
    rw [hGval]
    exact lineMap_apply_one α β
  refine ⟨G.symm.trans F, hG.symm.trans hF, ?_, ?_, ?_⟩
  · intro t
    change A (F (G.symm t)) = (t : ℝ)
    rw [hFval]
    change A (AffineMap.lineMap x y (G.symm t : ℝ)) = (t : ℝ)
    rw [A.apply_lineMap, hx, hy]
    simpa only [g, ContinuousAffineMap.coe_lineMap_eq, G.apply_symm_apply]
      using (hGval (G.symm t)).symm
  · change (F (G.symm ⟨α, ⟨le_rfl, hαβ.le⟩⟩) : E) = x
    rw [← hG0, G.symm_apply_apply, hFval]
    exact lineMap_apply_zero x y
  · change (F (G.symm ⟨β, ⟨hαβ.le, le_rfl⟩⟩) : E) = y
    rw [← hG1, G.symm_apply_apply, hFval]
    exact lineMap_apply_one x y

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLCornerHeightChart
section
/-!
# Height coordinates on a monotone polygonal corner

The two incident segments at a zero-height vertex have opposite
strict endpoint signs. Their height charts glue across the actual
vertex, retaining both outer endpoints and the original height.
See Alexander 1924, pp. 6--8 and M76 derivation 268.
-/

set_option autoImplicit false

open Set Geometry

namespace AffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two consecutive segments of opposite height sign form one finite
PL interval parametrized by their actual affine height. This allows
a bend at the zero-height vertex. See Alexander pp. 6--8 and
M76 derivation 268. -/
theorem exists_finitePL_corner_height_chart
    (A : E →ᵃ[ℝ] ℝ) {u q v : E} (hu : A u < 0) (hq : A q = 0) (hv : 0 < A v) :
    ∃ d : Icc (A u) (A v) ≃ₜ (segment ℝ u q ∪ segment ℝ q v : Set E),
      d.IsFinitePL ∧ (∀ t, A (d t) = (t : ℝ)) ∧
      (d ⟨A u, ⟨le_rfl, (hu.trans hv).le⟩⟩ : E) = u ∧
      (d ⟨0, ⟨hu.le, hv.le⟩⟩ : E) = q ∧
      (d ⟨A v, ⟨(hu.trans hv).le, le_rfl⟩⟩ : E) = v := by
  obtain ⟨e, he, heA, heu, heq⟩ := A.exists_finitePL_segment_height_chart hu rfl hq
  obtain ⟨f, hf, hfA, hfq, hfv⟩ := A.exists_finitePL_segment_height_chart hv hq rfl
  have hunion : Icc (A u) (0 : ℝ) ∪ Icc 0 (A v) = Icc (A u) (A v) :=
    Icc_union_Icc_eq_Icc hu.le hv.le
  have hI := isFinitePLBallPair_Icc (hu.trans hv)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have hKunion : K.space = Icc (A u) 0 ∪ Icc 0 (A v) := hKs.trans hunion.symm
  have hoverlap (t : Icc (A u) (0 : ℝ)) :
      (t : ℝ) ∈ Icc 0 (A v) ↔ (e t : E) ∈ segment ℝ q v := by
    constructor
    · intro ht
      have ht0 : (t : ℝ) = 0 := le_antisymm t.property.2 ht.1
      have hte : (e t : E) = q := by
        have hs : t = ⟨0, ⟨hu.le, le_rfl⟩⟩ := Subtype.ext ht0
        rw [hs]
        exact heq
      rw [hte]
      exact left_mem_segment ℝ q v
    · intro ht
      have hAt := mem_image_of_mem A ht
      rw [image_segment, hq, segment_eq_Icc hv.le, heA] at hAt
      exact hAt
  have hagree (t : ℝ) (ht : t ∈ Icc (A u) 0) (ht' : t ∈ Icc 0 (A v)) :
      (e ⟨t, ht⟩ : E) = f ⟨t, ht'⟩ := by
    have ht0 : t = 0 := le_antisymm ht.2 ht'.1
    subst t
    exact heq.trans hfq.symm
  obtain ⟨H, hH, hHe, hHf⟩ :=
    Homeomorph.exists_union_of_isFinitePL e f he hf K hK hKunion hoverlap hagree
  let d := (Homeomorph.setCongr hunion.symm).trans (H.trans (Homeomorph.setCongr rfl))
  refine ⟨d, hH.setCongr hunion rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    rcases hunion.symm.subset t.property with ht | ht
    · exact (congrArg A (hHe ⟨t, ht⟩)).trans (heA ⟨t, ht⟩)
    · exact (congrArg A (hHf ⟨t, ht⟩)).trans (hfA ⟨t, ht⟩)
  · exact (hHe ⟨A u, ⟨le_rfl, hu.le⟩⟩).trans heu
  · exact (hHe ⟨0, ⟨hu.le, le_rfl⟩⟩).trans heq
  · exact (hHf ⟨A v, ⟨hv.le, le_rfl⟩⟩).trans hfv

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonLocalSegments
section
/-!
# The actual two-segment germ of a simple polygon

At every boundary point, a simple simplicial polygon agrees locally
with two nondegenerate segments meeting only at that point. Collinear
corners and interior edge points are included. See Alexander 1924,
pp. 6--8, Erickson pp. 2--3 and M76 derivation 268.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two pieces of a segment split at an intermediate point meet
exactly at that point. See Erickson pp. 2--3 and derivation 268. -/
theorem Wbtw.segment_inter_eq_endpoint {a q b : E} (h : Wbtw ℝ a q b) :
    segment ℝ a q ∩ segment ℝ q b = {q} := by
  by_cases hab : a = b
  · have hq : q = a := by simpa only [hab, wbtw_self_iff] using h
    simp [hab, hq]
  obtain ⟨t, ht, rfl⟩ := h
  have hl : segment ℝ a (AffineMap.lineMap a b t) =
      AffineMap.lineMap a b '' Icc (0 : ℝ) t := by
    rw [← segment_eq_Icc ht.1, image_segment]
    simp only [AffineMap.lineMap_apply_zero]
  have hr : segment ℝ (AffineMap.lineMap a b t) b =
      AffineMap.lineMap a b '' Icc t (1 : ℝ) := by
    rw [← segment_eq_Icc ht.2, image_segment]
    simp only [AffineMap.lineMap_apply_one]
  rw [hl, hr, ← image_inter (AffineMap.lineMap_injective ℝ hab)]
  have hi : Icc (0 : ℝ) t ∩ Icc t 1 = {t} := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · exact fun hx => le_antisymm hx.1.2 hx.2.1
    · rintro rfl
      exact ⟨⟨ht.1, le_rfl⟩, ⟨le_rfl, ht.2⟩⟩
  rw [hi, image_singleton]

namespace Polygon

variable {n : ℕ}

/-- A simple polygon has an exact two-segment germ at each boundary
point. The segments are nondegenerate and have no overlap away from
their center. See Alexander pp. 6--8 and M76 derivation 268. -/
theorem exists_local_segment_pair (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {q : E} (hq : q ∈ P.boundary ℝ) :
    ∃ u v : E, u ≠ q ∧ v ≠ q ∧
      segment ℝ q u ∩ segment ℝ q v = {q} ∧
      segment ℝ q u ∪ segment ℝ q v ⊆ P.boundary ℝ ∧
      ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔
        x ∈ segment ℝ q u ∪ segment ℝ q v := by
  by_cases hqv : q ∈ range P
  · obtain ⟨i, rfl⟩ := hqv
    have hn (j : Fin (n + 3)) : finRotate (n + 3) j ≠ j := by
      rw [finRotate_apply]
      intro h
      have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [add_zero] using h)
      have hval := congrArg Fin.val h1
      change 1 % (n + 3) = 0 at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      exact Nat.one_ne_zero hval
    have hp : (finRotate (n + 3)).symm i ≠ i := by
      intro h
      exact hn i (by simpa only [Equiv.apply_symm_apply] using
        (congrArg (finRotate (n + 3)) h).symm)
    have he : P.edgeSet ℝ ((finRotate (n + 3)).symm i) =
        segment ℝ (P i) (P ((finRotate (n + 3)).symm i)) := by
      simp only [edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply]
      exact segment_symm _ _ _
    have hf : P.edgeSet ℝ i = segment ℝ (P i) (P (finRotate (n + 3) i)) :=
      affineSegment_eq_segment _ _ _
    refine ⟨_, _, hinj.ne hp, hinj.ne (hn i), ?_, ?_, ?_⟩
    · rw [← he, ← hf]
      simpa only [Equiv.apply_symm_apply] using
        P.adjacent_edgeSet_inter hP hinj ((finRotate (n + 3)).symm i)
    · rw [← he, ← hf]
      exact union_subset (subset_iUnion (fun j => P.edgeSet ℝ j) _)
        (subset_iUnion (fun j => P.edgeSet ℝ j) _)
    · simpa only [he, hf] using P.eventually_boundary_iff_adjacent_edges hP hinj i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    have hqi : Wbtw ℝ (P i) q (P (finRotate (n + 3) i)) := by
      apply mem_segment_iff_wbtw.mp
      simpa only [edgeSet, affineSegment_eq_segment] using hi
    have hsplit : segment ℝ q (P i) ∪ segment ℝ q (P (finRotate (n + 3) i)) =
        P.edgeSet ℝ i := by
      rw [segment_symm ℝ q (P i), hqi.segment_union]
      exact (affineSegment_eq_segment _ _ _).symm
    refine ⟨P i, P (finRotate (n + 3) i), fun h => hqv ⟨i, h⟩,
      fun h => hqv ⟨_, h⟩, ?_, ?_, ?_⟩
    · rw [segment_symm ℝ q (P i)]
      exact hqi.segment_inter_eq_endpoint
    · rw [hsplit]
      exact subset_iUnion (fun j => P.edgeSet ℝ j) i
    · rw [hsplit]
      exact P.eventually_boundary_iff_single_edge hP hinj hqv hi

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonLocalHeightChart
section
/-!
# Actual local height charts on a polygon at the selected level

Both height signs accumulate at a zero point precisely in the
case needed here: its two local directions have opposite signs.
The actual monotone corner chart works at vertices and at interior
edge points. See Alexander 1924, pp. 6--8 and M76 derivation 268.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Both actual sign accumulations give a finite PL height chart
on a closed polygon arc whose germ is the whole polygon at the
given zero point. Zero-height polygon vertices and collinear corners
are allowed. See Alexander pp. 6--8 and M76 derivation 268. -/
theorem exists_local_height_chart_of_both_signs
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ P.boundary ℝ) (hAq : A q = 0)
    (hpos : q ∈ closure (P.boundary ℝ ∩ {x | 0 < A x}))
    (hneg : q ∈ closure (P.boundary ℝ ∩ {x | A x < 0})) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      ∃ N : Set E, N ⊆ P.boundary ℝ ∧
        ∃ d : Icc a b ≃ₜ N, d.IsFinitePL ∧
          (∀ t, A (d t) = (t : ℝ)) ∧
          (∀ hzero : (0 : ℝ) ∈ Icc a b, (d ⟨0, hzero⟩ : E) = q) ∧
          ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ x ∈ N := by
  obtain ⟨u, v, _, _, _, hpair, hlocal⟩ := P.exists_local_segment_pair hP hinj hq
  have hneighbor (B : E →ᵃ[ℝ] ℝ) (hBq : B q = 0)
      (hBpos : q ∈ closure (P.boundary ℝ ∩ {x | 0 < B x})) :
      0 < B u ∨ 0 < B v := by
    by_contra h
    have hu : B u ≤ 0 := le_of_not_gt (fun hu => h (Or.inl hu))
    have hv : B v ≤ 0 := le_of_not_gt (fun hv => h (Or.inr hv))
    have hhalf : Convex ℝ {x : E | B x ≤ 0} := (convex_Iic (0 : ℝ)).affine_preimage B
    obtain ⟨x, hx, hnear⟩ :=
      ((mem_closure_iff_frequently.mp hBpos).and_eventually hlocal).exists
    have hnonpos : B x ≤ 0 := by
      rcases hnear.mp hx.1 with hxu | hxv
      · exact hhalf.segment_subset hBq.le hu hxu
      · exact hhalf.segment_subset hBq.le hv hxv
    exact hx.2.not_ge hnonpos
  have hp := hneighbor A hAq hpos
  have hn : A u < 0 ∨ A v < 0 := by
    have hneg' : q ∈ closure (P.boundary ℝ ∩ {x | 0 < (-A) x}) := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg
    have hq' : (-A) q = 0 := by simp only [AffineMap.coe_neg, Pi.neg_apply, hAq, neg_zero]
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneighbor (-A) hq' hneg'
  have hsigns : (A u < 0 ∧ 0 < A v) ∨ (A v < 0 ∧ 0 < A u) := by
    rcases hp with hp | hp <;> rcases hn with hn | hn
    · exact (hp.not_gt hn).elim
    · exact Or.inr ⟨hn, hp⟩
    · exact Or.inl ⟨hn, hp⟩
    · exact (hp.not_gt hn).elim
  obtain ⟨u', v', hu', hv', hsub, hnear⟩ :
      ∃ u' v' : E, A u' < 0 ∧ 0 < A v' ∧
        segment ℝ u' q ∪ segment ℝ q v' ⊆ P.boundary ℝ ∧
        ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ x ∈ segment ℝ u' q ∪ segment ℝ q v' := by
    rcases hsigns with h | h
    · refine ⟨u, v, h.1, h.2, ?_, ?_⟩
      · rw [segment_symm ℝ u q]
        exact hpair
      · rw [segment_symm ℝ u q]
        exact hlocal
    · refine ⟨v, u, h.1, h.2, ?_, ?_⟩
      · rw [segment_symm ℝ v q, union_comm]
        exact hpair
      · rw [segment_symm ℝ v q, union_comm]
        exact hlocal
  obtain ⟨d, hd, hdA, _, hdq, _⟩ := A.exists_finitePL_corner_height_chart hu' hAq hv'
  exact ⟨A u', A v', hu', hv', _, hsub, d, hd, hdA, fun _ => hdq, hnear⟩

end Polygon
end
