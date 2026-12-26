-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Preorder.Finite
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL018

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualContact
section
/-!
# Original coface marks and exact dual-block contact

Strict original cofaces have their centroids on the whole dual rim.
If two retained subcomplexes have no common proper coface, their
dual blocks meet only at the original face centroid. See Hudson
1969, pp.8--9, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Every strict coface centroid lies on the literal centroid link
of its original face's dual block. See Hudson pp.8--9 and derivation351. -/
theorem cofaceCentroid_mem_dualBlock_link
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hst : s ⊆ t) (hne : s ≠ t) :
    t.centroid ℝ id ∈ ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
  classical
  let N := K.barycentricDualBlock s
  have htN : t.centroid ℝ id ∈ N.vertices := by
    refine ⟨(K.mem_barycentricSubdivision_vertices_iff _).mpr ⟨t, ht, rfl⟩, ?_⟩
    intro x hx
    exact ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩
  have htstar : {t.centroid ℝ id} ∈ (N.closedStar (s.centroid ℝ id)).faces :=
    (K.barycentricDualBlock_closedStar_faceCentroid hs).symm ▸ htN
  apply (N.link (s.centroid ℝ id)).vertices_subset_space
  refine ⟨htN, ?_, htstar.2⟩
  intro he
  have heq : (⟨s, hs⟩ : K.faces) = ⟨t, ht⟩ :=
    K.faceCentroid_injective (Finset.mem_singleton.mp he)
  exact hne (congrArg Subtype.val heq)

omit [DecidableEq E] [Fintype K.faces] in
/-- With no common proper original coface, two retained dual
blocks meet exactly at the same original face centroid. This is
the boundary endpoint contact for the proper disk. See derivation351. -/
theorem dualBlocks_inter_eq_centroid_of_no_common_coface
    [Finite K.faces]
    (L M : SimplicialComplex ℝ E) [Fintype L.faces] [Fintype M.faces]
    (hL : L ≤ K) (hM : M ≤ K) {s : Finset E}
    (hsL : s ∈ L.faces) (hsM : s ∈ M.faces)
    (hcommon : ∀ t ∈ L.faces, t ∈ M.faces → s ⊆ t → t = s) :
    (L.barycentricDualBlock s).space ∩ (M.barycentricDualBlock s).space =
      {s.centroid ℝ id} := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, haL, haM, hxa⟩ := K.barycentricSubdivision.exists_common_face_of_mem_subcomplexes
      (L.barycentricDualBlock s) (M.barycentricDualBlock s)
      ((K.barycentricDualBlock_mono_of_subcomplex L hL s).trans
        (K.barycentricDualBlock_le s))
      ((K.barycentricDualBlock_mono_of_subcomplex M hM s).trans
        (K.barycentricDualBlock_le s)) hx
    have hverts : (a : Set E) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨t, ht, hst, hty⟩ := haL.2 y hy
      obtain ⟨u, hu, _, huy⟩ := haM.2 y hy
      have he : (⟨t, hL ht⟩ : K.faces) = ⟨u, hM hu⟩ :=
        K.faceCentroid_injective (hty.trans huy.symm)
      have htu : t = u := congrArg Subtype.val he
      have hts : t = s := hcommon t ht (htu.symm ▸ hu) hst
      exact hty.symm.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hts)
    simpa only [convexHull_singleton] using convexHull_mono hverts hxa
  · rintro x rfl
    exact ⟨(L.barycentricDualBlock s).vertices_subset_space
      (L.faceCentroid_mem_barycentricDualBlock_vertices hsL),
      (M.barycentricDualBlock s).vertices_subset_space
        (M.faceCentroid_mem_barycentricDualBlock_vertices hsM)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.TriangleFaceFlags
section
/-!
# Extending a face chain inside a triangle

Every nonempty chain of nonempty subsets of a three-element set
extends to a full vertex-edge-triangle flag. The chosen vertex is
in the smallest given face, and an existing edge is retained.
See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

namespace Finset

variable {V : Type*}

/-- A nonempty face chain in a triangle is contained in an actual
vertex-edge-triangle flag. The ambient vertex type is arbitrary.
See Hudson pp. 8--9 and M76 derivation 271. -/
theorem exists_triangle_flag {a : Finset (Finset V)} (ha : a.Nonempty)
    (hchain : ∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s)
    {t : Finset V} (ht : t.card = 3)
    (hfaces : ∀ s ∈ a, s.Nonempty ∧ s ⊆ t) :
    ∃ p e, e ⊆ t ∧ e.card = 2 ∧ p ∈ e ∧
      ∀ s ∈ a, s = {p} ∨ s = e ∨ s = t := by
  classical
  obtain ⟨m, hm, hmin⟩ := exists_minimal ha
  have hms (s : Finset V) (hs : s ∈ a) : m ⊆ s := by
    rcases hchain m hm s hs with h | h
    · exact h
    · exact hmin hs h
  obtain ⟨p, hp⟩ := (hfaces m hm).1
  have hpt : p ∈ t := (hfaces m hm).2 hp
  have hedge : ∃ e, e ⊆ t ∧ e.card = 2 ∧ p ∈ e ∧
      ∀ s ∈ a, s.card = 2 → s = e := by
    by_cases htwo : ∃ e ∈ a, e.card = 2
    · obtain ⟨e, he, hec⟩ := htwo
      refine ⟨e, (hfaces e he).2, hec, hms e he hp, ?_⟩
      intro s hs hsc
      rcases hchain s hs e he with h | h
      · exact eq_of_subset_of_card_le h (by omega)
      · exact (eq_of_subset_of_card_le h (by omega)).symm
    · obtain ⟨e, hpe, het, hec⟩ :=
        exists_subsuperset_card_eq (singleton_subset_iff.mpr hpt)
          (show ({p} : Finset V).card ≤ 2 by simp) (show 2 ≤ t.card by omega)
      refine ⟨e, het, hec, hpe (mem_singleton_self p), ?_⟩
      intro s hs hsc
      exact (htwo ⟨s, hs, hsc⟩).elim
  obtain ⟨e, het, hec, hpe, he⟩ := hedge
  refine ⟨p, e, het, hec, hpe, ?_⟩
  intro s hs
  have hpos := (hfaces s hs).1.card_pos
  have hle := card_le_card (hfaces s hs).2
  by_cases hs1 : s.card = 1
  · exact Or.inl ((eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (hms s hs hp)) (by simp [hs1])).symm)
  · by_cases hs2 : s.card = 2
    · exact Or.inr (Or.inl (he s hs hs2))
    · exact Or.inr (Or.inr (eq_of_subset_of_card_le (hfaces s hs).2 (by omega)))

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedSurfacePurity
section
/-!
# Pure triangular cofaces in a derived subdivision

A full coarse vertex-edge-triangle flag extends each fine face.
Injectivity of positive centers keeps its three vertices distinct.
See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- Every fine face in the derived subdivision of a pure
triangular complex has an actual triangular coface. No closed
surface or height assumptions are needed. See Hudson pp. 8--9
and M76 derivation 271. -/
theorem derivedSubdivision_pure_triangles
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    ∀ s ∈ (K.derivedSubdivision c hc).faces,
      ∃ t ∈ (K.derivedSubdivision c hc).faces, t.card = 3 ∧ s ⊆ t := by
  classical
  intro s hs
  obtain ⟨a, ha, hchain, rfl⟩ := (K.derivedSubdivision_faces c hc s).mp hs
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  obtain ⟨t, ht, htc, hmt⟩ := hpure m.val m.property
  have hvalues : ∀ u ∈ a.image Subtype.val, u.Nonempty ∧ u ⊆ t := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨K.nonempty_of_mem_faces i.property, (him i hi).trans hmt⟩
  obtain ⟨p, e, het, hec, hpe, hcover⟩ :=
    Finset.exists_triangle_flag (ha.image Subtype.val) (by
      intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hchain i hi j hj) htc hvalues
  have he : e ∈ K.faces := K.down_closed ht het (Finset.card_pos.mp (by omega))
  have hp : {p} ∈ K.faces := K.down_closed he
    (Finset.singleton_subset_iff.mpr hpe) (Finset.singleton_nonempty p)
  let p₀ : K.faces := ⟨{p}, hp⟩
  let e₀ : K.faces := ⟨e, he⟩
  let t₀ : K.faces := ⟨t, ht⟩
  let b : Finset K.faces := {p₀, e₀, t₀}
  have hpe₀ : p₀ ≤ e₀ := Finset.singleton_subset_iff.mpr hpe
  have het₀ : e₀ ≤ t₀ := het
  have hpt₀ : p₀ ≤ t₀ := hpe₀.trans het₀
  have hpe_ne : p₀ ≠ e₀ := by
    intro h
    have hh := congrArg (fun i : K.faces => i.val.card) h
    change ({p} : Finset E).card = e.card at hh
    simp only [Finset.card_singleton, hec] at hh
    omega
  have hpt_ne : p₀ ≠ t₀ := by
    intro h
    have hh := congrArg (fun i : K.faces => i.val.card) h
    change ({p} : Finset E).card = t.card at hh
    simp only [Finset.card_singleton, htc] at hh
    omega
  have het_ne : e₀ ≠ t₀ := by
    intro h
    have hh := congrArg (fun i : K.faces => i.val.card) h
    change e.card = t.card at hh
    omega
  have hbc : b.card = 3 := by simp [b, hpe_ne, hpt_ne, het_ne]
  have hbf : b.image c ∈ (K.derivedSubdivision c hc).faces := by
    apply (K.derivedSubdivision_faces c hc _).mpr
    refine ⟨b, Finset.insert_nonempty _ _, ?_, rfl⟩
    intro i hi j hj
    simp only [b, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl hpe₀
    · exact Or.inl hpt₀
    · exact Or.inr hpe₀
    · exact Or.inl le_rfl
    · exact Or.inl het₀
    · exact Or.inr hpt₀
    · exact Or.inr het₀
    · exact Or.inl le_rfl
  refine ⟨b.image c, hbf, ?_, Finset.image_subset_image ?_⟩
  · exact (Finset.card_image_of_injective b (K.positiveFaceCenter_injective c hc)).trans hbc
  · intro i hi
    rcases hcover i.val (Finset.mem_image.mpr ⟨i, hi, rfl⟩) with h | h | h
    · have hi₀ : i = p₀ := Subtype.ext h
      simp [b, hi₀]
    · have hi₀ : i = e₀ := Subtype.ext h
      simp [b, hi₀]
    · have hi₀ : i = t₀ := Subtype.ext h
      simp [b, hi₀]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedFaceChainIncidence
section
/-!
# Exact coface counts from derived face chains

Injective positive centers identify every fine face with its chain
of coarse faces. Along a fine edge, adding one comparable coarse
face gives exactly one triangular fine coface. See Hudson 1969,
pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- A specified finite family of positive centers is a derived
face exactly when its coarse labels form a nonempty chain. See
Hudson pp. 8--9 and M76 derivation 271. -/
theorem image_mem_derivedSubdivision_faces_iff [DecidableEq E]
    (a : Finset K.faces) :
    a.image c ∈ (K.derivedSubdivision c hc).faces ↔
      a.Nonempty ∧ ∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i := by
  classical
  rw [K.derivedSubdivision_faces c hc]
  constructor
  · rintro ⟨b, hb, hchain, hab⟩
    have h := Finset.image_injective (K.positiveFaceCenter_injective c hc) hab
    exact h.symm ▸ ⟨hb, hchain⟩
  · rintro ⟨ha, hchain⟩
    exact ⟨a, ha, hchain, rfl⟩

/-- The vertices of a derived subdivision are exactly the chosen
centers of nonempty coarse faces. See Hudson pp. 8--9 and
M76 derivation 271. -/
theorem derivedSubdivision_vertices_eq_range :
    (K.derivedSubdivision c hc).vertices = range c := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a, _, _, ha⟩ := (K.derivedSubdivision_faces c hc {x}).mp hx
    have hxa : x ∈ a.image c := ha ▸ Finset.mem_singleton_self x
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hxa
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    have hs := (K.image_mem_derivedSubdivision_faces_iff c hc {s}).mpr
      ⟨Finset.singleton_nonempty _, by
        intro i hi j hj
        have hi' := Finset.mem_singleton.mp hi
        have hj' := Finset.mem_singleton.mp hj
        subst i
        subst j
        exact Or.inl le_rfl⟩
    change {c s} ∈ (K.derivedSubdivision c hc).faces
    simpa only [Finset.image_singleton] using hs

/-- Triangular cofaces of a derived edge are counted by the
distinct coarse faces comparable with both its strict-chain
labels. This count requires no surface hypotheses. See Hudson
pp. 8--9 and M76 derivation 271. -/
theorem ncard_derived_edge_cofaces [DecidableEq E]
    {s t : K.faces} (hst : s < t) :
    {b : Finset E | b ∈ (K.derivedSubdivision c hc).faces ∧
        b.card = 3 ∧ {c s, c t} ⊆ b}.ncard =
      {u : K.faces | u ≠ s ∧ u ≠ t ∧
        (u ≤ s ∨ s ≤ u) ∧ (u ≤ t ∨ t ≤ u)}.ncard := by
  classical
  let J := K.derivedSubdivision c hc
  let C : Set K.faces := {u | u ≠ s ∧ u ≠ t ∧
    (u ≤ s ∨ s ≤ u) ∧ (u ≤ t ∨ t ≤ u)}
  have hcinj := K.positiveFaceCenter_injective c hc
  have hcsct : c s ≠ c t := fun h => hst.ne (hcinj h)
  have himage (u : K.faces) : ({s, t, u} : Finset K.faces).image c =
      ({c s, c t} : Finset E) ∪ {c u} := by
    ext z
    simp only [Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hlink : (J.faceLink {c s, c t}).vertices = c '' C := by
    ext x
    constructor
    · intro hx
      have hxJ : x ∈ J.vertices := hx.1
      obtain ⟨u, rfl⟩ := (K.derivedSubdivision_vertices_eq_range c hc).subset hxJ
      have hnot : c u ∉ ({c s, c t} : Finset E) :=
        Finset.disjoint_singleton_right.mp hx.2.1
      have hus : u ≠ s := by
        intro h
        subst u
        exact hnot (Finset.mem_insert_self _ _)
      have hut : u ≠ t := by
        intro h
        subst u
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hface : ({s, t, u} : Finset K.faces).image c ∈ J.faces := by
        rw [himage]
        exact hx.2.2
      have hchain := (K.image_mem_derivedSubdivision_faces_iff c hc _).mp hface |>.2
      exact ⟨u, ⟨hus, hut, hchain u (by simp) s (by simp),
        hchain u (by simp) t (by simp)⟩, rfl⟩
    · rintro ⟨u, ⟨hus, hut, hsu, htu⟩, rfl⟩
      refine ⟨?_, Finset.disjoint_singleton_right.mpr ?_, ?_⟩
      · exact (K.derivedSubdivision_vertices_eq_range c hc).superset ⟨u, rfl⟩
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hus (hcinj h)
        · exact hut (hcinj (Finset.mem_singleton.mp h))
      · have hface : ({s, t, u} : Finset K.faces).image c ∈ J.faces := by
          apply (K.image_mem_derivedSubdivision_faces_iff c hc _).mpr
          refine ⟨Finset.insert_nonempty _ _, ?_⟩
          intro i hi j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
          · exact Or.inl le_rfl
          · exact Or.inl hst.le
          · exact hsu.symm
          · exact Or.inr hst.le
          · exact Or.inl le_rfl
          · exact htu.symm
          · exact hsu
          · exact htu
          · exact Or.inl le_rfl
        rwa [himage] at hface
  have hcount := J.ncard_faceLink_vertices_eq_cofaces {c s, c t}
  rw [Finset.card_pair hcsct] at hcount
  rw [← hcount, hlink, ncard_image_of_injective _ hcinj]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SurfaceFaceChainCount
section
/-!
# The two completions of a surface face chain

A strict two-face chain in a triangular surface misses exactly one
of the ranks one, two and three. Its completions are respectively
the vertices of an edge, the two intervening edges, or the two
triangular cofaces of an edge. See Hudson 1969, pp. 8--9 and
M76 derivation 271.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- A strict two-face chain in a complex of dimension at most
two with paired edge cofaces has exactly two distinct comparable
face extensions. No geometric realization or finiteness is needed.
See Hudson pp. 8--9 and M76 derivation 271. -/
theorem ncard_surface_face_chain_extensions (K : SimplicialComplex 𝕜 E)
    (hbound : ∀ u ∈ K.faces, u.card ≤ 3)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ e ⊆ u}.ncard = 2)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊂ t) :
    {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
      (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)}.ncard = 2 := by
  classical
  have hscpos := (K.nonempty_of_mem_faces hs).card_pos
  have hstc := Finset.card_lt_card hst
  have htcle := hbound t ht
  have hneq (u v : Finset E) (h : u ≠ v) (hc : u ⊆ v ∨ v ⊆ u) :
      u.card ≠ v.card := by
    intro heq
    rcases hc with huv | hvu
    · exact h (Finset.eq_of_subset_of_card_le huv heq.symm.le)
    · exact h (Finset.eq_of_subset_of_card_le hvu heq.le).symm
  have hranks : (s.card = 1 ∧ t.card = 2) ∨
      (s.card = 1 ∧ t.card = 3) ∨ (s.card = 2 ∧ t.card = 3) := by omega
  rcases hranks with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
  · have heq : {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
        (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)} =
        {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ t ⊆ u} := by
      ext u
      constructor
      · rintro ⟨hu, hus, hut, hsu, htu⟩
        have hpos := (K.nonempty_of_mem_faces hu).card_pos
        have hle := hbound u hu
        have hns := hneq u s hus hsu
        have hnt := hneq u t hut htu
        have huc : u.card = 3 := by omega
        refine ⟨hu, huc, ?_⟩
        rcases htu with h | h
        · have hh := Finset.card_le_card h
          omega
        · exact h
      · rintro ⟨hu, huc, htu⟩
        refine ⟨hu, ?_, ?_, Or.inr (hst.subset.trans htu), Or.inr htu⟩
        · intro h
          have hh := congrArg Finset.card h
          omega
        · intro h
          have hh := congrArg Finset.card h
          omega
    rw [heq]
    exact hcofaces t ht htc
  · have heq : {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
        (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)} =
        ((t.powersetCard 2).filter (s ⊆ ·) : Set (Finset E)) := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hu, hus, hut, hsu, htu⟩
        have hpos := (K.nonempty_of_mem_faces hu).card_pos
        have hle := hbound u hu
        have hns := hneq u s hus hsu
        have hnt := hneq u t hut htu
        have huc : u.card = 2 := by omega
        have hut' : u ⊆ t := by
          rcases htu with h | h
          · exact h
          · have hh := Finset.card_le_card h
            omega
        have hsu' : s ⊆ u := by
          rcases hsu with h | h
          · have hh := Finset.card_le_card h
            omega
          · exact h
        exact ⟨⟨hut', huc⟩, hsu'⟩
      · rintro ⟨⟨hut, huc⟩, hsu⟩
        refine ⟨K.down_closed ht hut (Finset.card_pos.mp (by omega)),
          ?_, ?_, Or.inr hsu, Or.inl hut⟩
        · intro h
          have hh := congrArg Finset.card h
          omega
        · intro h
          have hh := congrArg Finset.card h
          omega
    rw [heq, ncard_coe_finset,
      Finset.card_filter_powersetCard_subset s t 2 hst.subset (by omega), hsc, htc]
    decide
  · have heq : {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
        (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)} =
        (s.powersetCard 1 : Set (Finset E)) := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hu, hus, hut, hsu, htu⟩
        have hpos := (K.nonempty_of_mem_faces hu).card_pos
        have hle := hbound u hu
        have hns := hneq u s hus hsu
        have hnt := hneq u t hut htu
        have huc : u.card = 1 := by omega
        refine ⟨?_, huc⟩
        rcases hsu with h | h
        · exact h
        · have hh := Finset.card_le_card h
          omega
      · rintro ⟨hus, huc⟩
        refine ⟨K.down_closed hs hus (Finset.card_pos.mp (by omega)),
          ?_, ?_, Or.inl hus, Or.inl (hus.trans hst.subset)⟩
        · intro h
          have hh := congrArg Finset.card h
          omega
        · intro h
          have hh := congrArg Finset.card h
          omega
    rw [heq, ncard_coe_finset, Finset.card_powersetCard, hsc]
    decide

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedSurfaceIncidence
section
/-!
# Paired edge cofaces in the actual derived surface

Every fine edge has a unique strict pair of coarse face labels.
The two possible chain completions give its two actual triangular
cofaces. See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- A derived subdivision preserves exactly two triangular
cofaces at every edge of a complex of dimension at most two.
Purity is handled separately. See Hudson pp. 8--9 and
M76 derivation 271. -/
theorem derivedSubdivision_two_triangle_cofaces
    (hbound : ∀ u ∈ K.faces, u.card ≤ 3)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ e ⊆ u}.ncard = 2) :
    ∀ e ∈ (K.derivedSubdivision c hc).faces, e.card = 2 →
      {u : Finset E | u ∈ (K.derivedSubdivision c hc).faces ∧
        u.card = 3 ∧ e ⊆ u}.ncard = 2 := by
  classical
  have hcount (s t : K.faces) (hst : s < t) :
      {u : Finset E | u ∈ (K.derivedSubdivision c hc).faces ∧
        u.card = 3 ∧ {c s, c t} ⊆ u}.ncard = 2 := by
    rw [K.ncard_derived_edge_cofaces c hc hst]
    have hraw : {u : K.faces | u ≠ s ∧ u ≠ t ∧
        (u ≤ s ∨ s ≤ u) ∧ (u ≤ t ∨ t ≤ u)}.ncard =
        {u : Finset E | u ∈ K.faces ∧ u ≠ s.val ∧ u ≠ t.val ∧
          (u ⊆ s.val ∨ s.val ⊆ u) ∧ (u ⊆ t.val ∨ t.val ⊆ u)}.ncard := by
      apply ncard_congr (fun u _ => u.val)
      · rintro u ⟨hus, hut, hsu, htu⟩
        exact ⟨u.property, fun h => hus (Subtype.ext h),
          fun h => hut (Subtype.ext h), hsu, htu⟩
      · intro u v _ _ h
        exact Subtype.ext h
      · rintro u ⟨hu, hus, hut, hsu, htu⟩
        refine ⟨⟨u, hu⟩, ⟨?_, ?_, hsu, htu⟩, rfl⟩
        · intro h
          exact hus (congrArg Subtype.val h)
        · intro h
          exact hut (congrArg Subtype.val h)
    rw [hraw]
    exact K.ncard_surface_face_chain_extensions hbound hcofaces s.property t.property hst
  intro e he hec
  obtain ⟨a, _, hchain, rfl⟩ := (K.derivedSubdivision_faces c hc e).mp he
  have hac : a.card = 2 :=
    (Finset.card_image_of_injective a (K.positiveFaceCenter_injective c hc)).symm.trans hec
  obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp hac
  have hcomp := hchain s (by simp) t (by simp)
  simp only [Finset.image_insert, Finset.image_singleton]
  rcases hcomp with h | h
  · exact hcount s t (lt_iff_le_not_ge.mpr ⟨h, fun h' => hst (le_antisymm h h')⟩)
  · rw [Finset.pair_comm]
    exact hcount t s (lt_iff_le_not_ge.mpr ⟨h, fun h' => hst (le_antisymm h' h)⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedVertexLinkFaces
section
/-!
# Original vertex links as chains of coarse link faces

Insertion of the original vertex identifies a coarse link face
with a proper incident coarse face. Erasing that vertex is the
inverse. These maps identify all chains in the actual derived
vertex link. See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- The actual derived link at an original vertex consists
exactly of the chains of coarse link faces, labelled by the
centers after inserting that vertex. See Hudson pp. 8--9 and
M76 derivation 271. -/
theorem derivedSubdivision_link_faces {p : E} (hp : {p} ∈ K.faces) (f : Finset E) :
    f ∈ ((K.derivedSubdivision c hc).link p).faces ↔
      ∃ a : Finset (K.link p).faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        f = a.image (fun s => c ⟨insert p s.val, s.property.2.2⟩) := by
  classical
  let d : (K.link p).faces → E := fun s => c ⟨insert p s.val, s.property.2.2⟩
  have hcp : c ⟨{p}, hp⟩ = p := K.positiveFaceCenter_singleton c hc hp
  constructor
  · intro hf
    obtain ⟨b, hb, hchain, hfb, hall⟩ :=
      (K.derivedSubdivision_closedStar_faces c hc hp f).mp ⟨hf.1, hf.2.2⟩
    have herase (i : K.faces) (hi : i ∈ b) : i.val.erase p ∈ (K.link p).faces := by
      have hnot : i.val ≠ {p} := by
        intro h
        apply hf.2.1
        rw [hfb]
        exact Finset.mem_image.mpr ⟨i, hi,
          (congrArg c (show i = ⟨{p}, hp⟩ from Subtype.ext h)).trans hcp⟩
      have hne : (i.val.erase p).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        apply hnot
        rw [← Finset.insert_erase (hall i hi), he]
        rfl
      refine ⟨K.down_closed i.property (Finset.erase_subset _ _) hne,
        Finset.notMem_erase _ _, ?_⟩
      simpa only [Finset.insert_erase (hall i hi)] using i.property
    let er : b → (K.link p).faces := fun i => ⟨i.val.val.erase p, herase i.val i.property⟩
    have hcenter (i : b) : d (er i) = c i.val := by
      apply congrArg c
      apply Subtype.ext
      exact Finset.insert_erase (hall i.val i.property)
    refine ⟨b.attach.image er, hb.attach.image er, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
      rcases hchain u.val u.property v.val v.property with h | h
      · exact Or.inl (Finset.erase_subset_erase p h)
      · exact Or.inr (Finset.erase_subset_erase p h)
    · change f = (b.attach.image er).image d
      rw [hfb]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨er ⟨i, hi⟩,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        exact (hcenter ⟨i, hi⟩).trans hix
      · intro hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr ⟨i.val, i.property, (hcenter i).symm.trans hjx⟩
  · rintro ⟨a, ha, hchain, rfl⟩
    let ins : (K.link p).faces → K.faces := fun i => ⟨insert p i.val, i.property.2.2⟩
    have hstar : a.image d ∈ ((K.derivedSubdivision c hc).closedStar p).faces := by
      apply (K.derivedSubdivision_closedStar_faces c hc hp _).mpr
      refine ⟨a.image ins, ha.image ins, ?_, ?_, ?_⟩
      · intro i hi j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        rcases hchain u hu v hv with h | h
        · exact Or.inl (Finset.insert_subset_insert p h)
        · exact Or.inr (Finset.insert_subset_insert p h)
      · rw [Finset.image_image]
        rfl
      · intro i hi
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_insert_self _ _
    refine ⟨hstar.1, ?_, hstar.2⟩
    intro h
    obtain ⟨i, _, hip⟩ := Finset.mem_image.mp h
    have heq : insert p i.val = {p} :=
      congrArg Subtype.val ((K.positiveFaceCenter_injective c hc) (hip.trans hcp.symm))
    obtain ⟨q, hq⟩ := (K.link p).nonempty_of_mem_faces i.property
    have hqp : q = p := Finset.mem_singleton.mp
      (heq ▸ Finset.mem_insert_of_mem hq)
    exact i.property.2.1 (hqp ▸ hq)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.OrderComplexMapImage
section
/-!
# Face order-complex range and connectedness

The existing finite flag image theorem identifies positive
face-center realization with the entire original complex. The
geometric flag homeomorphism then transfers connectedness.
See Hudson 1969, pp. 8--9 and M76 derivation 271.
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

include hc in
/-- Positive centers map the entire face order-complex onto the
original geometric carrier. See Hudson pp. 8--9 and
M76 derivation 271. -/
theorem range_faceOrderComplexMap :
    range (finiteOrderComplexMap K.faces c) = K.space := by
  classical
  rw [← K.derivedSubdivision_space c hc]
  ext x
  rw [mem_range_finiteOrderComplexMap_iff]
  simp only [← Finset.coe_image]
  constructor
  · rintro ⟨a, ha, hchain, hx⟩
    exact convexHull_subset_space
      ((K.derivedSubdivision_faces c hc _).mpr ⟨a, ha, hchain, rfl⟩) hx
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hchain, rfl⟩ := (K.derivedSubdivision_faces c hc s).mp hs
    exact ⟨a, ha, hchain, hxs⟩

include c hc in
/-- A connected finite geometric carrier has a connected
face order-complex carrier. Positive centers give the actual
homeomorphism. See Hudson pp. 8--9 and M76 derivation 271. -/
theorem isConnected_faceOrderComplex (hconn : IsConnected K.space) :
    IsConnected (finiteOrderComplex K.faces).space := by
  let e := geometricFlagHomeomorphRange K Subtype.val (fun s => s.property)
    (fun _ _ => Iff.rfl) c hc
  have hconn' : IsConnected (range (finiteOrderComplexMap K.faces c)) := by
    rwa [K.range_faceOrderComplexMap c hc]
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hconn'))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedVertexLinkConnected
section
/-!
# Connected original vertex links after derived subdivision

The actual derived link is the continuous image of the coarse
link's face order-complex. The latter is homeomorphic to the
coarse link carrier. No purity or height condition is involved.
See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

open PoincareMT.Proofs.M02.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- The entire derived link is the range of the coarse link's
continuous flag map with inserted-vertex centers. See Hudson
pp. 8--9 and M76 derivation 271. -/
theorem derived_link_space_eq_flag_range {p : E} (hp : {p} ∈ K.faces)
    [Fintype (K.link p).faces] :
    ((K.derivedSubdivision c hc).link p).space =
      range (finiteOrderComplexMap (K.link p).faces
        (fun s => c ⟨insert p s.val, s.property.2.2⟩)) := by
  classical
  ext x
  rw [mem_range_finiteOrderComplexMap_iff]
  simp only [← Finset.coe_image]
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hchain, rfl⟩ := (K.derivedSubdivision_link_faces c hc hp f).mp hf
    exact ⟨a, ha, hchain, hxf⟩
  · rintro ⟨a, ha, hchain, hx⟩
    exact convexHull_subset_space
      ((K.derivedSubdivision_link_faces c hc hp _).mpr ⟨a, ha, hchain, rfl⟩) hx

/-- Connectedness of an original vertex link is preserved by
derived subdivision. The proof uses its actual geometric
carrier, not assumed graph connectedness. See Hudson pp. 8--9
and M76 derivation 271. -/
theorem isConnected_derived_original_vertex_link {p : E} (hp : {p} ∈ K.faces)
    (hconn : IsConnected (K.link p).space) :
    IsConnected ((K.derivedSubdivision c hc).link p).space := by
  classical
  let : Fintype (K.link p).faces :=
    (finite_link_faces (Set.toFinite K.faces) p).fintype
  let cL : (K.link p).faces → E := fun s => c ⟨s.val, s.property.1⟩
  have hcL : ∀ s : (K.link p).faces, ∃ w : E → ℝ,
      (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
        (∑ v ∈ s.val, w v • v) = cL s := fun s => hc ⟨s.val, s.property.1⟩
  let : ConnectedSpace (finiteOrderComplex (K.link p).faces).space :=
    isConnected_iff_connectedSpace.mp
      ((K.link p).isConnected_faceOrderComplex cL hcL hconn)
  rw [K.derived_link_space_eq_flag_range c hc hp]
  exact isConnected_range (finiteOrderComplexMap (K.link p).faces _).continuous

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedStarLinks
section
/-!
# Shared derived stars lie in their links

The closed stars of nonadjacent vertices intersect inside both
links. Distinct original vertices are nonadjacent after derived
subdivision, since their singleton faces are incomparable.
See Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Nonadjacent closed stars meet only in their links. The
common face omits both vertices, since either insertion
would otherwise contain their edge. See Hudson pp. 8--9
and M76 derivation 271. -/
theorem closedStars_inter_subset_links (K : SimplicialComplex ℝ E)
    {p q : E} (hno : {p, q} ∉ K.faces) :
    (K.closedStar p).space ∩ (K.closedStar q).space ⊆
      (K.link p).space ∩ (K.link q).space := by
  intro x hx
  obtain ⟨t, htp, htq, hxt⟩ :=
    K.exists_common_face_of_mem_subcomplexes (K.closedStar p) (K.closedStar q)
      (fun _ h => h.1) (fun _ h => h.1) hx
  have hp : p ∉ t := by
    intro hp
    apply hno
    apply K.down_closed htq.2 _ (Finset.insert_nonempty p {q})
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_of_mem hp,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self q t)⟩
  have hq : q ∉ t := by
    intro hq
    apply hno
    apply K.down_closed htp.2 _ (Finset.insert_nonempty p {q})
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_self p t,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hq)⟩
  exact ⟨(K.link p).convexHull_subset_space ⟨htp.1, hp, htp.2⟩ hxt,
    (K.link q).convexHull_subset_space ⟨htq.1, hq, htq.2⟩ hxt⟩

variable (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- Distinct original vertices never span a derived edge:
their singleton coarse faces cannot belong to one chain.
See Hudson pp. 8--9 and M76 derivation 271. -/
theorem pair_not_mem_derivedSubdivision_faces {p q : E}
    (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) (hpq : p ≠ q) :
    {p, q} ∉ (K.derivedSubdivision c hc).faces := by
  classical
  intro he
  obtain ⟨a, _, hchain, ha⟩ := (K.derivedSubdivision_faces c hc _).mp he
  let p₀ : K.faces := ⟨{p}, hp⟩
  let q₀ : K.faces := ⟨{q}, hq⟩
  have hcp : c p₀ = p := K.positiveFaceCenter_singleton c hc hp
  have hcq : c q₀ = q := K.positiveFaceCenter_singleton c hc hq
  have hinj := K.positiveFaceCenter_injective c hc
  have hp₀ : p₀ ∈ a := by
    have hmem : c p₀ ∈ a.image c := by rw [hcp, ← ha]; simp
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hmem
    exact hinj hip ▸ hi
  have hq₀ : q₀ ∈ a := by
    have hmem : c q₀ ∈ a.image c := by rw [hcq, ← ha]; simp
    obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hmem
    exact hinj hiq ▸ hi
  rcases hchain p₀ hp₀ q₀ hq₀ with h | h
  · exact hpq (Finset.mem_singleton.mp (h (Finset.mem_singleton_self p)))
  · exact hpq (Finset.mem_singleton.mp (h (Finset.mem_singleton_self q))).symm

/-- The full overlap of distinct original-vertex derived
stars belongs to both actual links. See Hudson pp. 8--9
and M76 derivation 271. -/
theorem derived_closedStars_inter_subset_links {p q : E}
    (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) (hpq : p ≠ q) :
    ((K.derivedSubdivision c hc).closedStar p).space ∩
        ((K.derivedSubdivision c hc).closedStar q).space ⊆
      ((K.derivedSubdivision c hc).link p).space ∩
        ((K.derivedSubdivision c hc).link q).space :=
  (K.derivedSubdivision c hc).closedStars_inter_subset_links
    (K.pair_not_mem_derivedSubdivision_faces c hc hp hq hpq)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricSurfaceIncidence
section
/-!
# Surface incidence for the actual barycentric subdivision

The actual centroid subdivision preserves pure triangular
cofaces, paired edge cofaces and connected original vertex links.
Distinct original stars meet inside their links. See Hudson 1969,
pp. 8--9, Alexander 1924, pp. 6--8 and M76 derivation 271.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Barycentric subdivision preserves pure triangular cofaces.
See Hudson pp. 8--9 and M76 derivation 271. -/
theorem barycentricSubdivision_pure_triangles
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    ∀ s ∈ K.barycentricSubdivision.faces,
      ∃ t ∈ K.barycentricSubdivision.faces, t.card = 3 ∧ s ⊆ t := by
  unfold barycentricSubdivision
  exact K.derivedSubdivision_pure_triangles _ _ hpure

/-- Barycentric subdivision preserves paired triangular
cofaces at every edge. See Hudson pp. 8--9 and derivation 271. -/
theorem barycentricSubdivision_two_triangle_cofaces
    (hbound : ∀ u ∈ K.faces, u.card ≤ 3)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ e ⊆ u}.ncard = 2) :
    ∀ e ∈ K.barycentricSubdivision.faces, e.card = 2 →
      {u : Finset E | u ∈ K.barycentricSubdivision.faces ∧
        u.card = 3 ∧ e ⊆ u}.ncard = 2 := by
  unfold barycentricSubdivision
  exact K.derivedSubdivision_two_triangle_cofaces _ _ hbound hcofaces

/-- Every original vertex remains a vertex after barycentric
subdivision. See Hudson pp. 8--9 and M76 derivation 271. -/
theorem vertices_subset_barycentricSubdivision_vertices :
    K.vertices ⊆ K.barycentricSubdivision.vertices := by
  intro p hp
  unfold barycentricSubdivision
  rw [K.derivedSubdivision_vertices_eq_range]
  exact ⟨⟨{p}, hp⟩, Finset.centroid_singleton ℝ id p⟩

variable [DecidableEq E]

/-- The actual original-vertex link stays connected under
barycentric subdivision. See Hudson pp. 8--9 and derivation 271. -/
theorem isConnected_barycentric_original_vertex_link {p : E}
    (hp : {p} ∈ K.faces) (hconn : IsConnected (K.link p).space) :
    IsConnected (K.barycentricSubdivision.link p).space := by
  unfold barycentricSubdivision
  exact K.isConnected_derived_original_vertex_link _ _ hp hconn

/-- Shared original-vertex barycentric stars lie in both
literal links. See Hudson pp. 8--9 and M76 derivation 271. -/
theorem barycentric_closedStars_inter_subset_links {p q : E}
    (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) (hpq : p ≠ q) :
    (K.barycentricSubdivision.closedStar p).space ∩
        (K.barycentricSubdivision.closedStar q).space ⊆
      (K.barycentricSubdivision.link p).space ∩
        (K.barycentricSubdivision.link q).space := by
  unfold barycentricSubdivision
  exact K.derived_closedStars_inter_subset_links _ _ hp hq hpq

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.SurfaceDualBlockIncidence
section
/-!
# Complete carrier and rim equations for surface dual blocks

The original vertex blocks cover the whole carrier. A vertex block's entire
derived link is the union of the dual intervals of incident edges; maximal
face blocks are literal centroid singletons. These are geometric carrier
equalities used by the actual disk induction in Putman, Theorem 5.1,
pp. 15--16, and M76 Dehn derivation 021, section 3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

omit [DecidableEq E] in
/-- All actual original vertex dual blocks cover precisely the original
carrier. No manifold or purity premise is required. See Dehn 021, section 3. -/
theorem iUnion_vertex_dualBlocks_space :
    (⋃ p ∈ K.vertices, (K.barycentricDualBlock {p}).space) = K.space := by
  rw [← K.barycentricNeighborhood_space_eq_iUnion_dualBlocks K]
  apply Subset.antisymm
  · exact (space_subset_of_le (K.barycentricNeighborhood_le K)).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  · exact K.space_subset_barycentricNeighborhood (L := K) le_rfl

omit [DecidableEq E] in
/-- An actual maximal-face dual block is its own centroid singleton.
This retains the original centroid, not only the cardinality of the block.
See Hudson pp. 8--9 and Dehn derivation 021, section 3. -/
theorem barycentricDualBlock_space_eq_centroid_of_maximal
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    (K.barycentricDualBlock s).space = {s.centroid ℝ id} := by
  simpa only [inter_self] using K.dualBlocks_inter_eq_centroid_of_no_common_coface
    K K le_rfl le_rfl hs hs (fun t ht _ hst => hmax t ht hst)

/-- Two original vertex blocks meet in the entire actual edge block.
The equality includes all geometric points of the common interval.
See Dehn derivation 021, section 2. -/
theorem vertex_dualBlocks_space_inter (p q : E) :
    (K.barycentricDualBlock {p}).space ∩ (K.barycentricDualBlock {q}).space =
      (K.barycentricDualBlock {p, q}).space := by
  simpa only [Finset.singleton_union] using K.barycentricDualBlock_space_inter {p} {q}

/-- An incident edge's entire dual block lies in both complete vertex rims.
See Hudson pp. 58--63 and Dehn derivation 021, section 2. -/
theorem dualEdge_space_subset_vertex_links {p q : E}
    (hp : p ∈ K.vertices) (hq : q ∈ K.vertices) (hpq : p ≠ q) :
    (K.barycentricDualBlock {p, q}).space ⊆
      (K.barycentricSubdivision.link p).space ∩
        (K.barycentricSubdivision.link q).space := by
  rw [← K.vertex_dualBlocks_space_inter p q,
    K.barycentricDualBlock_singleton_eq_closedStar hp,
    K.barycentricDualBlock_singleton_eq_closedStar hq]
  exact K.barycentric_closedStars_inter_subset_links hp hq hpq

/-- The whole rim of an original vertex dual block is exactly the union of
the complete dual blocks of its incident edges. This is an equality of
geometric carriers, including every edge-block endpoint. See Dehn 021, section 3. -/
theorem barycentric_vertex_link_space_eq_iUnion_dualEdges
    {p : E} (hp : p ∈ K.vertices) :
    (K.barycentricSubdivision.link p).space =
      ⋃ q ∈ {q : E | q ≠ p ∧ ({p, q} : Finset E) ∈ K.faces},
        (K.barycentricDualBlock {p, q}).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
    have hstar : f ∈ (K.barycentricSubdivision.closedStar p).faces :=
      ⟨hf.1, hf.2.2⟩
    have hdual : f ∈ (K.barycentricDualBlock {p}).faces := by
      rwa [K.barycentricDualBlock_singleton_eq_closedStar hp]
    obtain ⟨a, ha, hfaces, hchain, hfa⟩ :=
      (K.barycentricSubdivision_faces_of_face_chains f).mp hf.1
    have hpa (t : Finset E) (ht : t ∈ a) : p ∈ t := by
      have hct : t.centroid ℝ id ∈ f :=
        hfa.symm ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩
      obtain ⟨u, hu, hpu, hut⟩ := hdual.2 _ hct
      have he : (⟨u, hu⟩ : K.faces) = ⟨t, hfaces t ht⟩ :=
        K.faceCentroid_injective hut
      have hut' : u = t := congrArg Subtype.val he
      rw [← hut']
      exact hpu (Finset.mem_singleton_self p)
    obtain ⟨s, hs, hmin⟩ := a.exists_min_image Finset.card ha
    have hst (t : Finset E) (ht : t ∈ a) : s ⊆ t := by
      rcases hchain s hs t ht with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).symm.subset
    have hnsub : ¬s ⊆ ({p} : Finset E) := by
      intro hsub
      have heq : s = {p} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hpa s hs))
      apply hf.2.1
      have hcs : s.centroid ℝ id ∈ f :=
        hfa.symm ▸ Finset.mem_image.mpr ⟨s, hs, rfl⟩
      simpa only [heq, Finset.centroid_singleton, id_eq] using hcs
    obtain ⟨q, hqs, hqp⟩ := Finset.not_subset.mp hnsub
    have hqp' : q ≠ p := by simpa only [Finset.mem_singleton] using hqp
    have hedge : ({p, q} : Finset E) ∈ K.faces :=
      K.down_closed (hfaces s hs)
        (Finset.insert_subset (hpa s hs) (Finset.singleton_subset_iff.mpr hqs))
        (Finset.insert_nonempty p {q})
    refine mem_iUnion₂.mpr ⟨q, ⟨hqp', hedge⟩,
      (K.barycentricDualBlock {p, q}).convexHull_subset_space ⟨hf.1, ?_⟩ hxf⟩
    intro y hy
    obtain ⟨t, ht, hty⟩ := Finset.mem_image.mp (hfa ▸ hy)
    exact ⟨t, hfaces t ht,
      Finset.insert_subset (hpa t ht) (Finset.singleton_subset_iff.mpr (hst t ht hqs)), hty⟩
  · intro x hx
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp hx
    have hqK : q ∈ K.vertices :=
      K.face_subset_vertices hq.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    exact (K.dualEdge_space_subset_vertex_links hp hqK (Ne.symm hq.1) hx).1

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.DualBlockUnionBoundary
section
/-!
# The whole outer mark of a union of actual vertex blocks

Keep the blocks indexed by the actual original vertices. The complementary
union determines the complete outer mark, and adjoining a block removes
exactly the open attaching interval when its contact with the remaining
blocks is its endpoint set. See Putman, Theorem 5.1, pp. 15--16, and
M76 Dehn derivation 021, sections 3--5.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The union of the literal original vertex blocks over the selected
actual vertices. See Dehn derivation 021, section 3. -/
noncomputable def vertexDualUnion (S : Set K.vertices) : Set E :=
  ⋃ p ∈ S, (K.barycentricDualBlock {p.val}).space

/-- The whole interface with the complementary actual vertex blocks.
See Dehn derivation 021, section 3. -/
noncomputable def vertexDualRim (S : Set K.vertices) : Set E :=
  K.vertexDualUnion S ∩ K.vertexDualUnion Sᶜ

/-- Unions of selected vertices retain the exact union of their blocks.
See Dehn derivation 021, section 3. -/
theorem vertexDualUnion_union (S T : Set K.vertices) :
    K.vertexDualUnion (S ∪ T) = K.vertexDualUnion S ∪ K.vertexDualUnion T := by
  ext x
  simp only [vertexDualUnion, mem_iUnion, mem_union]
  aesop

/-- A singleton selection gives its entire original vertex block.
See Dehn derivation 021, section 3. -/
theorem vertexDualUnion_singleton (p : K.vertices) :
    K.vertexDualUnion {p} = (K.barycentricDualBlock {p.val}).space := by
  ext x
  simp [vertexDualUnion]

/-- The selected whole vertex set gives the entire unchanged carrier.
See Dehn derivation 021, section 3. -/
theorem vertexDualUnion_univ : K.vertexDualUnion univ = K.space := by
  rw [← K.iUnion_vertex_dualBlocks_space]
  ext x
  constructor
  · intro hx
    obtain ⟨p, _, hp⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨p.val, p.property, hp⟩
  · intro hx
    obtain ⟨p, hpK, hp⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨⟨p, hpK⟩, mem_univ _, hp⟩

/-- Adding one selected vertex adjoins its whole original block.
See Dehn derivation 021, section 5. -/
theorem vertexDualUnion_insert (S : Set K.vertices) (p : K.vertices) :
    K.vertexDualUnion (insert p S) =
      (K.barycentricDualBlock {p.val}).space ∪ K.vertexDualUnion S := by
  rw [← singleton_union, K.vertexDualUnion_union, K.vertexDualUnion_singleton]

variable [DecidableEq E]

/-- A singleton's whole complementary-block interface is precisely its
entire original derived link. See Dehn derivation 021, section 3. -/
theorem vertexDualRim_singleton (p : K.vertices) :
    K.vertexDualRim {p} = (K.barycentricSubdivision.link p.val).space := by
  rw [vertexDualRim, K.vertexDualUnion_singleton]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨q, hqp, hxq⟩ := mem_iUnion₂.mp hx.2
    have hpq : p.val ≠ q.val := by
      intro h
      exact hqp (mem_singleton_iff.mpr (Subtype.ext h.symm))
    have hxe := (K.vertex_dualBlocks_space_inter p.val q.val).subset ⟨hx.1, hxq⟩
    exact (K.dualEdge_space_subset_vertex_links p.property q.property hpq hxe).1
  · intro x hx
    rw [K.barycentric_vertex_link_space_eq_iUnion_dualEdges p.property] at hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hqK : q ∈ K.vertices :=
      K.face_subset_vertices hq.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hpair := (K.vertex_dualBlocks_space_inter p.val q).symm.subset hxq
    refine ⟨hpair.1, mem_iUnion₂.mpr ⟨⟨q, hqK⟩, ?_, hpair.2⟩⟩
    intro h
    exact hq.1 (congrArg Subtype.val (mem_singleton_iff.mp h))

/-- The full interface after adjoining a vertex block is the two previous
rims with exactly the open attachment removed. The endpoint set is supplied
by the actual contact with all remaining blocks. See Dehn 021, section 5. -/
theorem vertexDualRim_insert_of_contact
    {S : Set K.vertices} {p : K.vertices} (hp : p ∉ S) {I Q : Set E}
    (hinter : K.vertexDualUnion S ∩ (K.barycentricDualBlock {p.val}).space = I)
    (hcontact : I ∩ K.vertexDualUnion (insert p S)ᶜ = Q) :
    K.vertexDualRim (insert p S) =
      (K.vertexDualRim S ∪ (K.barycentricSubdivision.link p.val).space) \ (I \ Q) := by
  have hrest : Sᶜ = insert p (insert p S)ᶜ := by
    ext v
    simp only [mem_compl_iff, mem_insert_iff]
    by_cases hv : v = p
    · subst v
      tauto
    · tauto
  have hother : ({p}ᶜ : Set K.vertices) = S ∪ (insert p S)ᶜ := by
    ext v
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_insert_iff]
    by_cases hv : v = p
    · subst v
      tauto
    · tauto
  rw [← K.vertexDualRim_singleton p]
  unfold vertexDualRim
  rw [hrest, hother]
  simp only [K.vertexDualUnion_insert, K.vertexDualUnion_singleton,
    K.vertexDualUnion_union]
  ext x
  have hi : x ∈ I ↔
      x ∈ K.vertexDualUnion S ∧ x ∈ (K.barycentricDualBlock {p.val}).space := by
    rw [← hinter]
    rfl
  have hq : x ∈ Q ↔ x ∈ I ∧ x ∈ K.vertexDualUnion (insert p S)ᶜ := by
    rw [← hcontact]
    rfl
  simp only [mem_inter_iff, mem_union, mem_sdiff]
  tauto

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.SurfaceDualEdgeGeometry
section
/-!
# Actual dual intervals and their complete third-block contact

The two original triangle cofaces determine both endpoints of an edge's
entire dual interval. Its intersection with all other vertex blocks is
exactly those two endpoints. This is the full attaching-rim invariant for
Putman's tree neighborhoods, Theorem 5.1, pp. 15--16; see M76 Dehn
derivation 021, sections 2--3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The complete dual interval meets all other original vertex blocks
exactly at its two actual triangle-coface centroids. The proof uses triple
dual intersections and the original face bound. See Dehn 021, section 3. -/
theorem dualEdge_inter_other_vertex_blocks
    (hbound : ∀ v ∈ K.faces, v.card ≤ 3)
    {p q : E} (hpq : p ≠ q) {t u : Finset E}
    (ht : t ∈ K.faces) (hu : u ∈ K.faces) (htc : t.card = 3) (huc : u.card = 3)
    (hpt : ({p, q} : Finset E) ⊆ t) (hpu : ({p, q} : Finset E) ⊆ u)
    (hcofaces : ∀ v ∈ K.faces, ({p, q} : Finset E) ⊆ v →
      v.card = 3 → v = t ∨ v = u) :
    (K.barycentricDualBlock {p, q}).space ∩
        (⋃ z ∈ K.vertices \ {p, q}, (K.barycentricDualBlock {z}).space) =
      {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx.2
    let s : Finset E := ({p, q} : Finset E) ∪ {z}
    have hzs : z ∉ ({p, q} : Finset E) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
        mem_singleton_iff] using hz.2
    have hsc : s.card = 3 := by
      change (({p, q} : Finset E) ∪ {z}).card = 3
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hzs,
        Finset.card_pair hpq]
    have hxs : x ∈ (K.barycentricDualBlock s).space :=
      (K.barycentricDualBlock_space_inter {p, q} {z}).subset ⟨hx.1, hxz⟩
    have hs : s ∈ K.faces := by
      by_contra hs
      have hsn : s.Nonempty := Finset.card_pos.mp (by omega)
      rw [K.barycentricDualBlock_space_eq_empty_of_not_face hsn hs] at hxs
      exact hxs
    have hmax (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) : v = s := by
      exact (Finset.eq_of_subset_of_card_le hsv (by rw [hsc]; exact hbound v hv)).symm
    have hxc : x = s.centroid ℝ id := by
      simpa only [K.barycentricDualBlock_space_eq_centroid_of_maximal hs hmax,
        mem_singleton_iff] using hxs
    rcases hcofaces s hs Finset.subset_union_left hsc with hst | hsu
    · exact Or.inl (hxc.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hst))
    · exact Or.inr (hxc.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hsu))
  · have hmark (v : Finset E) (hv : v ∈ K.faces) (hvc : v.card = 3)
        (hpv : ({p, q} : Finset E) ⊆ v) :
        v.centroid ℝ id ∈ (K.barycentricDualBlock {p, q}).space ∩
          (⋃ z ∈ K.vertices \ {p, q}, (K.barycentricDualBlock {z}).space) := by
      have hnsub : ¬v ⊆ ({p, q} : Finset E) := by
        intro h
        have hcard := Finset.card_le_card h
        rw [hvc, Finset.card_pair hpq] at hcard
        omega
      obtain ⟨z, hzv, hzp⟩ := Finset.not_subset.mp hnsub
      have hz : z ∈ K.vertices \ ({p, q} : Set E) := by
        refine ⟨K.face_subset_vertices hv hzv, ?_⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
          mem_singleton_iff] using hzp
      have hc : v.centroid ℝ id ∈ (K.barycentricDualBlock v).space :=
        (K.barycentricDualBlock v).vertices_subset_space
          (K.faceCentroid_mem_barycentricDualBlock_vertices hv)
      exact ⟨space_subset_of_le (K.barycentricDualBlock_antitone hpv) hc,
        mem_iUnion₂.mpr ⟨z, hz, space_subset_of_le
          (K.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hzv)) hc⟩⟩
    rintro x (rfl | rfl)
    · exact hmark t ht htc hpt
    · exact hmark u hu huc hpu

variable [FiniteDimensional ℝ E]

/-- Paired original triangle cofaces construct the actual PL dual interval,
its two distinct centroid endpoints, its interior edge centroid and its
entire contact with all other vertex blocks. See Dehn 021, sections 2--3. -/
theorem exists_surface_dual_edge_interval
    (hbound : ∀ v ∈ K.faces, v.card ≤ 3)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {v : Finset E | v ∈ K.faces ∧ v.card = 3 ∧ e ⊆ v}.ncard = 2)
    {p q : E} (hpq : p ≠ q) (he : ({p, q} : Finset E) ∈ K.faces) :
    ∃ t ∈ K.faces, ∃ u ∈ K.faces,
      t.card = 3 ∧ u.card = 3 ∧ ({p, q} : Finset E) ⊆ t ∧
      ({p, q} : Finset E) ⊆ u ∧ t.centroid ℝ id ≠ u.centroid ℝ id ∧
      IsFinitePLBallPair ℝ (K.barycentricDualBlock {p, q}).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ({p, q} : Finset E).centroid ℝ id ∈ (K.barycentricDualBlock {p, q}).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      (K.barycentricDualBlock {p, q}).space ∩
          (⋃ z ∈ K.vertices \ {p, q}, (K.barycentricDualBlock {z}).space) =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp
    (hcofaces {p, q} he (Finset.card_pair hpq))
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ ({p, q} : Finset E) ⊆ t := by
    apply hset.symm.subset
    exact Or.inl rfl
  have hu : u ∈ K.faces ∧ u.card = 3 ∧ ({p, q} : Finset E) ⊆ u := by
    apply hset.symm.subset
    exact Or.inr rfl
  have hexhaust (v : Finset E) (hv : v ∈ K.faces)
      (hsv : ({p, q} : Finset E) ⊆ v) (hvc : v.card = 3) : v = t ∨ v = u :=
    hset.subset ⟨hv, hvc, hsv⟩
  have hcent : t.centroid ℝ id ≠ u.centroid ℝ id := by
    intro h
    have heq : (⟨t, ht.1⟩ : K.faces) = ⟨u, hu.1⟩ := K.faceCentroid_injective h
    exact htu (congrArg Subtype.val heq)
  have hpair := K.isFinitePLBallPair_barycentricDualBlock_of_paired_facet
    (n := 2) hbound he ht.1 hu.1 (Finset.card_pair hpq) ht.2.1 hu.2.1
    ht.2.2 hu.2.2 htu hexhaust
  exact ⟨t, ht.1, u, hu.1, ht.2.1, hu.2.1, ht.2.2, hu.2.2, hcent, hpair.1,
    hpair.2, K.dualEdge_inter_other_vertex_blocks hbound hpq ht.1 hu.1 ht.2.1 hu.2.1
      ht.2.2 hu.2.2 hexhaust⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedFaceCenterLink
section
/-!
# Actual derived links of nonmaximal original face centers

Comparable original face labels describe the same derived link
vertices and edges. A strict original subface and coface connect
all of these vertices. See Hudson 1969, pp. 8--9, Cairns 1940,
pp. 799, 801--802 and M76 derivation 286bc.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- The actual derived link vertices at a face center are
exactly the other original centers with comparable labels.
See Hudson pp. 8--9 and M76 derivation 286bc. -/
theorem derived_faceCenter_link_vertices (s : K.faces) :
    ((K.derivedSubdivision c hc).link (c s)).vertices =
      c '' {t : K.faces | t ≠ s ∧ (t ≤ s ∨ s ≤ t)} := by
  classical
  have hcinj := K.positiveFaceCenter_injective c hc
  ext x
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := (K.derivedSubdivision_vertices_eq_range c hc).subset hx.1
    have hts : t ≠ s := by
      intro h
      exact hx.2.1 (Finset.mem_singleton.mpr (congrArg c h.symm))
    have hface : ({s, t} : Finset K.faces).image c ∈ (K.derivedSubdivision c hc).faces := by
      simpa only [Finset.image_insert, Finset.image_singleton] using hx.2.2
    have hchain := (K.image_mem_derivedSubdivision_faces_iff c hc _).mp hface |>.2
    exact ⟨t, ⟨hts, hchain t (by simp) s (by simp)⟩, rfl⟩
  · rintro ⟨t, ⟨hts, hcomp⟩, rfl⟩
    refine ⟨(K.derivedSubdivision_vertices_eq_range c hc).superset ⟨t, rfl⟩, ?_, ?_⟩
    · intro h
      exact hts (hcinj (Finset.mem_singleton.mp h)).symm
    · have hface : ({s, t} : Finset K.faces).image c ∈ (K.derivedSubdivision c hc).faces := by
        apply (K.image_mem_derivedSubdivision_faces_iff c hc _).mpr
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        intro i hi j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact Or.inl le_rfl
        · exact hcomp.symm
        · exact hcomp
        · exact Or.inl le_rfl
      simpa only [Finset.image_insert, Finset.image_singleton] using hface

/-- Two comparable original labels in the same derived link
give their actual pair as a link face. Equal labels are allowed,
in which case this is a singleton. See Hudson pp. 8--9 and
M76 derivation 286bc. -/
theorem pair_mem_derived_faceCenter_link_of_comparable
    (s t u : K.faces) (ht : t ≠ s) (hu : u ≠ s)
    (hts : t ≤ s ∨ s ≤ t) (hus : u ≤ s ∨ s ≤ u) (htu : t ≤ u ∨ u ≤ t) :
    {c t, c u} ∈ ((K.derivedSubdivision c hc).link (c s)).faces := by
  classical
  have hcinj := K.positiveFaceCenter_injective c hc
  refine ⟨?_, ?_, ?_⟩
  · have hface : ({t, u} : Finset K.faces).image c ∈ (K.derivedSubdivision c hc).faces := by
      apply (K.image_mem_derivedSubdivision_faces_iff c hc _).mpr
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact Or.inl le_rfl
      · exact htu
      · exact htu.symm
      · exact Or.inl le_rfl
    simpa only [Finset.image_insert, Finset.image_singleton] using hface
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ht (hcinj h).symm
    · exact hu (hcinj (Finset.mem_singleton.mp h)).symm
  · have hface : ({s, t, u} : Finset K.faces).image c ∈ (K.derivedSubdivision c hc).faces := by
      apply (K.image_mem_derivedSubdivision_faces_iff c hc _).mpr
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact hts.symm
      · exact hus.symm
      · exact hts
      · exact Or.inl le_rfl
      · exact htu
      · exact hus
      · exact htu.symm
      · exact Or.inl le_rfl
    simpa only [Finset.image_insert, Finset.image_singleton] using hface

/-- An original strict subface and strict coface connect the
entire actual derived link graph at the intermediate face
center. This includes original edges of a pure triangular
surface. See Hudson pp. 8--9 and M76 derivation 286bc. -/
theorem connected_derived_faceCenter_link_of_strict_faces
    (r s u : K.faces) (hrs : r < s) (hsu : s < u) :
    ((K.derivedSubdivision c hc).link (c s)).vertexAbstractComplex.edgeGraph.Connected := by
  classical
  let D := (K.derivedSubdivision c hc).link (c s)
  have hvertex (t : K.faces) (ht : t ≠ s) (hcomp : t ≤ s ∨ s ≤ t) : c t ∈ D.vertices :=
    (K.derived_faceCenter_link_vertices c hc s).superset ⟨t, ⟨ht, hcomp⟩, rfl⟩
  let vr : D.vertices := ⟨c r, hvertex r hrs.ne (Or.inl hrs.le)⟩
  let vu : D.vertices := ⟨c u, hvertex u hsu.ne' (Or.inr hsu.le)⟩
  have hru : D.vertexAbstractComplex.edgeGraph.Reachable vr vu := by
    apply D.reachable_vertices_of_mem_face
      (K.pair_mem_derived_faceCenter_link_of_comparable c hc s r u hrs.ne hsu.ne'
        (Or.inl hrs.le) (Or.inr hsu.le) (Or.inl (hrs.le.trans hsu.le)))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hreach (x : D.vertices) : D.vertexAbstractComplex.edgeGraph.Reachable x vu := by
    obtain ⟨t, ⟨ht, hcomp⟩, htx⟩ :=
      (K.derived_faceCenter_link_vertices c hc s).subset x.property
    rcases hcomp with hts | hst
    · apply D.reachable_vertices_of_mem_face
        (K.pair_mem_derived_faceCenter_link_of_comparable c hc s t u ht hsu.ne'
          (Or.inl hts) (Or.inr hsu.le) (Or.inl (hts.trans hsu.le)))
      · rw [← htx]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · apply SimpleGraph.Reachable.trans ?_ hru
      apply D.reachable_vertices_of_mem_face
        (K.pair_mem_derived_faceCenter_link_of_comparable c hc s t r ht hrs.ne
          (Or.inr hst) (Or.inl hrs.le) (Or.inr (hrs.le.trans hst)))
      · rw [← htx]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let : Nonempty D.vertices := ⟨vr⟩
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedMaximalFaceStars
section
/-!
# Positive centers of maximal original faces

The closed star of a maximal face center in the same positive
derived subdivision is its entire original simplex. Its link
is exactly that simplex's intrinsic frontier. See Hudson 1969,
pp. 8--9, Cairns 1940, pp. 799, 801--802, and M76 derivation 286aw.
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

/-- The actual derived closed star of a positive maximal-face
center is the entire original simplex. See Hudson pp. 8--9
and M76 derivation 286aw. -/
theorem derived_closedStar_faceCenter_space_of_maximal [DecidableEq E]
    (s : K.faces) (hmax : ∀ t : K.faces, s ≤ t → t = s) :
    ((K.derivedSubdivision c hc).closedStar (c s)).space =
      convexHull ℝ (s.val : Set E) := by
  classical
  have hcinj := K.positiveFaceCenter_injective c hc
  have hcenter (i : K.faces) : c i ∈ convexHull ℝ (i.val : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hc i
    exact Finset.mem_convexHull'.mpr
      ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨b, _, hchain, hbt⟩ :=
      (K.derivedSubdivision_faces c hc (insert (c s) t)).mp ht.2
    have hsb : s ∈ b := by
      have hcs : c s ∈ b.image c := by
        rw [← hbt]
        exact Finset.mem_insert_self _ _
      obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp hcs
      exact hcinj hjs ▸ hj
    apply (convexHull_min ?_ (convex_convexHull ℝ _)) hxt
    intro z hz
    have hzb : z ∈ b.image c := by
      rw [← hbt]
      exact Finset.mem_insert_of_mem hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzb
    have hjs : j ≤ s := by
      rcases hchain j hj s hsb with h | h
      · exact h
      · rw [hmax j h]
    exact convexHull_mono hjs (hcenter j)
  · intro hx
    have hclosed (u : Finset E) (hu : u ∈ K.faces) (t : Finset E) (htu : t ⊆ u)
        (ht : ∃ z ∈ convexHull ℝ (t : Set E), (0 : E →ᵃ[ℝ] ℝ) z = 0) :
        t ∈ K.faces := by
      obtain ⟨z, hz, _⟩ := ht
      exact K.down_closed hu htu
        (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨z, hz⟩))
    obtain ⟨a, ha, hchain, has, hxa⟩ := exists_geometric_affine_section_flag
      (0 : E →ᵃ[ℝ] ℝ) K.faces hclosed c (fun i => ⟨rfl, hc i⟩) s x hx rfl
    apply mem_space_iff.mpr
    refine ⟨a.image c, ⟨?_, ?_⟩, ?_⟩
    · exact (K.derivedSubdivision_faces c hc _).mpr ⟨a, ha, hchain, rfl⟩
    · apply (K.derivedSubdivision_faces c hc _).mpr
      refine ⟨insert s a, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with his | hi
        · rw [his]
          rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl le_rfl
          · exact Or.inr (has j hj)
        · rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl (has i hi)
          · exact hchain i hi j hj
      · simp only [Finset.image_insert]
    · simpa only [Finset.coe_image] using hxa

/-- The actual derived link of a positive maximal-face center
is precisely the original simplex's intrinsic frontier, including
the empty frontier of a singleton. See Hudson pp. 8--9, Cairns
pp. 801--802 and M76 derivation 286aw. -/
theorem derived_link_faceCenter_space_of_maximal [DecidableEq E]
    (s : K.faces) (hmax : ∀ t : K.faces, s ≤ t → t = s) :
    ((K.derivedSubdivision c hc).link (c s)).space =
      intrinsicFrontier ℝ (convexHull ℝ (s.val : Set E)) := by
  classical
  have hcinj := K.positiveFaceCenter_injective c hc
  have hcenter (i : K.faces) : c i ∈ convexHull ℝ (i.val : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hc i
    exact Finset.mem_convexHull'.mpr
      ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hchaina, hat⟩ := (K.derivedSubdivision_faces c hc t).mp ht.1
    obtain ⟨b, _, hchainb, hbt⟩ :=
      (K.derivedSubdivision_faces c hc (insert (c s) t)).mp ht.2.2
    have hsb : s ∈ b := by
      have hcs : c s ∈ b.image c := by
        rw [← hbt]
        exact Finset.mem_insert_self _ _
      obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp hcs
      exact hcinj hjs ▸ hj
    obtain ⟨m, hm, hmaxm⟩ := Finset.exists_maximal ha
    have hcmt : c m ∈ t := by
      rw [hat]
      exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
    have hmb : m ∈ b := by
      have hcmb : c m ∈ b.image c := by
        rw [← hbt]
        exact Finset.mem_insert_of_mem hcmt
      obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hcmb
      exact hcinj hjm ▸ hj
    have hms : m ≤ s := by
      rcases hchainb m hmb s hsb with h | h
      · exact h
      · rw [hmax m h]
    have hne : m.val ≠ s.val := by
      intro h
      have hms' : m = s := Subtype.ext h
      exact ht.2.1 (hms' ▸ hcmt)
    apply (K.indep s.property).convexHull_subset_intrinsicFrontier
      (lt_of_le_of_ne hms hne)
    apply (convexHull_min ?_ (convex_convexHull ℝ _)) hxt
    intro z hz
    rw [hat] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have him : i ≤ m := by
      rcases hchaina i hi m hm with h | h
      · exact h
      · exact hmaxm hi h
    exact convexHull_mono him (hcenter i)
  · intro hx
    obtain ⟨v, hv, hxv⟩ := ((K.indep s.property).mem_intrinsicFrontier_convexHull_finset
      (K.nonempty_of_mem_faces s.property) x).mp hx
    have hnonempty : (s.val.erase v).Nonempty :=
      Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxv⟩)
    let u : K.faces := ⟨s.val.erase v,
      K.down_closed s.property (Finset.erase_subset _ _) hnonempty⟩
    have hclosed (w : Finset E) (hw : w ∈ K.faces) (t : Finset E) (htw : t ⊆ w)
        (ht : ∃ z ∈ convexHull ℝ (t : Set E), (0 : E →ᵃ[ℝ] ℝ) z = 0) :
        t ∈ K.faces := by
      obtain ⟨z, hz, _⟩ := ht
      exact K.down_closed hw htw
        (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨z, hz⟩))
    obtain ⟨a, ha, hchain, hau, hxa⟩ := exists_geometric_affine_section_flag
      (0 : E →ᵃ[ℝ] ℝ) K.faces hclosed c (fun i => ⟨rfl, hc i⟩) u x hxv rfl
    have has (i : K.faces) (hi : i ∈ a) : i ≤ s :=
      (hau i hi).trans (Finset.erase_subset _ _)
    have hsa : s ∉ a := by
      intro hs
      exact Finset.notMem_erase v s.val (hau s hs hv)
    apply mem_space_iff.mpr
    refine ⟨a.image c, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (K.derivedSubdivision_faces c hc _).mpr ⟨a, ha, hchain, rfl⟩
    · rintro hcs
      obtain ⟨i, hi, his⟩ := Finset.mem_image.mp hcs
      exact hsa (hcinj his ▸ hi)
    · apply (K.derivedSubdivision_faces c hc _).mpr
      refine ⟨insert s a, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with his | hi
        · rw [his]
          rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl le_rfl
          · exact Or.inr (has j hj)
        · rcases Finset.mem_insert.mp hj with hjs | hj
          · rw [hjs]
            exact Or.inl (has i hi)
          · exact hchain i hi j hj
      · simp only [Finset.image_insert]
    · simpa only [Finset.coe_image] using hxa

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.PositiveFaceCenterAtPoint
section
/-!
# A prescribed original point as a positive face center

Intrinsic-interior points have strictly positive finite convex
weights. Replacing one original face centroid by such a point
therefore gives positive centers for the same derived subdivision.
See Cairns 1940, pp. 799, 801--805, Hudson 1969, pp. 8--9,
and M76 derivation 286ba.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace AffineIndependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An original simplex-interior point has strictly positive
weights on every original vertex. A zero coefficient would put
it in the proper erased face. See Cairns pp. 803--805 and
M76 derivation 286ba. -/
theorem exists_positive_weights_of_mem_intrinsicInterior
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = p := by
  classical
  obtain ⟨w, hw, hsum, hval⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hp)
  refine ⟨w, ?_, hsum, hval⟩
  intro v hv
  by_contra hpos
  have hzero : w v = 0 := le_antisymm (not_lt.mp hpos) (hw v hv)
  have hperase : p ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
    apply Finset.mem_convexHull'.mpr
    refine ⟨w, fun x hx => hw x (Finset.mem_of_mem_erase hx), ?_, ?_⟩
    · exact (s.sum_erase hzero).trans hsum
    · exact (s.sum_erase (f := fun x => w x • x)
        (show w v • v = 0 by rw [hzero, zero_smul])).trans hval
  have hfront := hs.convexHull_subset_intrinsicFrontier (Finset.erase_ssubset hv) hperase
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hfront
  exact hfront.2 hp

end AffineIndependent

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One prescribed original face-interior point can be its
positive center while all other original faces use their
centroids. The same face set and all positive certificates
are retained. See Hudson pp. 8--9 and M76 derivation 286ba. -/
theorem exists_positive_face_centers_at_point (K : SimplicialComplex ℝ E)
    (s : K.faces) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s.val : Set E))) :
    ∃ c : K.faces → E,
      (∀ t : K.faces, ∃ w : E → ℝ, (∀ v ∈ t.val, 0 < w v) ∧
        (∑ v ∈ t.val, w v) = 1 ∧ (∑ v ∈ t.val, w v • v) = c t) ∧ c s = p := by
  classical
  let c : K.faces → E := fun t => if t = s then p else t.val.centroid ℝ id
  refine ⟨c, ?_, by simp [c]⟩
  intro t
  by_cases hts : t = s
  · subst t
    simpa only [c, if_pos rfl] using
      (K.indep s.property).exists_positive_weights_of_mem_intrinsicInterior hp
  · have ht := K.nonempty_of_mem_faces t.property
    refine ⟨t.val.centroidWeights ℝ, ?_,
      t.val.sum_centroidWeights_eq_one_of_nonempty ℝ ht, ?_⟩
    · intro v _
      simp only [Finset.centroidWeights_apply, inv_pos]
      exact_mod_cast ht.card_pos
    · rw [show c t = t.val.centroid ℝ id from if_neg hts,
        Finset.centroid_eq_inv_card_smul_sum _ ht]
      simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexFrontierConnected
section
/-!
# Connected intrinsic frontiers of simplices

With at least three original vertices, any two erased-vertex
facets meet at another original vertex. Their connected convex
hulls therefore cover one connected intrinsic frontier.
See Cairns 1940, pp. 801--805 and M76 derivation 286ba.
-/

set_option autoImplicit false

open Set

namespace AffineIndependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic frontier of a simplex with at least three
vertices is connected, in its original ambient topology.
See Cairns pp. 801--805 and M76 derivation 286ba. -/
theorem isConnected_intrinsicFrontier_convexHull_finset
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : 3 ≤ s.card) :
    IsConnected (intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) := by
  classical
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  let : Nonempty s := hsne.to_subtype
  have hfront : intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
      ⋃ i : s, convexHull ℝ ((s.erase i : Finset E) : Set E) := by
    ext x
    rw [hs.mem_intrinsicFrontier_convexHull_finset hsne x]
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  have hconn (i : s) : IsConnected (convexHull ℝ ((s.erase i : Finset E) : Set E)) := by
    have hne : (s.erase (i : E)).Nonempty := by
      have hc := Finset.card_erase_of_mem i.property
      exact Finset.card_pos.mp (by omega)
    exact (convex_convexHull ℝ _).isConnected
      (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hne))
  have hmeet (i j : s) :
      (convexHull ℝ ((s.erase i : Finset E) : Set E) ∩
        convexHull ℝ ((s.erase j : Finset E) : Set E)).Nonempty := by
    have hpair : ({(i : E), (j : E)} : Finset E).card ≤ 2 := by
      rcases Finset.card_pair_eq_one_or_two (a := (i : E)) (b := (j : E)) with h | h <;> omega
    obtain ⟨v, hv, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({(i : E), (j : E)} : Finset E).card < s.card by omega)
    have hvi : v ≠ (i : E) := by
      intro h
      exact hvnot (by simp [h])
    have hvj : v ≠ (j : E) := by
      intro h
      exact hvnot (by simp [h])
    exact ⟨v, subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hvi, hv⟩),
      subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hvj, hv⟩)⟩
  rw [hfront]
  exact IsConnected.iUnion_of_reflTransGen hconn
    (fun i j => Relation.ReflTransGen.single (hmeet i j))

end AffineIndependent
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.CenteredDerivedSurface
section
/-!
# The actual derived surface at a prescribed carrier point

Positive centers give connected links in all three original
face dimensions. The same derived surface can therefore be
centered at any prescribed original carrier point, retaining
purity, paired cofaces and the entire original carrier.
See Hudson 1969, pp. 8--9, Cairns 1940, pp. 799, 801--805,
and M76 derivation 286be.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- Every positive original face center has connected actual
derived link when the original pure triangular complex has
connected vertex links. See Cairns pp. 801--802, Hudson
pp. 8--9 and M76 derivation 286be. -/
theorem connected_derived_faceCenter_link_of_pure_triangles
    (K : SimplicialComplex ℝ E) [Fintype K.faces] (c : K.faces → E)
    (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space) (s : K.faces) :
    ((K.derivedSubdivision c hc).link (c s)).vertexAbstractComplex.edgeGraph.Connected := by
  classical
  have hbound (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have hsne := K.nonempty_of_mem_faces s.property
  have hcases : s.val.card = 1 ∨ s.val.card = 2 ∨ s.val.card = 3 := by
    have hpos := hsne.card_pos
    have hle := hbound s.val s.property
    omega
  rcases hcases with hsingle | hedge | htriangle
  · obtain ⟨v, hsv⟩ := Finset.card_eq_one.mp hsingle
    have hvK : {v} ∈ K.faces := hsv ▸ s.property
    have hcs : c s = v := by
      have he : s = ⟨{v}, hvK⟩ := Subtype.ext hsv
      rw [he]
      exact K.positiveFaceCenter_singleton c hc hvK
    rw [hcs]
    exact ((K.derivedSubdivision c hc).link v).connected_edgeGraph_of_isConnected
      (finite_link_faces (K.derivedSubdivision_finite c hc) v)
      (K.isConnected_derived_original_vertex_link c hc hvK (hlinks v hvK))
  · obtain ⟨v, hv⟩ := hsne
    let r : K.faces := ⟨{v}, K.down_closed s.property
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)⟩
    obtain ⟨t, ht, htc, hst⟩ := hpure s.val s.property
    let u : K.faces := ⟨t, ht⟩
    have hrs : r < s := by
      apply lt_iff_le_not_ge.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hv, ?_⟩
      intro h
      have hcard := Finset.card_le_card h
      change s.val.card ≤ ({v} : Finset E).card at hcard
      simp only [Finset.card_singleton] at hcard
      omega
    have hsu : s < u := by
      apply lt_iff_le_not_ge.mpr
      refine ⟨hst, ?_⟩
      intro h
      have hcard : t.card ≤ s.val.card := Finset.card_le_card h
      omega
    exact K.connected_derived_faceCenter_link_of_strict_faces c hc r s u hrs hsu
  · have hmax (t : K.faces) (hst : s ≤ t) : t = s :=
      Subtype.ext (Finset.eq_of_subset_of_card_le hst
        (by simpa only [htriangle] using hbound t.val t.property)).symm
    apply ((K.derivedSubdivision c hc).link (c s)).connected_edgeGraph_of_isConnected
      (finite_link_faces (K.derivedSubdivision_finite c hc) (c s))
    rw [K.derived_link_faceCenter_space_of_maximal c hc s hmax]
    exact (K.indep s.property).isConnected_intrinsicFrontier_convexHull_finset htriangle.ge

/-- The actual derived surface can be centered at any prescribed
original face-interior point, with all surface incidences and
its connected link retained. In a triangle its full star and
link are the original hull and intrinsic frontier. See Hudson
pp. 8--9 and M76 derivation 286be. -/
theorem exists_centered_derived_surface_at_face_point
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (s : K.faces) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s.val : Set E))) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧ M.space = K.space ∧ p ∈ M.vertices ∧
      (∀ u ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ u ⊆ t) ∧
      (∀ u ∈ M.faces, u.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ u ⊆ t}.ncard = 2) ∧
      (M.link p).vertexAbstractComplex.edgeGraph.Connected ∧
      (s.val.card = 3 →
        (M.closedStar p).space = convexHull ℝ (s.val : Set E) ∧
        (M.link p).space = intrinsicFrontier ℝ (convexHull ℝ (s.val : Set E))) := by
  classical
  let : Fintype K.faces := hK.fintype
  obtain ⟨c, hc, hcs⟩ := K.exists_positive_face_centers_at_point s hp
  have hbound (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have hpM : p ∈ (K.derivedSubdivision c hc).vertices := by
    rw [← hcs, K.derivedSubdivision_vertices_eq_range c hc]
    exact mem_range_self s
  have hconn : ((K.derivedSubdivision c hc).link p).vertexAbstractComplex.edgeGraph.Connected := by
    rw [← hcs]
    exact K.connected_derived_faceCenter_link_of_pure_triangles c hc hpure hlinks s
  refine ⟨K.derivedSubdivision c hc, K.derivedSubdivision_finite c hc,
    K.derivedSubdivision_space c hc, hpM, K.derivedSubdivision_pure_triangles c hc hpure,
    K.derivedSubdivision_two_triangle_cofaces c hc hbound hcofaces, hconn, ?_⟩
  intro htriangle
  have hmax (t : K.faces) (hst : s ≤ t) : t = s :=
    Subtype.ext (Finset.eq_of_subset_of_card_le hst
      (by simpa only [htriangle] using hbound t.val t.property)).symm
  rw [← hcs]
  exact ⟨K.derived_closedStar_faceCenter_space_of_maximal c hc s hmax,
    K.derived_link_faceCenter_space_of_maximal c hc s hmax⟩

/-- Every prescribed point of the complete original surface
is an actual vertex with connected link in a finite auxiliary
surface with the same carrier, purity and paired cofaces.
See Cairns pp. 799, 801--805 and M76 derivation 286be. -/
theorem exists_centered_derived_surface_at_carrier_point
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.space) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧ M.space = K.space ∧ p ∈ M.vertices ∧
      (∀ u ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ u ⊆ t) ∧
      (∀ u ∈ M.faces, u.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ u ⊆ t}.ncard = 2) ∧
      (M.link p).vertexAbstractComplex.edgeGraph.Connected := by
  obtain ⟨s, hs, hps⟩ := K.exists_face_intrinsicInterior_of_finite hK hp
  obtain ⟨M, hM, hMK, hpM, hpureM, hcofacesM, hlinkM, _⟩ :=
    K.exists_centered_derived_surface_at_face_point hK hpure hcofaces hlinks ⟨s, hs⟩ hps
  exact ⟨M, hM, hMK, hpM, hpureM, hcofacesM, hlinkM⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.SurfaceLinkPolygon
section
/-!
# Polygon models of actual triangular surface links

The original triangular cofaces supply purity and degree two
for the link. Its connected edge graph therefore gives one
simple polygon with exactly the original link carrier. See
Alexander 1924, pp. 6--8 and M76 derivation 268.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Link neighbors of v are exactly third vertices of the
original triangular cofaces of the edge {q,v}. See Alexander
pp. 6--8 and M76 derivation 268. -/
theorem ncard_link_neighbors_eq_triangle_cofaces (K : SimplicialComplex ℝ E)
    (q : E) (v : (K.link q).vertices) :
    ((K.link q).vertexAbstractComplex.edgeGraph.neighborSet v).ncard =
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ ({q, (v : E)} : Finset E) ⊆ t}.ncard := by
  have hqv : q ≠ (v : E) := fun h => v.property.2.1 (Finset.mem_singleton.mpr h)
  have hdisj : Disjoint ({q} : Finset E) {v.val} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using hqv
  rw [(K.link q).ncard_edgeGraph_neighborSet v]
  have hlink : (K.link q).faceLink {v.val} = K.faceLink {q, v.val} := by
    calc
      _ = (K.faceLink {q}).faceLink {v.val} :=
        congrArg (fun J : SimplicialComplex ℝ E => J.faceLink {v.val})
          (K.faceLink_singleton_eq_link q).symm
      _ = K.faceLink {q, v.val} := by
        simpa only [Finset.singleton_union] using K.faceLink_faceLink _ _ hdisj
  rw [hlink, K.ncard_faceLink_vertices_eq_cofaces, Finset.card_pair hqv]

/-- A connected vertex link in a finite pure triangular surface
with two cofaces at every edge is an actual simple polygon.
This uses surface incidence only, and permits all affine
height coincidences. See Alexander pp. 6--8 and derivation 268. -/
theorem exists_surface_link_polygon (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (q : E) (hconn : (K.link q).vertexAbstractComplex.edgeGraph.Connected) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = (K.link q).space := by
  have hpureL : ∀ s ∈ (K.link q).faces,
      ∃ t ∈ (K.link q).faces, t.card = 2 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, htc, hst⟩ := hpure (insert q s) hs.2.2
    have hqt : q ∈ t := hst (Finset.mem_insert_self q s)
    have hcard : (t.erase q).card = 2 := by
      rw [Finset.card_erase_of_mem hqt, htc]
    have hne : (t.erase q).Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨t.erase q, ⟨K.down_closed ht (Finset.erase_subset _ _) hne,
      Finset.notMem_erase _ _, ?_⟩, hcard, ?_⟩
    · simpa only [Finset.insert_erase hqt] using ht
    · intro v hv
      exact Finset.mem_erase.mpr
        ⟨fun hvq => hs.2.1 (hvq ▸ hv), hst (Finset.mem_insert_of_mem hv)⟩
  apply (K.link q).exists_polygon_of_pure_edges (finite_link_faces hK q) hpureL hconn
  intro v
  rw [K.ncard_link_neighbors_eq_triangle_cofaces]
  have hqv : q ≠ (v : E) := fun h => v.property.2.1 (Finset.mem_singleton.mpr h)
  exact hcofaces {q, v.val} v.property.2.2 (Finset.card_pair hqv)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.SurfaceVertexDualDisk
section
/-!
# Actual vertex disks in the derived surface

The full original vertex links and triangular incidence construct a polygon
on each derived link. Its actual closed star is a finite PL disk with that
entire link as rim. Every centroid vertex also retains a connected full link.
See Hudson 1969, pp. 58--63, Putman, Theorem 5.1, pp. 15--16, and M76 Dehn
derivation 021, section 2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Each vertex of the actual centroid subdivision has a connected whole
link, including edge and triangle centroids. This follows from the original
pure triangular carrier and its original vertex links. See Dehn 021, section 2. -/
theorem connected_barycentric_vertex_link_of_pure_triangles
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.barycentricSubdivision.vertices) :
    (K.barycentricSubdivision.link p).vertexAbstractComplex.edgeGraph.Connected := by
  obtain ⟨s, hs, rfl⟩ := (K.mem_barycentricSubdivision_vertices_iff p).mp hp
  unfold barycentricSubdivision
  exact K.connected_derived_faceCenter_link_of_pure_triangles _ _ hpure hlinks ⟨s, hs⟩

/-- The whole geometric link at every centroid-subdivision vertex is
connected, in the topology of the same carrier. See Dehn 021, section 2. -/
theorem isConnected_barycentric_vertex_link_of_pure_triangles
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.barycentricSubdivision.vertices) :
    IsConnected (K.barycentricSubdivision.link p).space :=
  ((K.barycentricSubdivision.link p).isPathConnected_space_of_connected_edgeGraph
    (K.connected_barycentric_vertex_link_of_pure_triangles hpure hlinks hp)).isConnected

/-- The actual dual block of an original surface vertex is a finite PL disk
whose specified rim is the entire link in the same centroid subdivision.
Purity, paired edge cofaces and the original link produce the disk internally.
See Hudson pp. 58--63 and Dehn derivation 021, section 2. -/
theorem isFinitePLBallPair_barycentricDualBlock_vertex
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    {p : E} (hp : p ∈ K.vertices) (hlink : IsConnected (K.link p).space) :
    IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock {p}).space
      (K.barycentricSubdivision.link p).space := by
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have hpM := K.vertices_subset_barycentricSubdivision_vertices hp
  have hconn := K.isConnected_barycentric_original_vertex_link hp hlink
  have hgraph := (K.barycentricSubdivision.link p).connected_edgeGraph_of_isConnected
    (finite_link_faces K.barycentricSubdivision_finite p) hconn
  obtain ⟨n, P, hPi, hPe, hPlink⟩ :=
    K.barycentricSubdivision.exists_surface_link_polygon K.barycentricSubdivision_finite
      (K.barycentricSubdivision_pure_triangles hpure)
      (K.barycentricSubdivision_two_triangle_cofaces hbound hcofaces) p hgraph
  rw [K.barycentricDualBlock_singleton_eq_closedStar hp]
  exact K.barycentricSubdivision.isFinitePLBallPair_closedStar_of_polygon_link
    K.barycentricSubdivision_finite hpM P hPe hPi hPlink

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CyclicMarkedIndices
section
/-!
# Cyclic labels split at two distinct marks

Two distinct cyclic labels determine two nonempty consecutive
strings. Adjacent marks are allowed, so one string may contain
only one vertex. See Erickson, Simple Polygons, pp. 8--9 and
M76 derivation 248.
-/

set_option autoImplicit false

/-- Two distinct cyclic marks determine consecutive nonempty
blocks with those marks as their first labels. No nonadjacency
is required. See Erickson pp. 8--9 and M76 derivation 248. -/
theorem Fin.exists_cyclic_marked_split {N : ℕ} (a b : Fin (N + 3)) (hab : a ≠ b) :
    ∃ (m n : ℕ) (e : Fin ((m + 1) + (n + 1)) ≃ Fin (N + 3)),
      (∀ i, e (finRotate _ i) = finRotate _ (e i)) ∧
      e ((0 : Fin (m + 1)).castAdd (n + 1)) = a ∧
      e (Fin.natAdd (m + 1) (0 : Fin (n + 1))) = b := by
  let k := b - a
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hab.symm
  have hklo : 1 ≤ k.val := by
    have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    omega
  let m := k.val - 1
  let n := N + 3 - k.val - 1
  have hm : m + 1 = k.val := by dsimp [m]; omega
  have hsize : (m + 1) + (n + 1) = N + 3 := by
    have := k.isLt
    dsimp [m, n]
    omega
  let e := (finCongr hsize).trans (finCycle a)
  refine ⟨m, n, e, ?_, ?_, ?_⟩
  · intro i
    change finCycle a (finCongr hsize (finRotate _ i)) =
      finRotate _ (finCycle a (finCongr hsize i))
    have hrot {r s : ℕ} (h : r = s) (j : Fin r) :
        finCongr h (finRotate r j) = finRotate s (finCongr h j) := by
      subst s
      rfl
    rw [hrot]
    simp only [finCycle_apply, finRotate_apply]
    ac_rfl
  · change finCongr hsize ((0 : Fin (m + 1)).castAdd (n + 1)) + a = a
    have hz : finCongr hsize ((0 : Fin (m + 1)).castAdd (n + 1)) = 0 := by
      apply Fin.ext
      rfl
    rw [hz, zero_add]
  · change finCongr hsize (Fin.natAdd (m + 1) (0 : Fin (n + 1))) + a = b
    have heq : finCongr hsize (Fin.natAdd (m + 1) (0 : Fin (n + 1))) = k := by
      apply Fin.ext
      change m + 1 + 0 = k.val
      omega
    rw [heq]
    exact sub_add_cancel b a
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.MarkedPolygonSubdivision
section
/-!
# A common polygon subdivision containing two actual marks

Two prescribed boundary points become vertices under one
common ordered edge subdivision. Marks on the same edge and
marks already at vertices require no separate geometric case.
See Hudson 1969, pp. 12--16 and M76 derivation 248.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- Every boundary point has a parameter on an outgoing
half-open edge. Final endpoints move to the next edge.
No simplicity is needed. See M76 derivation 248. -/
theorem exists_halfOpen_edge_parameter (P : Polygon E (N + 3)) {x : E}
    (hx : x ∈ P.boundary ℝ) :
    ∃ (i : Fin (N + 3)) (t : ℝ), t ∈ Ico (0 : ℝ) 1 ∧
      AffineMap.lineMap (P i) (P (finRotate (N + 3) i)) t = x := by
  obtain ⟨i, t, ht, htx⟩ := mem_iUnion.mp hx
  by_cases ht1 : t = 1
  · refine ⟨finRotate (N + 3) i, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rw [AffineMap.lineMap_apply_zero]
    simpa only [ht1, AffineMap.lineMap_apply_one] using htx
  · exact ⟨i, t, ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩, htx⟩

/-- One common strictly increasing subdivision makes two
specified boundary points actual vertices of a simple polygon
with exactly the original boundary. The marks need not lie
on different original edges. See Hudson pp. 12--16 and
M76 derivation 248. -/
theorem exists_subdivision_at_marks (P : Polygon E (N + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {a b : E} (ha : a ∈ P.boundary ℝ) (hb : b ∈ P.boundary ℝ) :
    ∃ (M : ℕ) (Q : Polygon E (M + 3)), Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      a ∈ range Q ∧ b ∈ range Q := by
  classical
  obtain ⟨i, r, hr, hra⟩ := P.exists_halfOpen_edge_parameter ha
  obtain ⟨j, s, hs, hsb⟩ := P.exists_halfOpen_edge_parameter hb
  let T : Finset ℝ := {0, 1, r, s}
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hr.1, hr.2.le⟩
    · exact ⟨hs.1, hs.2.le⟩
  obtain ⟨m, t, ht, ht0, ht1, htrange, _⟩ :=
    T.exists_ordered_partition zero_lt_one hT (by simp [T]) (by simp [T])
  have hmarked (k : Fin (N + 3)) {z : ℝ} (hz : z ∈ T) (hz1 : z < 1) :
      AffineMap.lineMap (P k) (P (finRotate (N + 3) k)) z ∈ range (P.subdivide t) := by
    obtain ⟨l, hl⟩ := htrange.symm ▸ (show z ∈ (T : Set ℝ) from hz)
    have hlast : l ≠ Fin.last (m + 1) := by
      intro h
      rw [h, ht1] at hl
      exact hz1.ne hl.symm
    obtain ⟨q, hq⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨finProdFinEquiv (k, q), ?_⟩
    rw [P.subdivide_apply, hq, hl]
  have hex : ∃ (L : ℕ) (Q : Polygon E L), 3 ≤ L ∧ Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      a ∈ range Q ∧ b ∈ range Q := by
    refine ⟨(N + 3) * (m + 1), P.subdivide t, ?_,
      P.hasSimplicialEdges_subdivide hP hinj t ht ht0 ht1,
      P.injective_subdivide hP hinj t ht ht0 ht1,
      P.subdivide_boundary t ht ht0 ht1, ?_, ?_⟩
    · have hmul : N + 3 ≤ (N + 3) * (m + 1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 3) (by omega : 1 ≤ m + 1)
      omega
    · exact hra ▸ hmarked i (by simp [T]) hr.2
    · exact hsb ▸ hmarked j (by simp [T]) hs.2
  obtain ⟨L, Q, hL, hQ⟩ := hex
  obtain ⟨M, hM⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
  subst L
  exact ⟨M, Q, hQ⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonReindex
section
/-!
# Relabeling a polygon in cyclic order

Equivalences commuting with cyclic successor preserve the edges,
boundary, inside and simplicial intersection law. See Erickson,
Simple Polygons, pp. 8--9 and M76 derivation 112.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} {m n : ℕ}

/-- Relabel a polygon by an equivalence of its finite index sets.
Preserving its geometry requires successor compatibility below.
See M76 derivation 112. -/
def reindex (P : Polygon E n) (e : Fin m ≃ Fin n) : Polygon E m := ⟨P ∘ e⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cyclic relabeling preserves each labeled edge segment.
See M76 derivation 112. -/
theorem edgeSet_reindex (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) (i : Fin m) :
    (P.reindex e).edgeSet ℝ i = P.edgeSet ℝ (e i) := by
  change affineSegment ℝ (P (e i)) (P (e (finRotate m i))) = _
  rw [he]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Cyclic relabeling preserves each edge's endpoint set.
See M76 derivation 112. -/
theorem edgeVertices_reindex (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) (i : Fin m) :
    (P.reindex e).edgeVertices i = P.edgeVertices (e i) := by
  classical
  simp only [edgeVertices, reindex, Function.comp_apply, he]

/-- Cyclic relabeling preserves the entire boundary.
See Erickson pp. 8--9 and M76 derivation 112. -/
theorem boundary_reindex (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) :
    (P.reindex e).boundary ℝ = P.boundary ℝ := by
  simp only [boundary, P.edgeSet_reindex e he]
  exact e.surjective.iUnion_comp _

/-- Cyclic relabeling preserves the simplicial intersection law.
See M76 derivation 112. -/
theorem hasSimplicialEdges_reindex (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (e : Fin m ≃ Fin n) (he : ∀ i, e (finRotate m i) = finRotate n (e i)) :
    (P.reindex e).HasSimplicialEdges := by
  intro i j
  simpa only [P.edgeSet_reindex e he, P.edgeVertices_reindex e he] using hP (e i) (e j)

/-- Cyclic relabeling preserves the canonical inside, even for
degenerate polygons. See M76 derivation 112. -/
theorem inside_reindex (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) :
    (P.reindex e).inside = P.inside := by
  simp only [inside, P.boundary_reindex e he]

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonChordCompatibility
section
/-!
# Compatibility of an interior diagonal with polygon edges

A segment joining two polygon vertices and meeting the boundary
only at these endpoints satisfies the simplicial intersection law
with every polygon edge. See Erickson, Simple Polygons, pp. 8--9
and M76 derivation 104.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A chord avoiding the boundary except at its endpoints is
simplicially compatible with every edge. See M76 derivation 104. -/
theorem chord_inter_edge (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (a b : Fin n)
    (hchord : segment ℝ (P a) (P b) ∩ P.boundary ℝ ⊆ {P a, P b}) (j : Fin n) :
    segment ℝ (P a) (P b) ∩ P.edgeSet ℝ j ⊆
      convexHull ℝ ({P a, P b} ∩ (P.edgeVertices j : Set E)) := by
  classical
  intro x hx
  have hxend := hchord ⟨hx.1, mem_iUnion.mpr ⟨j, hx.2⟩⟩
  rcases hxend with rfl | hxend
  · apply subset_convexHull ℝ _
    refine ⟨by simp, ?_⟩
    have hi := (P.vertex_mem_edgeSet_iff hP hinj a j).mp hx.2
    rcases hi with rfl | hi
    · simp [edgeVertices]
    · simp [edgeVertices, hi]
  · have hxb : x = P b := hxend
    subst x
    apply subset_convexHull ℝ _
    refine ⟨by simp, ?_⟩
    have hi := (P.vertex_mem_edgeSet_iff hP hinj b j).mp hx.2
    rcases hi with rfl | hi
    · simp [edgeVertices]
    · simp [edgeVertices, hi]

/-- Adding one compatible chord to the available edge pairs
preserves the simplicial intersection law for any two selected
pairs. See Erickson pp. 8--9 and M76 derivation 104. -/
theorem convexHull_inter_of_edges_or_chord (P : Polygon E n)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (a b : Fin n)
    (hchord : segment ℝ (P a) (P b) ∩ P.boundary ℝ ⊆ {P a, P b})
    {s t : Set E}
    (hs : (∃ i, s = (P.edgeVertices i : Set E)) ∨ s = {P a, P b})
    (ht : (∃ i, t = (P.edgeVertices i : Set E)) ∨ t = {P a, P b}) :
    convexHull ℝ s ∩ convexHull ℝ t ⊆ convexHull ℝ (s ∩ t) := by
  rcases hs with ⟨i, rfl⟩ | rfl <;> rcases ht with ⟨j, rfl⟩ | rfl
  · simpa only [← edgeSet_eq_convexHull] using hP i j
  · simpa only [convexHull_pair, ← edgeSet_eq_convexHull, inter_comm] using
      P.chord_inter_edge hP hinj a b hchord i
  · simpa only [convexHull_pair, ← edgeSet_eq_convexHull] using
      P.chord_inter_edge hP hinj a b hchord j
  · simp only [inter_self, Subset.rfl]

/-- A new cycle made entirely of original edges and one compatible
chord inherits the simplicial edge law. Distinctness of its vertices
is a separate assertion. See M76 derivation 104. -/
theorem hasSimplicialEdges_of_edges_or_chord (P : Polygon E n)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (a b : Fin n)
    (hchord : segment ℝ (P a) (P b) ∩ P.boundary ℝ ⊆ {P a, P b})
    {m : ℕ} (Q : Polygon E m)
    (hQ : ∀ i, (∃ j, (Q.edgeVertices i : Set E) = (P.edgeVertices j : Set E)) ∨
      (Q.edgeVertices i : Set E) = {P a, P b}) : Q.HasSimplicialEdges := by
  intro i j
  rw [Q.edgeSet_eq_convexHull, Q.edgeSet_eq_convexHull]
  exact P.convexHull_inter_of_edges_or_chord hP hinj a b hchord (hQ i) (hQ j)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSplitSimplicity
section
/-!
# Simplicity of the two diagonal subpolygons

Injective vertex strings stay injective after splitting. If the
diagonal avoids the original boundary except at its endpoints,
both subpolygons inherit the simplicial edge law. See Erickson,
Simple Polygons, pp. 8--9 and M76 derivation 104.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} {m n : ℕ}

/-- Both split vertex strings are injective when the original
concatenation is injective. See M76 derivation 104. -/
theorem injective_split (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hinj : Function.Injective (Fin.append u v)) :
    Function.Injective (Fin.snoc u (v 0) : Fin ((m + 1) + 1) → E) ∧
      Function.Injective (Fin.snoc v (u 0) : Fin ((n + 1) + 1) → E) := by
  obtain ⟨hu, hv, hdis⟩ := Fin.append_injective_iff.mp hinj
  constructor
  · apply Fin.snoc_injective_of_injective hu
    rintro ⟨i, hi⟩
    exact hdis i 0 hi
  · apply Fin.snoc_injective_of_injective hv
    rintro ⟨i, hi⟩
    exact hdis 0 i hi.symm

/-- Every edge pair of the first split cycle is an original pair
or the diagonal pair. See M76 derivation 104. -/
theorem edgeVertices_split_left_cases (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin ((m + 1) + 1)) :
    (∃ j, ((mk (Fin.snoc u (v 0))).edgeVertices i : Set E) =
      ((mk (Fin.append u v)).edgeVertices j : Set E)) ∨
        ((mk (Fin.snoc u (v 0))).edgeVertices i : Set E) = {u 0, v 0} := by
  induction i using Fin.lastCases with
  | last =>
    right
    rw [edgeVertices_snoc_last, pair_comm]
  | cast i =>
    left
    exact ⟨i.castAdd (n + 1), congrArg (fun s : Finset E => (s : Set E))
      (edgeVertices_split_left u v i)⟩

/-- Every edge pair of the second split cycle is an original
pair or the diagonal pair. See M76 derivation 104. -/
theorem edgeVertices_split_right_cases (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin ((n + 1) + 1)) :
    (∃ j, ((mk (Fin.snoc v (u 0))).edgeVertices i : Set E) =
      ((mk (Fin.append u v)).edgeVertices j : Set E)) ∨
        ((mk (Fin.snoc v (u 0))).edgeVertices i : Set E) = {u 0, v 0} := by
  induction i using Fin.lastCases with
  | last => exact Or.inr (edgeVertices_snoc_last v (u 0))
  | cast i =>
    left
    exact ⟨Fin.natAdd (m + 1) i, congrArg (fun s : Finset E => (s : Set E))
      (edgeVertices_split_right u v i)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A diagonal avoiding the boundary except at its endpoints
produces two polygons obeying the simplicial edge law.
See Erickson pp. 8--9 and M76 derivation 104. -/
theorem hasSimplicialEdges_split (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hchord : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0}) :
    (mk (Fin.snoc u (v 0))).HasSimplicialEdges ∧
      (mk (Fin.snoc v (u 0))).HasSimplicialEdges := by
  have hd : segment ℝ ((mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)))
      ((mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))) ∩
        (mk (Fin.append u v)).boundary ℝ ⊆
      {(mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)),
        (mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))} := by
    simpa only [Fin.append_left, Fin.append_right] using hchord
  constructor
  · apply (mk (Fin.append u v)).hasSimplicialEdges_of_edges_or_chord hP hinj _ _ hd
    intro i
    simpa only [Fin.append_left, Fin.append_right] using edgeVertices_split_left_cases u v i
  · apply (mk (Fin.append u v)).hasSimplicialEdges_of_edges_or_chord hP hinj _ _ hd
    intro i
    simpa only [Fin.append_left, Fin.append_right] using edgeVertices_split_right_cases u v i

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSplitIntersection
section
/-!
# Exact common boundary of diagonal subpolygons

Their vertex ranges meet only at the diagonal endpoints. The
simplicial intersection law then forces the two boundaries to
meet exactly along the diagonal. See Erickson, Simple Polygons,
pp. 8--9 and M76 derivation 104.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} {m n : ℕ}

/-- Every edge endpoint is a polygon vertex, without any
injectivity assumption. See M76 derivation 104. -/
theorem edgeVertices_subset_range (P : Polygon E n) (i : Fin n) :
    (P.edgeVertices i : Set E) ⊆ range P := by
  classical
  simp only [edgeVertices, Finset.coe_pair, pair_subset_iff]
  exact ⟨mem_range_self i, mem_range_self (finRotate n i)⟩

/-- The two split vertex ranges meet exactly at the diagonal
endpoints. See M76 derivation 104. -/
theorem range_split_inter (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hinj : Function.Injective (Fin.append u v)) :
    range (Fin.snoc u (v 0) : Fin ((m + 1) + 1) → E) ∩
      range (Fin.snoc v (u 0) : Fin ((n + 1) + 1) → E) = {u 0, v 0} := by
  rw [Fin.range_snoc, Fin.range_snoc]
  have hdis := (Fin.append_injective_iff.mp hinj).2.2
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    rcases hx with rfl | ⟨i, hi⟩
    · simp
    · rcases hy with rfl | ⟨j, hj⟩
      · simp
      · exact (hdis i j (hi.trans hj.symm)).elim
  · rintro x (rfl | hx)
    · exact ⟨Or.inr (mem_range_self 0), Or.inl rfl⟩
    · have hxb : x = v 0 := hx
      subst x
      exact ⟨Or.inl rfl, Or.inr (mem_range_self 0)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two split boundaries intersect exactly in the diagonal
when it meets the original boundary only at its endpoints.
See Erickson pp. 8--9 and M76 derivation 104. -/
theorem boundary_split_inter (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hchord : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0}) :
    (mk (Fin.snoc u (v 0))).boundary ℝ ∩ (mk (Fin.snoc v (u 0))).boundary ℝ =
      segment ℝ (u 0) (v 0) := by
  have hd : segment ℝ ((mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)))
      ((mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))) ∩
        (mk (Fin.append u v)).boundary ℝ ⊆
      {(mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)),
        (mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))} := by
    simpa only [Fin.append_left, Fin.append_right] using hchord
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    rw [edgeSet_eq_convexHull] at hi hj
    have hcompat := (mk (Fin.append u v)).convexHull_inter_of_edges_or_chord hP hinj _ _ hd
      (by simpa only [Fin.append_left, Fin.append_right] using edgeVertices_split_left_cases u v i)
      (by simpa only [Fin.append_left, Fin.append_right] using edgeVertices_split_right_cases u v j)
    have hsub :
        ((mk (Fin.snoc u (v 0))).edgeVertices i : Set E) ∩
          ((mk (Fin.snoc v (u 0))).edgeVertices j : Set E) ⊆ {u 0, v 0} := by
      rw [← range_split_inter u v hinj]
      exact inter_subset_inter (edgeVertices_subset_range _ i) (edgeVertices_subset_range _ j)
    have hmem := convexHull_mono hsub (hcompat ⟨hi, hj⟩)
    simpa only [convexHull_pair] using hmem
  · intro x hx
    constructor
    · rw [boundary_split_left]
      exact Or.inr hx
    · rw [boundary_split_right]
      exact Or.inr hx

end Polygon
end
