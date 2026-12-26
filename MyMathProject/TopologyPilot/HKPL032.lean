-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL030
import MyMathProject.TopologyPilot.HKPL031

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLProperArcExtension
section
/-!
# Extending the whole prescribed map of a proper disk arc

Cut both actual disks along their proper intervals, extend over the
first complete cut disk, then over its actual complement. The original
interval map and whole outer rim are retained. See Hamilton 1976, p.67,
Hudson 1969, pp.15--19 and M76 derivation353.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A prescribed finite PL map of proper intervals extends over their
containing disk pairs, retaining all interval values and identifying the
whole outer rim. Both actual cuts are constructed internally.
See Hamilton p.67 and M76 derivation353. -/
theorem IsFinitePLBallPair.exists_extension_of_proper_arc
    {s q w : Set E} {t r W : Set F} {a b : E} {A B : F}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (ht : IsFinitePLBallPair (ℝ × ℝ) t r)
    (hw : IsFinitePLBallPair ℝ w {a, b})
    (hW : IsFinitePLBallPair ℝ W {A, B})
    (hab : a ≠ b) (hAB : A ≠ B)
    (ha : a ∈ q) (hb : b ∈ q) (hA : A ∈ r) (hB : B ∈ r)
    (hproper : w \ {a, b} ⊆ s \ q)
    (hProper : W \ {A, B} ⊆ t \ r)
    (e : w ≃ₜ W) (he : e.IsFinitePL)
    (hends : ∀ x : w, (x : E) ∈ ({a, b} : Set E) ↔
      (e x : F) ∈ ({A, B} : Set F)) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ (x : w) (hx : (x : E) ∈ s), (H ⟨x, hx⟩ : F) = e x) ∧
      (∀ x : s, (x : E) ∈ w ↔ (H x : F) ∈ W) ∧
      ∀ x : s, (x : E) ∈ q ↔ (H x : F) ∈ r := by
  obtain ⟨u, v, hu, hv, huv, huvi⟩ := hs.exists_boundary_arcs ha hb hab
  obtain ⟨U, V, hU, hV, hUV, hUVi⟩ := ht.exists_boundary_arcs hA hB hAB
  have huq : u ⊆ q := subset_union_left.trans huv.subset
  have hUr : U ⊆ r := subset_union_left.trans hUV.subset
  have huw : u ∩ w = ({a, b} : Set E) := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (hproper ⟨hx.2, hn⟩).2 (huq hx.1)
    · exact fun x hx => ⟨hu.1 hx, hw.1 hx⟩
  have hUW : U ∩ W = ({A, B} : Set F) := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (hProper ⟨hx.2, hn⟩).2 (hUr hx.1)
    · exact fun x hx => ⟨hU.1 hx, hW.1 hx⟩
  obtain ⟨d, c, hd, _, hdc, _, _, _⟩ :=
    hs.exists_proper_arc_cut hu hv hw hab huvi.subset huv hproper
  obtain ⟨D, C, hD, _, hDC, _, _, _⟩ :=
    ht.exists_proper_arc_cut hU hV hW hAB hUVi.subset hUV hProper
  have hds : d ⊆ s := subset_union_left.trans hdc.subset
  have hDt : D ⊆ t := subset_union_left.trans hDC.subset
  have hwd : w ⊆ d := subset_union_right.trans hd.1
  have hWD : W ⊆ D := subset_union_right.trans hD.1
  obtain ⟨ed, hed, hedw, hedu, hedwm⟩ :=
    hd.exists_extension_of_boundary_piece hD hu hU huw hUW e he hends
  obtain ⟨H, hH, hHd, _, _, hHq⟩ := hs.exists_extension_of_attached_disk ht
    hd hds hD hDt hu huq hw hab hproper hU hUr hW hAB hProper
    ed hed hedu hedwm
  have hkeep (x : w) : H ⟨x, hds (hwd x.property)⟩ =
      ⟨e x, hDt (hWD (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : t => (y : F)) (hHd ⟨x, hwd x.property⟩)).trans
      (congrArg (fun y : D => (y : F)) (hedw x))
  refine ⟨H, hH, ?_,
    H.mem_subset_iff_of_extension e (hwd.trans hds) (hWD.trans hDt) hkeep, hHq⟩
  intro x hx
  exact congrArg Subtype.val (hkeep x)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.FinitePLMarkedGraph
section
/-!
# One finite PL map of a graph of marked intervals

Order all interval charts by the same two distinct endpoints.
Exact endpoint-only intersections then give agreement and
reflected incidence for the whole graph. See Hudson 1969,
pp. 15--19, Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Two marked finite PL intervals allow an endpoint-ordered
finite PL homeomorphism. The full endpoint preimages are
retained. See Hudson pp. 15--19 and M76 derivation 248. -/
theorem IsFinitePLBallPair.exists_marked_interval_homeomorph
    {s : Set E} {t : Set F} {a b : E} {c d : F}
    (hs : IsFinitePLBallPair ℝ s {a, b})
    (ht : IsFinitePLBallPair ℝ t {c, d}) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : s ≃ₜ t, e.IsFinitePL ∧
      (∀ x : s, (e x : F) = c ↔ (x : E) = a) ∧
      (∀ x : s, (e x : F) = d ↔ (x : E) = b) := by
  obtain ⟨es, hes, hesa, hesb⟩ := hs.exists_unitInterval_chart_with_endpoints hab
  obtain ⟨et, het, hetc, hetd⟩ := ht.exists_unitInterval_chart_with_endpoints hcd
  let e := es.symm.trans et
  have ha : a ∈ s := hs.1 (by simp)
  have hb : b ∈ s := hs.1 (by simp)
  have hea : (e ⟨a, ha⟩ : F) = c := by
    have h : (⟨a, ha⟩ : s) = es ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext hesa.symm
    rw [h]
    change (et (es.symm (es _)) : F) = c
    rw [es.symm_apply_apply]
    exact hetc
  have heb : (e ⟨b, hb⟩ : F) = d := by
    have h : (⟨b, hb⟩ : s) = es ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Subtype.ext hesb.symm
    rw [h]
    change (et (es.symm (es _)) : F) = d
    rw [es.symm_apply_apply]
    exact hetd
  refine ⟨e, hes.symm.trans het, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (e.injective (Subtype.ext (hx.trans hea.symm)))
    · intro hx
      have h : x = ⟨a, ha⟩ := Subtype.ext hx
      simpa only [h] using hea
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (e.injective (Subtype.ext (hx.trans heb.symm)))
    · intro hx
      have h : x = ⟨b, hb⟩ := Subtype.ext hx
      simpa only [h] using heb

/-- A finite family of marked intervals meeting pairwise
exactly at the same two endpoints has one finite PL graph
map retaining every named arc and both marked preimages.
The family may be empty or a singleton. See Hudson pp. 15--19,
Alexander pp. 6--7 and M76 derivation 248. -/
theorem exists_finitePL_marked_graph {ι : Type*} [Finite ι]
    (S : ι → Set E) (T : ι → Set F) {a b : E} {c d : F}
    (hS : ∀ i, IsFinitePLBallPair ℝ (S i) {a, b})
    (hT : ∀ i, IsFinitePLBallPair ℝ (T i) {c, d})
    (hab : a ≠ b) (hcd : c ≠ d)
    (hSinter : Pairwise (fun i j => S i ∩ S j = {a, b}))
    (hTinter : Pairwise (fun i j => T i ∩ T j = {c, d})) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.IsFinitePL ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      (∀ x : ⋃ i, S i, (H x : F) = c ↔ (x : E) = a) ∧
      (∀ x : ⋃ i, S i, (H x : F) = d ↔ (x : E) = b) := by
  classical
  choose e he hea heb using fun i =>
    (hS i).exists_marked_interval_homeomorph (hT i) hab hcd
  have hoverlap (i j : ι) (x : S i) : (x : E) ∈ S j ↔ (e i x : F) ∈ T j := by
    by_cases hij : i = j
    · subst j
      exact iff_of_true x.property (e i x).property
    have hx : (x : E) ∈ S j ↔ (x : E) ∈ ({a, b} : Set E) := by
      rw [← hSinter hij]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (e i x : F) ∈ ({c, d} : Set F) ↔ (e i x : F) ∈ T j := by
      rw [← hTinter hij]
      simp only [mem_inter_iff, (e i x).property, true_and]
    have hmarks : (x : E) ∈ ({a, b} : Set E) ↔ (e i x : F) ∈ ({c, d} : Set F) := by
      simp only [mem_insert_iff, mem_singleton_iff, hea i x, heb i x]
    exact hx.trans (hmarks.trans hy)
  have hagree (i j : ι) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    have hx : x ∈ ({a, b} : Set E) := (hSinter hij).subset ⟨hi, hj⟩
    rcases hx with hx | hx
    · exact ((hea i ⟨x, hi⟩).mpr hx).trans ((hea j ⟨x, hj⟩).mpr hx).symm
    · exact ((heb i ⟨x, hi⟩).mpr hx).trans ((heb j ⟨x, hj⟩).mpr hx).symm
  obtain ⟨H, hH, hkeep⟩ := Homeomorph.exists_iUnion_finitePL S T e he hoverlap hagree
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro i x
    exact H.mem_subset_iff_of_extension (e i)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y => Subtype.ext (hkeep i y)) x
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    have hx : (H x : F) = e i ⟨x, hi⟩ := hkeep i ⟨x, hi⟩
    rw [hx]
    exact hea i ⟨x, hi⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    have hx : (H x : F) = e i ⟨x, hi⟩ := hkeep i ⟨x, hi⟩
    rw [hx]
    exact heb i ⟨x, hi⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLCappedProperArc
section
/-!
# A whole sphere map retaining one proper arc in a marked cap

Extend the original proper arc over the positive cap, then extend its
entire equator map over the negative cap. The one sphere map retains
both caps and the complete proper arc. See Hamilton 1976, p.67,
Hudson 1969, pp.15--19 and M76 derivation353.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Two complete disk-cap partitions and a proper interval in each
positive cap have a finite PL map retaining both caps and the entire
proper interval. No map of either whole sphere is assumed.
See Hamilton p.67 and M76 derivation353. -/
theorem exists_finitePL_capped_proper_arc_map
    {C p n q w : Set E} {D P N Q W : Set F} {a b : E} {A B : F}
    (hp : IsFinitePLBallPair (ℝ × ℝ) p q)
    (hn : IsFinitePLBallPair (ℝ × ℝ) n q)
    (hP : IsFinitePLBallPair (ℝ × ℝ) P Q)
    (hN : IsFinitePLBallPair (ℝ × ℝ) N Q)
    (hc : p ∪ n = frontier C) (hC : p ∩ n = q)
    (hd : P ∪ N = frontier D) (hD : P ∩ N = Q)
    (hw : IsFinitePLBallPair ℝ w {a, b})
    (hW : IsFinitePLBallPair ℝ W {A, B})
    (hab : a ≠ b) (hAB : A ≠ B)
    (ha : a ∈ q) (hb : b ∈ q) (hA : A ∈ Q) (hB : B ∈ Q)
    (hproper : w \ {a, b} ⊆ p \ q)
    (hProper : W \ {A, B} ⊆ P \ Q) :
    ∃ e : frontier C ≃ₜ frontier D, e.IsFinitePL ∧
      (∀ x : frontier C, (x : E) ∈ p ↔ (e x : F) ∈ P) ∧
      (∀ x : frontier C, (x : E) ∈ n ↔ (e x : F) ∈ N) ∧
      ∀ x : frontier C, (x : E) ∈ w ↔ (e x : F) ∈ W := by
  obtain ⟨ew, hew, hewa, hewb⟩ := hw.exists_marked_interval_homeomorph hW hab hAB
  have hends (x : w) : (x : E) ∈ ({a, b} : Set E) ↔
      (ew x : F) ∈ ({A, B} : Set F) := by
    simp only [mem_insert_iff, mem_singleton_iff, hewa, hewb]
  obtain ⟨ep, hep, _, hepw, hepq⟩ := hp.exists_extension_of_proper_arc hP hw hW
    hab hAB ha hb hA hB hproper hProper ew hew hends
  have hnp : n ∩ p = q := (inter_comm n p).trans hC
  have hNP : N ∩ P = Q := (inter_comm N P).trans hD
  obtain ⟨H, hH, hHp, hHn, hHpSet⟩ :=
    hn.exists_union_homeomorph_of_boundary_piece hN hnp hNP ep hep hepq
  have hnc : n ∪ p = frontier C := (union_comm n p).trans hc
  have hnd : N ∪ P = frontier D := (union_comm N P).trans hd
  let e := (Homeomorph.setCongr hnc.symm).trans
    (H.trans (Homeomorph.setCongr hnd))
  have hwp : w ⊆ p := by
    intro x hx
    by_cases hm : x ∈ ({a, b} : Set E)
    · exact hp.1 (hm.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))
    · exact (hproper ⟨hx, hm⟩).1
  have hWP : W ⊆ P := by
    intro x hx
    by_cases hm : x ∈ ({A, B} : Set F)
    · exact hP.1 (hm.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB))
    · exact (hProper ⟨hx, hm⟩).1
  have hpval (x : p) :
      (e ⟨x, hc ▸ Or.inl x.property⟩ : F) = ep x :=
    congrArg (fun y : (N ∪ P : Set F) => (y : F)) (hHp x)
  have hpos (x : frontier C) : (x : E) ∈ p ↔ (e x : F) ∈ P :=
    hHpSet ⟨x, hnc.symm ▸ x.property⟩
  refine ⟨e, hH.setCongr hnc hnd, hpos,
    fun x => hHn ⟨x, hnc.symm ▸ x.property⟩, ?_⟩
  intro x
  constructor
  · intro hx
    have hxp := hwp hx
    have heq := hpval ⟨x, hxp⟩
    change (e x : F) = (ep ⟨x, hxp⟩ : F) at heq
    rw [heq]
    exact (hepw ⟨x, hxp⟩).mp hx
  · intro hx
    have hxp := (hpos x).mpr (hWP hx)
    have heq := hpval ⟨x, hxp⟩
    change (e x : F) = (ep ⟨x, hxp⟩ : F) at heq
    exact (hepw ⟨x, hxp⟩).mpr (heq ▸ hx)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneBoundaryPairChart
section
/-!
# The actual conical boundary pair chart for a proper disk

One whole frontier map preserves the two ambient caps and the proper
disk link. Cone that same map and restrict to the body interiors. Both
complete conical carriers and their common center are preserved.
See Hamilton 1976, p.67, Hudson 1969, pp.15--19 and M76 derivation353.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.HamiltonIndexOne

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The complete two-cap and proper-link geometry constructs one ambient
PL pair chart. The cone over the positive cap and the cone over the
proper interval are both identified exactly, including the center.
See Hamilton p.67 and M76 derivation353. -/
theorem exists_conical_boundary_pair_chart
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {C p n q w : Set E} {D P N Q W : Set F} {a b : E} {A B : F}
    (hC : IsCompact C) (hD : IsCompact D)
    (hcvC : Convex ℝ C) (hcvD : Convex ℝ D)
    (hC0 : (0 : E) ∈ interior C) (hD0 : (0 : F) ∈ interior D)
    (hp : IsFinitePLBallPair (ℝ × ℝ) p q)
    (hn : IsFinitePLBallPair (ℝ × ℝ) n q)
    (hP : IsFinitePLBallPair (ℝ × ℝ) P Q)
    (hN : IsFinitePLBallPair (ℝ × ℝ) N Q)
    (hc : p ∪ n = frontier C) (hpc : p ∩ n = q)
    (hd : P ∪ N = frontier D) (hPD : P ∩ N = Q)
    (hw : IsFinitePLBallPair ℝ w {a, b})
    (hW : IsFinitePLBallPair ℝ W {A, B})
    (hab : a ≠ b) (hAB : A ≠ B)
    (ha : a ∈ q) (hb : b ∈ q) (hA : A ∈ Q) (hB : B ∈ Q)
    (hproper : w \ {a, b} ⊆ p \ q)
    (hProper : W \ {A, B} ⊆ P \ Q) :
    ∃ H : OpenPartialHomeomorph E F,
      H.source = interior C ∧ H.target = interior D ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧ H 0 = 0 ∧
      (∀ x ∈ H.source, x ∈ convexJoin ℝ {0} p ↔ H x ∈ convexJoin ℝ {0} P) ∧
      ∀ x ∈ H.source, x ∈ convexJoin ℝ {0} w ↔ H x ∈ convexJoin ℝ {0} W := by
  obtain ⟨e, he, hep, _, hew⟩ := exists_finitePL_capped_proper_arc_map
    hp hn hP hN hc hpc hd hPD hw hW hab hAB ha hb hA hB hproper hProper
  obtain ⟨g, G, hG, hGg, hg0, hrad⟩ :=
    exists_radial_convex_extension he hC hD hcvC hcvD hC0 hD0
  obtain ⟨H, hHs, hHt, hHPL, hiHPL, _, _, hHG, _⟩ :=
    hG.exists_interior_chart hdim
  have hHg (x : E) (hx : x ∈ C) : H x = g x :=
    (hHG ⟨x, hx⟩).trans (hGg ⟨x, hx⟩)
  have hcone (s : Set E) (t : Set F)
      (hs : s ⊆ frontier C) (ht : t ⊆ frontier D)
      (hmem : ∀ x : frontier C, (x : E) ∈ s ↔ (e x : F) ∈ t)
      (x : E) (hx : x ∈ H.source) :
      x ∈ convexJoin ℝ {0} s ↔ H x ∈ convexJoin ℝ {0} t := by
    have heimage : (fun z : frontier C => (e z : F)) ''
        ((Subtype.val : frontier C → E) ⁻¹' s) = t := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hmem z).mp hz
      · intro hy
        refine ⟨e.symm ⟨y, ht hy⟩, ?_, ?_⟩
        · exact (hmem _).mpr (by simpa only [e.apply_symm_apply] using hy)
        · exact congrArg Subtype.val (e.apply_symm_apply ⟨y, ht hy⟩)
    have himage : g '' convexJoin ℝ {0} s = convexJoin ℝ {0} t := by
      rw [radial_extension_image_convexJoin e g hrad hs, heimage]
    have hsC : convexJoin ℝ {(0 : E)} s ⊆ C :=
      convexJoin_subset (singleton_subset_iff.mpr (interior_subset hC0))
        (hs.trans hC.isClosed.frontier_subset) hcvC
    have hxC : x ∈ C := interior_subset (hHs ▸ hx)
    rw [hHg x hxC, ← himage]
    constructor
    · exact fun hx' => mem_image_of_mem g hx'
    · rintro ⟨y, hy, hyx⟩
      have hxy : G ⟨y, hsC hy⟩ = G ⟨x, hxC⟩ := by
        apply Subtype.ext
        simpa only [hGg] using hyx
      have hyxeq : y = x := congrArg Subtype.val (G.injective hxy)
      exact hyxeq ▸ hy
  have hpC : p ⊆ frontier C := subset_union_left.trans hc.subset
  have hPD' : P ⊆ frontier D := subset_union_left.trans hd.subset
  have hwC : w ⊆ frontier C := by
    intro x hx
    apply hpC
    by_cases hm : x ∈ ({a, b} : Set E)
    · exact hp.1 (hm.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))
    · exact (hproper ⟨hx, hm⟩).1
  have hWD : W ⊆ frontier D := by
    intro x hx
    apply hPD'
    by_cases hm : x ∈ ({A, B} : Set F)
    · exact hP.1 (hm.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB))
    · exact (hProper ⟨hx, hm⟩).1
  exact ⟨H, hHs, hHt, hHPL, hiHPL,
    (hHg 0 (interior_subset hC0)).trans hg0,
    hcone p P hpC hPD' hep, hcone w W hwC hWD hew⟩

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexTwoPlaneFrontierData
section
/-!
# Exact plane-circle data on the original convex frontier

Positive radial scaling and an interior midpoint retain a
linear zero condition and a strict linear sign. Convex-ray
uniqueness identifies the full intersection of the two target
coordinate planes with the original opposite-ray poles. See
Cairns 1940, pp. 801--802, Alexander 1924, pp. 6--8 and M76
derivation 286q.
-/

set_option autoImplicit false

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear zero condition and a strict positive linear
sign have witnesses on the actual convex frontier and in its
interior whenever they have one nonzero direction. Both are
constructed on that same positive ray. See Cairns pp. 801--802
and M76 derivation 286q. -/
theorem IsCompact.exists_frontier_and_interior_linear_sign
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (A B : E →ₗ[ℝ] ℝ)
    {v : E} (hAv : A v = 0) (hBv : 0 < B v) :
    ∃ p q : E, p ∈ frontier C ∧ q ∈ interior C ∧
      A p = 0 ∧ 0 < B p ∧ A q = 0 ∧ 0 < B q := by
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, map_zero] at hBv
    exact lt_irrefl 0 hBv
  obtain ⟨hr, hp⟩ := hC.gauge_inv_smul_mem_frontier hcv hzero hv
  let p : E := (gauge C v)⁻¹ • v
  have hAp : A p = 0 := by
    dsimp [p]
    rw [map_smul, hAv, smul_zero]
  have hBp : 0 < B p := by
    dsimp [p]
    rw [map_smul, smul_eq_mul]
    exact mul_pos hr hBv
  have hq : midpoint ℝ (0 : E) p ∈ interior C :=
    hcv.openSegment_interior_self_subset_interior hzero
      (hC.isClosed.frontier_subset hp) (midpoint_mem_openSegment 0 p)
  have hmid (L : E →ₗ[ℝ] ℝ) : L (midpoint ℝ (0 : E) p) = L p / 2 := by
    rw [midpoint_eq_smul_add]
    simp only [map_smul, map_add, map_zero, zero_add, invOf_eq_inv, smul_eq_mul]
    ring
  refine ⟨p, midpoint ℝ (0 : E) p, hp, hq, hAp, hBp, ?_, ?_⟩
  · rw [hmid, hAp, zero_div]
  · rw [hmid]
    exact half_pos hBp

/-- The two coordinate-plane circles on an actual convex
frontier meet exactly at its retained opposite-ray poles.
Their positive distances from zero need not agree. See
Alexander pp. 6--8 and M76 derivation 286q. -/
theorem Convex.frontier_inter_coordinate_planes_eq_poles
    {C : Set ((ℝ × ℝ) × ℝ)} (hcv : Convex ℝ C)
    (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (haC : ((0, a), 0) ∈ frontier C) (hbC : ((0, b), 0) ∈ frontier C) :
    frontier C ∩ {x | x.1.1 = 0 ∧ x.2 = 0} =
      {((0, a), 0), ((0, b), 0)} := by
  apply Subset.antisymm
  · intro x hx
    have hx0 : x ≠ 0 := fun heq => hx.1.2 (heq ▸ hzero)
    have hy0 : x.1.2 ≠ 0 := by
      intro hy
      exact hx0 (Prod.ext (Prod.ext hx.2.1 hy) hx.2.2)
    have hdecomp (r : ℝ) (hr : r ≠ 0) :
        x = (x.1.2 / r) • (((0, r), 0) : (ℝ × ℝ) × ℝ) := by
      apply Prod.ext
      · apply Prod.ext
        · simpa only [Prod.smul_fst, smul_eq_mul, mul_zero] using hx.2.1
        · simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
            (div_mul_cancel₀ x.1.2 hr).symm
      · simpa only [Prod.smul_snd, smul_eq_mul, mul_zero] using hx.2.2
    rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · have heq : x = ((0, a), 0) := by
        apply hcv.injOn_normalize_frontier hzero hx.1 haC
        rw [hdecomp a ha.ne, normalize_smul_of_pos (div_pos_of_neg_of_neg hyneg ha)]
      exact Or.inl heq
    · have heq : x = ((0, b), 0) := by
        apply hcv.injOn_normalize_frontier hzero hx.1 hbC
        rw [hdecomp b hb.ne', normalize_smul_of_pos (div_pos hypos hb)]
      exact Or.inr heq
  · rintro x (rfl | rfl)
    · exact ⟨haC, rfl, rfl⟩
    · exact ⟨hbC, rfl, rfl⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLSignedDiskCut
section
/-!
# Literal signed regions cut by an actual zero arc

The complete rim complement of a finite PL disk has one
nonzero sign. Density extends that sign to the whole disk,
and a prescribed rim witness selects it. Thus a proper zero
arc cuts out the actual signed subsets with their complete
rims. See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19
and M76 derivation 286o.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous scalar whose zeros lie in the specified
ball boundary is nonpositive on the whole ball whenever
it has one strictly negative value there. The witness may
lie on the boundary. See Alexander pp. 6--8 and
M76 derivation 286o. -/
theorem IsFinitePLBallPair.mapsTo_nonpos_of_zeros_in_boundary
    {d q : Set X} (hd : IsFinitePLBallPair E d q)
    (f : X → ℝ) (hf : ContinuousOn f d)
    (hzero : d ∩ {x | f x = 0} ⊆ q)
    (hneg : ∃ x ∈ d, f x < 0) : MapsTo f d (Iic 0) := by
  have hnonzero : ∀ x ∈ d \ q, f x ≠ 0 :=
    fun x hx hz => hx.2 (hzero ⟨hx.1, hz⟩)
  have hfc : ContinuousOn f (closure (d \ q)) := by
    rw [hd.closure_sdiff]
    exact hf
  rcases hd.isConnected_sdiff.isPreconnected.mapsTo_Ioi_or_Iio
      (hf.mono sdiff_subset) hnonzero with hpos | hnegative
  · have hweak := hpos.closure_of_continuousOn hfc
    rw [hd.closure_sdiff, closure_Ioi] at hweak
    obtain ⟨x, hx, hfx⟩ := hneg
    exact (not_lt_of_ge (hweak hx) hfx).elim
  · have hweak := hnegative.closure_of_continuousOn hfc
    rwa [hd.closure_sdiff, closure_Iio] at hweak

/-- The nonnegative form of the complete-boundary zero test.
A strictly positive point anywhere in the actual ball chooses
the weak sign on its entire carrier. See M76 derivation 286o. -/
theorem IsFinitePLBallPair.mapsTo_nonneg_of_zeros_in_boundary
    {d q : Set X} (hd : IsFinitePLBallPair E d q)
    (f : X → ℝ) (hf : ContinuousOn f d)
    (hzero : d ∩ {x | f x = 0} ⊆ q)
    (hpos : ∃ x ∈ d, 0 < f x) : MapsTo f d (Ici 0) := by
  have hneg : ∃ x ∈ d, -f x < 0 := by
    obtain ⟨x, hx, hfx⟩ := hpos
    exact ⟨x, hx, neg_neg_of_pos hfx⟩
  have hzero' : d ∩ {x | -f x = 0} ⊆ q :=
    fun x hx => hzero ⟨hx.1, neg_eq_zero.mp hx.2⟩
  have h := hd.mapsTo_nonpos_of_zeros_in_boundary (fun x => -f x)
    hf.neg hzero' hneg
  intro x hx
  change 0 ≤ f x
  exact neg_nonpos.mp (show -f x ≤ 0 from h hx)

variable [FiniteDimensional ℝ X]

/-- A proper interval which is the entire zero set of a
continuous disk scalar cuts the disk into its literal closed
signed halves. The supplied signed rim intervals and all
zero-arc points remain in the complete stated boundaries.
See Alexander pp. 6--8 and M76 derivation 286o. -/
theorem IsFinitePLBallPair.isFinitePLBallPair_signed_halves_of_zero_arc
    {s q W : Set X} {a b : X}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (f : X → ℝ) (hf : ContinuousOn f s)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hWzero : s ∩ {x | f x = 0} = W)
    (hqzero : q ∩ {x | f x = 0} = {a, b})
    (hU : IsFinitePLBallPair ℝ (q ∩ {x | f x ≤ 0}) {a, b})
    (hV : IsFinitePLBallPair ℝ (q ∩ {x | 0 ≤ f x}) {a, b})
    (hneg : ∃ x ∈ q, f x < 0) (hpos : ∃ x ∈ q, 0 < f x) :
    IsFinitePLBallPair (ℝ × ℝ) (s ∩ {x | f x ≤ 0})
        ((q ∩ {x | f x ≤ 0}) ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) (s ∩ {x | 0 ≤ f x})
        (W ∪ (q ∩ {x | 0 ≤ f x})) := by
  let U := q ∩ {x | f x ≤ 0}
  let V := q ∩ {x | 0 ≤ f x}
  have hUV : U ∩ V ⊆ ({a, b} : Set X) :=
    fun x hx => hqzero.subset ⟨hx.1.1, le_antisymm hx.1.2 hx.2.2⟩
  have hrim : U ∪ V = q := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      exact (le_total (f x) 0).elim
        (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hproper : W \ {a, b} ⊆ s \ q := by
    intro x hx
    have hz := hWzero.symm.subset hx.1
    exact ⟨hz.1, fun hxq => hx.2 (hqzero.subset ⟨hxq, hz.2⟩)⟩
  obtain ⟨d₀, d₁, hd₀, hd₁, hwhole, hcommon, _, _⟩ :=
    hs.exists_proper_arc_cut hU hV hW hab hUV hrim hproper
  have hd₀s : d₀ ⊆ s := subset_union_left.trans hwhole.subset
  have hd₁s : d₁ ⊆ s := subset_union_right.trans hwhole.subset
  have hnonpos : MapsTo f d₀ (Iic 0) := by
    apply hd₀.mapsTo_nonpos_of_zeros_in_boundary f (hf.mono hd₀s)
    · exact fun x hx => Or.inr (hWzero.subset ⟨hd₀s hx.1, hx.2⟩)
    · obtain ⟨x, hxq, hfx⟩ := hneg
      exact ⟨x, hd₀.1 (Or.inl ⟨hxq, hfx.le⟩), hfx⟩
  have hnonneg : MapsTo f d₁ (Ici 0) := by
    apply hd₁.mapsTo_nonneg_of_zeros_in_boundary f (hf.mono hd₁s)
    · exact fun x hx => Or.inl (hWzero.subset ⟨hd₁s hx.1, hx.2⟩)
    · obtain ⟨x, hxq, hfx⟩ := hpos
      exact ⟨x, hd₁.1 (Or.inr ⟨hxq, hfx.le⟩), hfx⟩
  have hd₀eq : d₀ = s ∩ {x | f x ≤ 0} := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨hd₀s hx, hnonpos hx⟩
    intro x hx
    rcases hwhole.symm.subset hx.1 with hx₀ | hx₁
    · exact hx₀
    · have hfx : f x = 0 := le_antisymm hx.2 (show 0 ≤ f x from hnonneg hx₁)
      have hxW : x ∈ W := hWzero.subset ⟨hx.1, hfx⟩
      exact (hcommon.symm.subset hxW).1
  have hd₁eq : d₁ = s ∩ {x | 0 ≤ f x} := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨hd₁s hx, hnonneg hx⟩
    intro x hx
    rcases hwhole.symm.subset hx.1 with hx₀ | hx₁
    · have hfx : f x = 0 := le_antisymm (show f x ≤ 0 from hnonpos hx₀) hx.2
      have hxW : x ∈ W := hWzero.subset ⟨hx.1, hfx⟩
      exact (hcommon.symm.subset hxW).2
    · exact hx₁
  exact ⟨hd₀eq ▸ hd₀, hd₁eq ▸ hd₁⟩

/-- The actual disk rim supplies both signed intervals from
its complete two-point zero set. Consequently an entire proper
zero interval gives finite PL disk models for both literal
closed sign regions, with exact complete rims. See Alexander
pp. 6--8 and M76 derivation 286o. -/
theorem IsFinitePLBallPair.signed_halves_of_zero_arc
    {s q W : Set X} {a b : X}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (f : X → ℝ) (hf : ContinuousOn f s)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hWzero : s ∩ {x | f x = 0} = W)
    (hqzero : q ∩ {x | f x = 0} = {a, b})
    (hneg : ∃ x ∈ q, f x < 0) (hpos : ∃ x ∈ q, 0 < f x) :
    IsFinitePLBallPair (ℝ × ℝ) (s ∩ {x | f x ≤ 0})
        ((q ∩ {x | f x ≤ 0}) ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) (s ∩ {x | 0 ≤ f x})
        (W ∪ (q ∩ {x | 0 ≤ f x})) := by
  have ha : a ∈ q := (hqzero.symm.subset (by simp)).1
  have hb : b ∈ q := (hqzero.symm.subset (by simp)).1
  obtain ⟨U, V, hU, hV, hUV, _⟩ := hs.exists_boundary_arcs ha hb hab
  have harcs := isFinitePLBallPair_signed_halves_of_arcs hU hV hUV f
    (hf.mono hs.1) hqzero hneg hpos
  exact hs.isFinitePLBallPair_signed_halves_of_zero_arc f hf hW hab hWzero
    hqzero harcs.1 harcs.2 hneg hpos

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexFrontierCoordinateQuadrants
section
/-!
# Literal coordinate quadrants on the actual convex target

The original two plane circles have exactly the retained
opposite-ray poles as intersection and have both strict signs.
Actual cap disks and proper zero-arc cuts therefore give all
four coordinate quadrants with their complete two-arc rims.
See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19 and
M76 derivation 286q.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

/-- The complete height/transverse coordinate quadrants of
a finite convex three-dimensional frontier are actual finite
PL disks. Their four bounding arcs have exactly the two given
opposite-ray poles as endpoints. A true Boolean label means
the nonpositive side; a false label means the nonnegative side.
Both original pole distances are retained. See Alexander
pp. 6--8 and M76 derivation 286q. -/
theorem isFinitePLBallPair_coordinate_frontier_quadrants
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (haC : ((0, a), 0) ∈ frontier C) (hbC : ((0, b), 0) ∈ frontier C) :
    (∀ i : Bool, IsFinitePLBallPair ℝ
      (frontier C ∩ {x | x.1.1 = 0 ∧ (if i then x.2 ≤ 0 else 0 ≤ x.2)})
      {((0, a), 0), ((0, b), 0)}) ∧
    (∀ i : Bool, IsFinitePLBallPair ℝ
      (frontier C ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)})
      {((0, a), 0), ((0, b), 0)}) ∧
    ∀ i j : Bool, IsFinitePLBallPair (ℝ × ℝ)
      (frontier C ∩ {x | (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧
        (if j then x.2 ≤ 0 else 0 ≤ x.2)})
      ((frontier C ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
        (frontier C ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)})) := by
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let R := frontier C ∩ {x | A x = 0}
  let T := frontier C ∩ {x | B x = 0}
  let marks : Set ((ℝ × ℝ) × ℝ) := {((0, a), 0), ((0, b), 0)}
  have hab : (((0, a), 0) : (ℝ × ℝ) × ℝ) ≠ ((0, b), 0) := by
    intro heq
    have hab' : a = b := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) heq
    exact (ha.trans hb).ne hab'
  obtain ⟨p₀, q₀, hp₀, hq₀, hBp₀, hAp₀, hBq₀, hAq₀⟩ :=
    hC.exists_frontier_and_interior_linear_sign hcv hzero B (-A)
      (v := ((-1, 0), 0)) rfl (by norm_num [A])
  obtain ⟨p₁, q₁, hp₁, hq₁, hBp₁, hAp₁, hBq₁, hAq₁⟩ :=
    hC.exists_frontier_and_interior_linear_sign hcv hzero B A
      (v := ((1, 0), 0)) rfl (by norm_num [A])
  obtain ⟨p₂, q₂, hp₂, hq₂, hAp₂, hBp₂, hAq₂, hBq₂⟩ :=
    hC.exists_frontier_and_interior_linear_sign hcv hzero A (-B)
      (v := ((0, 0), -1)) rfl (by norm_num [B])
  obtain ⟨p₃, q₃, hp₃, hq₃, hAp₃, hBp₃, hAq₃, hBq₃⟩ :=
    hC.exists_frontier_and_interior_linear_sign hcv hzero A B
      (v := ((0, 0), 1)) rfl (by norm_num [B])
  have hRneg : ∃ x ∈ R, B x < 0 :=
    ⟨p₂, ⟨hp₂, hAp₂⟩, neg_pos.mp hBp₂⟩
  have hRpos : ∃ x ∈ R, 0 < B x := ⟨p₃, ⟨hp₃, hAp₃⟩, hBp₃⟩
  have hTneg : ∃ x ∈ T, A x < 0 :=
    ⟨p₀, ⟨hp₀, hBp₀⟩, neg_pos.mp hAp₀⟩
  have hTpos : ∃ x ∈ T, 0 < A x := ⟨p₁, ⟨hp₁, hBp₁⟩, hAp₁⟩
  have haxis := hcv.frontier_inter_coordinate_planes_eq_poles hzero ha hb haC hbC
  have hRzero : R ∩ {x | B x = 0} = marks := by
    change R ∩ {x | B x = 0} = {((0, a), 0), ((0, b), 0)}
    rw [← haxis]
    ext x
    change ((x ∈ frontier C ∧ x.1.1 = 0) ∧ x.2 = 0) ↔
      (x ∈ frontier C ∧ x.1.1 = 0 ∧ x.2 = 0)
    exact and_assoc
  have hTzero : T ∩ {x | A x = 0} = marks := by
    change T ∩ {x | A x = 0} = {((0, a), 0), ((0, b), 0)}
    rw [← haxis]
    ext x
    change ((x ∈ frontier C ∧ x.2 = 0) ∧ x.1.1 = 0) ↔
      (x ∈ frontier C ∧ x.1.1 = 0 ∧ x.2 = 0)
    exact ⟨fun hx => ⟨hx.1.1, hx.2, hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × ℝ) + 1 := by simp [Module.finrank_prod]
  have hHpos : IsFinitePLBallPair (ℝ × ℝ) (frontier C ∩ {x | 0 ≤ A x}) R :=
    K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hKC A.toAffineMap
      ⟨q₀, hq₀, neg_pos.mp hAq₀⟩ ⟨0, hzero, A.map_zero⟩ hdim
  have hHneg : IsFinitePLBallPair (ℝ × ℝ) (frontier C ∩ {x | A x ≤ 0}) R := by
    have hcap := K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hKC
      (-A).toAffineMap (F := ℝ × ℝ)
      ⟨q₁, hq₁, neg_neg_of_pos hAq₁⟩ ⟨0, hzero, (-A).map_zero⟩ hdim
    simpa only [R, LinearMap.coe_toAffineMap, LinearMap.neg_apply,
      neg_nonneg, neg_eq_zero] using hcap
  have hZpos : IsFinitePLBallPair (ℝ × ℝ) (frontier C ∩ {x | 0 ≤ B x}) T :=
    K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hKC B.toAffineMap
      ⟨q₂, hq₂, neg_pos.mp hBq₂⟩ ⟨0, hzero, B.map_zero⟩ hdim
  have hRa : ((0, a), 0) ∈ R := (hRzero.symm.subset (by simp [marks])).1
  have hRb : ((0, b), 0) ∈ R := (hRzero.symm.subset (by simp [marks])).1
  obtain ⟨U, V, hU, hV, hUV, _⟩ := hHpos.exists_boundary_arcs hRa hRb hab
  have hRarcs := isFinitePLBallPair_signed_halves_of_arcs hU hV hUV B
    B.continuous_of_finiteDimensional.continuousOn hRzero hRneg hRpos
  have hTa : ((0, a), 0) ∈ T := (hTzero.symm.subset (by simp [marks])).1
  have hTb : ((0, b), 0) ∈ T := (hTzero.symm.subset (by simp [marks])).1
  obtain ⟨U', V', hU', hV', hUV', _⟩ := hZpos.exists_boundary_arcs hTa hTb hab
  have hTarcs := isFinitePLBallPair_signed_halves_of_arcs hU' hV' hUV' A
    A.continuous_of_finiteDimensional.continuousOn hTzero hTneg hTpos
  let H (i : Bool) := frontier C ∩ {x | if i then A x ≤ 0 else 0 ≤ A x}
  let W (i : Bool) := T ∩ {x | if i then A x ≤ 0 else 0 ≤ A x}
  have hH (i : Bool) : IsFinitePLBallPair (ℝ × ℝ) (H i) R := by
    cases i
    · exact hHpos
    · exact hHneg
  have hW (i : Bool) : IsFinitePLBallPair ℝ (W i) marks := by
    cases i
    · exact hTarcs.2
    · exact hTarcs.1
  have hHW (i : Bool) : H i ∩ {x | B x = 0} = W i := by
    ext x
    change ((x ∈ frontier C ∧ (if i then A x ≤ 0 else 0 ≤ A x)) ∧ B x = 0) ↔
      ((x ∈ frontier C ∧ B x = 0) ∧ (if i then A x ≤ 0 else 0 ≤ A x))
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩,
      fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  have hcuts (i : Bool) := (hH i).isFinitePLBallPair_signed_halves_of_zero_arc B
    B.continuous_of_finiteDimensional.continuousOn (hW i) hab (hHW i)
    hRzero hRarcs.1 hRarcs.2 hRneg hRpos
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i
    · simpa [R, A, B, inter_assoc, ← ofPred_and] using hRarcs.2
    · simpa [R, A, B, inter_assoc, ← ofPred_and] using hRarcs.1
  · intro i
    cases i
    · simpa [T, A, B, inter_assoc, ← ofPred_and] using hTarcs.2
    · simpa [T, A, B, inter_assoc, ← ofPred_and] using hTarcs.1
  · intro i j
    cases j
    · simpa [H, W, R, T, A, B, inter_assoc, ← ofPred_and, union_comm] using (hcuts i).2
    · simpa [H, W, R, T, A, B, inter_assoc, ← ofPred_and] using (hcuts i).1

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneStandardBoundaryPair
section
/-!
# Literal halfspace and half-plane coordinates at a proper disk boundary

Construct the standard cube caps and proper coordinate link internally.
The same conical pair chart then identifies the actual manifold
halfspace and whole proper disk section. See Hamilton 1976, p.67,
Hudson 1969, pp.15--19 and M76 derivation353.
-/

set_option autoImplicit false

open Set Metric Geometry CoordinateHalfBoxes

namespace PoincareMT.M76.HamiltonIndexOne

local notation "V" => ((ℝ × ℝ) × ℝ)

private theorem cone_frontier_sector {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C S : Set E}
    (hC : IsCompact C) (hcv : Convex ℝ C) (h0 : (0 : E) ∈ interior C)
    (hS0 : (0 : E) ∈ S)
    (hscale : ∀ (t : ℝ), 0 < t → ∀ x : E, t • x ∈ S ↔ x ∈ S)
    (hne : (frontier C ∩ S).Nonempty) :
    convexJoin ℝ {0} (frontier C ∩ S) = C ∩ S := by
  have hsub : convexJoin ℝ {(0 : E)} (frontier C ∩ S) ⊆ C :=
    convexJoin_subset (singleton_subset_iff.mpr (interior_subset h0))
      (inter_subset_left.trans hC.isClosed.frontier_subset) hcv
  ext x
  constructor
  · intro hx
    refine ⟨hsub hx, ?_⟩
    obtain ⟨y, hy, t, ht, rfl⟩ := (mem_convexJoin_zero_iff _ x).mp hx
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_smul] using hS0
    · exact (hscale t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) y).mpr hy.2
  · intro hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact (mem_convexJoin_zero_iff _ x).mpr
        ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨y, hy, t, ht, hxy⟩ := hC.exists_frontier_pos_smul hcv h0 hx.1 hx0
      exact (mem_convexJoin_zero_iff _ x).mpr
        ⟨y, ⟨hy, (hscale t ht.1 y).mp (hxy ▸ hx.2)⟩, t, ⟨ht.1.le, ht.2⟩, hxy⟩

/-- A proper finite PL link interval in a convex halfspace cap gives
an actual ambient pair chart with literal halfspace and transverse
half-plane coordinates. The target model and all its cap data are
constructed internally. See Hamilton p.67 and M76 derivation353. -/
theorem exists_standard_boundary_pair_chart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C S w : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (h0 : (0 : E) ∈ interior C)
    (A : E →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ interior C, A x < 0)
    (hpos : ∃ x ∈ interior C, 0 < A x)
    {a b : E} (hab : a ≠ b)
    (ha : a ∈ frontier C) (hb : b ∈ frontier C)
    (ha0 : A a = 0) (hb0 : A b = 0)
    (hw : IsFinitePLBallPair ℝ w {a, b})
    (hproper : w \ {a, b} ⊆
      (frontier C ∩ {x | 0 ≤ A x}) \ (frontier C ∩ {x | A x = 0}))
    (hsection : S ∩ C = convexJoin ℝ {0} w) :
    ∃ H : OpenPartialHomeomorph E V,
      H.source = interior C ∧ H.target = interior (box 1) ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧ H 0 = 0 ∧
      (∀ x ∈ H.source, 0 ≤ A x ↔ 0 ≤ (H x).1.1) ∧
      ∀ x ∈ H.source, x ∈ S ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
  let p := frontier C ∩ {x | 0 ≤ A x}
  let n := frontier C ∩ {x | A x ≤ 0}
  let q := frontier C ∩ {x | A x = 0}
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simpa [Module.finrank_prod] using hdim
  have hp : IsFinitePLBallPair (ℝ × ℝ) p q :=
    K.isFinitePLBallPair_convex_frontier_affine_cap hK hC hcv hKC A.toAffineMap
      hneg ⟨0, h0, A.map_zero⟩ hdim'
  have hn : IsFinitePLBallPair (ℝ × ℝ) n q := by
    have hn' : ∃ x ∈ interior C, (-A) x < 0 := by
      obtain ⟨x, hx, hxA⟩ := hpos
      exact ⟨x, hx, neg_neg_of_pos hxA⟩
    simpa only [LinearMap.coe_toAffineMap, LinearMap.neg_apply, neg_nonneg,
      neg_eq_zero] using K.isFinitePLBallPair_convex_frontier_affine_cap
        hK hC hcv hKC (-A).toAffineMap hn' ⟨0, h0, (-A).map_zero⟩ hdim'
  have hpn : p ∪ n = frontier C := by
    ext x
    change ((x ∈ frontier C ∧ 0 ≤ A x) ∨ (x ∈ frontier C ∧ A x ≤ 0)) ↔ _
    exact ⟨fun hx => hx.elim And.left And.left,
      fun hx => (le_total 0 (A x)).elim (fun h => Or.inl ⟨hx, h⟩)
        (fun h => Or.inr ⟨hx, h⟩)⟩
  have hpi : p ∩ n = q := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.ge⟩, hx.1, hx.2.le⟩⟩
  have hbox := box_ballPair (by norm_num : (0 : ℝ) < 1)
  have hbcv : Convex ℝ (box 1) := by
    rw [box_eq_closedBall]
    exact convex_closedBall (0 : V) 1
  have hb0' := zero_mem_interior_box (by norm_num : (0 : ℝ) < 1)
  have hboxcopy := hbox
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := hboxcopy
  let L : V →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P := frontier (box 1) ∩ {x : V | 0 ≤ x.1.1}
  let N := frontier (box 1) ∩ {x : V | x.1.1 ≤ 0}
  let Q := frontier (box 1) ∩ {x : V | x.1.1 = 0}
  let W := frontier (box 1) ∩ {x : V | 0 ≤ x.1.1 ∧ x.2 = 0}
  let c : V := ((0, -1), 0)
  let d : V := ((0, 1), 0)
  have hcd : c ≠ d := by
    intro h
    have hh := congrArg (fun x : V => x.1.2) h
    norm_num [c, d] at hh
  have hc : c ∈ frontier (box 1) := by
    rw [box_eq_closedBall, frontier_closedBall _ one_ne_zero]
    norm_num [c, mem_sphere_zero_iff_norm, Prod.norm_def]
  have hd : d ∈ frontier (box 1) := by
    rw [box_eq_closedBall, frontier_closedBall _ one_ne_zero]
    norm_num [d, mem_sphere_zero_iff_norm, Prod.norm_def]
  have hbn : ∃ x ∈ interior (box 1), L x < 0 := by
    refine ⟨((-1 / 2, 0), 0), ?_, by norm_num [L]⟩
    rw [box_eq_closedBall, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num [mem_ball_zero_iff, Prod.norm_def]
  have hbp : ∃ x ∈ interior (box 1), (-L) x < 0 := by
    refine ⟨((1 / 2, 0), 0), ?_, by norm_num [L]⟩
    rw [box_eq_closedBall, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num [mem_ball_zero_iff, Prod.norm_def]
  have hP : IsFinitePLBallPair (ℝ × ℝ) P Q :=
    J.isFinitePLBallPair_convex_frontier_affine_cap hJ hbox.isCompact hbcv hJs
      L.toAffineMap hbn ⟨0, hb0', L.map_zero⟩ (by simp [Module.finrank_prod])
  have hN : IsFinitePLBallPair (ℝ × ℝ) N Q := by
    simpa [N, Q, L] using J.isFinitePLBallPair_convex_frontier_affine_cap
        hJ hbox.isCompact hbcv hJs (-L).toAffineMap hbp
        ⟨0, hb0', (-L).map_zero⟩ (by simp [Module.finrank_prod])
  have hPN : P ∪ N = frontier (box 1) := by
    ext x
    change ((x ∈ frontier (box 1) ∧ 0 ≤ x.1.1) ∨
      (x ∈ frontier (box 1) ∧ x.1.1 ≤ 0)) ↔ _
    exact ⟨fun hx => hx.elim And.left And.left,
      fun hx => (le_total 0 x.1.1).elim (fun h => Or.inl ⟨hx, h⟩)
        (fun h => Or.inr ⟨hx, h⟩)⟩
  have hPI : P ∩ N = Q := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.ge⟩, hx.1, hx.2.le⟩⟩
  have hW : IsFinitePLBallPair ℝ W {c, d} := by
    have hh := (J.isFinitePLBallPair_coordinate_frontier_quadrants hJ hbox.isCompact
      hbcv hJs hb0' (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1) hc hd).2.1 false
    simpa [W, c, d, and_comm] using hh
  have haxis := hbcv.frontier_inter_coordinate_planes_eq_poles hb0'
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) hc hd
  have hProper : W \ {c, d} ⊆ P \ Q := by
    intro x hx
    refine ⟨⟨hx.1.1, hx.1.2.1⟩, ?_⟩
    intro hxQ
    exact hx.2 (haxis ▸ ⟨hx.1.1, hxQ.2, hx.1.2.2⟩)
  obtain ⟨H, hHs, hHt, hHPL, hiHPL, hH0, hcap, harc⟩ :=
    exists_conical_boundary_pair_chart (by simpa [Module.finrank_prod] using hdim)
      hC hbox.isCompact hcv hbcv h0 hb0' hp hn hP hN hpn hpi hPN hPI hw hW
      hab hcd ⟨ha, ha0⟩ ⟨hb, hb0⟩ ⟨hc, rfl⟩ ⟨hd, rfl⟩ hproper hProper
  have hconeSource : convexJoin ℝ {(0 : E)} p = C ∩ {x | 0 ≤ A x} := by
    apply cone_frontier_sector hC hcv h0 (by simp)
    · intro t ht x
      change 0 ≤ A (t • x) ↔ 0 ≤ A x
      rw [map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left ht]
    · exact ⟨a, ha, by change 0 ≤ A a; rw [ha0]⟩
  have hconeCap : convexJoin ℝ {(0 : V)} P = box 1 ∩ {x : V | 0 ≤ x.1.1} := by
    apply cone_frontier_sector hbox.isCompact hbcv hb0' (by norm_num)
    · intro t ht x
      change 0 ≤ t * x.1.1 ↔ 0 ≤ x.1.1
      exact mul_nonneg_iff_of_pos_left ht
    · exact ⟨c, hc, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hconeArc : convexJoin ℝ {(0 : V)} W =
      box 1 ∩ {x : V | 0 ≤ x.1.1 ∧ x.2 = 0} := by
    apply cone_frontier_sector hbox.isCompact hbcv hb0' (by norm_num)
    · intro t ht x
      change (0 ≤ t * x.1.1 ∧ t * x.2 = 0) ↔ (0 ≤ x.1.1 ∧ x.2 = 0)
      simp only [mul_nonneg_iff_of_pos_left ht, mul_eq_zero, ht.ne', false_or]
    · exact ⟨c, hc, by change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) = 0; exact ⟨le_rfl, rfl⟩⟩
  refine ⟨H, hHs, hHt, hHPL, hiHPL, hH0, ?_, ?_⟩
  · intro x hx
    have hxC : x ∈ C := interior_subset (hHs ▸ hx)
    have hyD : H x ∈ box 1 := interior_subset (hHt ▸ H.map_source hx)
    simpa only [hconeSource, hconeCap, mem_inter_iff, mem_ofPred_eq,
      hxC, hyD, true_and] using hcap x hx
  · intro x hx
    have hxC : x ∈ C := interior_subset (hHs ▸ hx)
    have hyD : H x ∈ box 1 := interior_subset (hHt ▸ H.map_source hx)
    simpa only [← hsection, hconeArc, mem_inter_iff, mem_ofPred_eq,
      hxC, hyD, and_true, true_and] using harc x hx

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.HamiltonProperDiskBoundaryLink
section
/-!
# The marked boundary link of an actual finite PL halfplane patch

The source link is the radial model of a convex boundary cap in dimension
two. The actual embedded image retains its whole link and equator, giving
the proper interval and complete cone needed by the ambient pair chart.
See Hudson1969, pp.12--19 and M76 derivations351a/353.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

private theorem linear_signs_in_zero_neighborhood {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (h0 : (0 : E) ∈ interior C)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) :
    (∃ x ∈ interior C, A x < 0) ∧ ∃ x ∈ interior C, 0 < A x := by
  obtain ⟨v, hv⟩ := LinearMap.surjective hA (1 : ℝ)
  let U : Set ℝ := (fun t : ℝ => t • v) ⁻¹' interior C
  have hU : IsOpen U := isOpen_interior.preimage (continuous_id.smul continuous_const)
  have h0U : (0 : ℝ) ∈ U := by
    change (0 : ℝ) • v ∈ interior C
    simpa only [zero_smul] using h0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hp : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hn : -(ε / 2) ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  refine ⟨⟨-(ε / 2) • v, hεU hn, ?_⟩, ⟨(ε / 2) • v, hεU hp, ?_⟩⟩
  · rw [map_smul, hv, smul_eq_mul, mul_one]
    exact neg_neg_of_pos (half_pos hε)
  · rw [map_smul, hv, smul_eq_mul, mul_one]
    exact half_pos hε

private theorem finite_triangulation_of_linear_unit_halfspaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {C : Set E} (hC : IsCompact C)
    (L : ι → E →ₗ[ℝ] ℝ) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ J.space = C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let A : ι → E →ᵃ[ℝ] ℝ := fun i =>
    (L i).toAffineMap - AffineMap.const ℝ E 1
  let H := Finset.univ.image A
  apply hC.exists_finite_triangulation_of_halfspaces H
  rw [hrep]
  ext x
  simp only [H, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, A, AffineMap.coe_sub, Pi.sub_apply,
    LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]

/-- The actual source vertex link of a finite halfplane patch is a
finite PL interval, with precisely its zero-height points as boundary.
The halfplane germ applies to the whole carrier. See derivation351a. -/
theorem isFinitePLBallPair_link_of_halfplane_germ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (hdim : Module.finrank ℝ E = 2)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h0K : (0 : E) ∈ K.vertices)
    (B : E →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (hpositive : ∀ x ∈ K.space, 0 ≤ B x)
    {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hlocal : ∀ x ∈ U, x ∈ K.space ↔ 0 ≤ B x) :
    IsFinitePLBallPair ℝ (K.link 0).space
      ((K.link 0).space ∩ {x | B x = 0}) := by
  classical
  let coords : E ≃L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, L, _, hC, hcv, h0C, hCU, hdisj, hstar, hL, hrep, _, _⟩ :=
    K.exists_small_closedStar_halfspace_neighborhood hK h0K hU h0U coords
  obtain ⟨J, hJ, hJC⟩ := finite_triangulation_of_linear_unit_halfspaces hC L hrep
  obtain ⟨hnegative, _⟩ := linear_signs_in_zero_neighborhood h0C B hB
  have hcap := J.isFinitePLBallPair_convex_frontier_affine_cap (F := ℝ)
    hJ hC hcv hJC B.toAffineMap hnegative ⟨0, h0C, B.map_zero⟩
      (by simpa using hdim)
  have hsection : (K.closedStar 0).space ∩ frontier C =
      frontier C ∩ {x | 0 ≤ B x} := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      exact ⟨hxC, hpositive x (SimplicialComplex.space_subset_of_le
        (show K.closedStar 0 ≤ K from fun _ hs => hs.1) hx)⟩
    · rintro ⟨hxC, hxB⟩
      have hxC' := hC.isClosed.frontier_subset hxC
      exact ⟨(hstar.subset ⟨(hlocal x (hCU hxC')).mpr hxB, hxC'⟩).1, hxC⟩
  have hrespect : (K.link 0).RespectsAffineHyperplane B.toAffineMap := by
    intro s hs
    exact Or.inr (fun x hx => hpositive x (K.convexHull_subset_space hs.1 hx))
  obtain ⟨e, he, hezero⟩ :=
    K.exists_finitePL_link_convex_frontier_chart_preserving_zero hK B hrespect
      hC hcv h0C hdisj L hL hrep
  let d := e.trans (Homeomorph.setCongr hsection)
  have hd : d.IsFinitePL := he.setCongr rfl hsection
  apply hcap.of_homeomorph inter_subset_left d hd
  intro x
  change ((x : E) ∈ (K.link 0).space ∧ B x = 0) ↔
    ((d x : E) ∈ frontier C ∧ B (d x : E) = 0)
  exact ⟨fun hx => ⟨(d x).property.1, (hezero x).mpr hx.2⟩,
    fun hx => ⟨x.property, (hezero x).mp hx.2⟩⟩

/-- An actual finite PL embedding of a halfplane patch has a boundary
pair chart retaining its complete local image and whole ambient zero
plane. All interval, endpoint and cone data are constructed internally.
The original marked disk supplies these patch hypotheses in351a. -/
theorem exists_pair_chart_of_finitePL_halfplane_patch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {Q : Set (Fin 2 → ℝ)} {S V : Set E}
    {f : (Fin 2 → ℝ) → E} (hf : FinitePiecewiseAffineOn f Q)
    (hinj : InjOn f Q) (hf0 : f 0 = 0) (h0Q : (0 : Fin 2 → ℝ) ∈ Q)
    (B : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (hQpositive : ∀ x ∈ Q, 0 ≤ B x)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (h0U : (0 : Fin 2 → ℝ) ∈ U)
    (hQlocal : ∀ x ∈ U, x ∈ Q ↔ 0 ≤ B x)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (hfpositive : ∀ x ∈ Q, 0 ≤ A (f x))
    (hfzero : ∀ x ∈ Q, A (f x) = 0 ↔ B x = 0)
    (hV : IsOpen V) (h0V : (0 : E) ∈ V)
    (hfull : S ∩ V = (f '' Q) ∩ V) :
    ∃ H : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      (0 : E) ∈ H.source ∧ H.source ⊆ V ∧
      H.target = interior (CoordinateHalfBoxes.box 1) ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧ H 0 = 0 ∧
      (∀ x ∈ H.source, 0 ≤ A x ↔ 0 ≤ (H x).1.1) ∧
      ∀ x ∈ H.source, x ∈ S ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
  classical
  obtain ⟨K, hK, hKQ, hfK⟩ := hf
  obtain ⟨D, hD, hDK, h0D⟩ := K.exists_finite_subdivision_with_vertices hK {0}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKQ] using h0Q)
  have hDs : D.space = Q := hDK.space_eq.trans hKQ
  have hvertex : (0 : Fin 2 → ℝ) ∈ D.vertices := h0D (by simp)
  have hfD : D.AffineOnFaces f := hDK.affineOnFaces hfK
  have hinjD : InjOn f D.space := hinj.mono hDs.subset
  have hsource := isFinitePLBallPair_link_of_halfplane_germ (by simp) D hD
    hvertex B hB (fun x hx => hQpositive x (hDs.subset hx)) hU h0U
      (fun x hx => by rw [hDs]; exact hQlocal x hx)
  let M := hfD.embeddedImage hinjD
  have hM : M.faces.Finite := hfD.embeddedImage_finite hinjD hD
  have hMs : M.space = f '' Q := by rw [hfD.embeddedImage_space, hDs]
  have h0M : (0 : E) ∈ M.vertices := by
    rw [hfD.embeddedImage_vertices]
    exact ⟨0, hvertex, hf0⟩
  have hMpositive (x : E) (hx : x ∈ M.space) : 0 ≤ A x := by
    rw [hMs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hfpositive y hy
  have hlink : (M.link 0).space = f '' (D.link 0).space := by
    simpa only [hf0] using hfD.embeddedImage_link_space hinjD hvertex
  have hlinksub : (D.link 0).space ⊆ D.space :=
    SimplicialComplex.space_subset_of_le (fun _ hs => hs.1)
  have hfLink : (D.link 0).AffineOnFaces f := fun s hs => hfD s hs.1
  let d := (hfLink.homeomorphImage (SimplicialComplex.finite_link_faces hD 0)
    (hinjD.mono hlinksub)).trans (Homeomorph.setCongr hlink.symm)
  have hd : d.IsFinitePL :=
    ⟨f, ⟨D.link 0, SimplicialComplex.finite_link_faces hD 0, rfl, hfLink⟩,
      fun _ => rfl⟩
  have htarget : IsFinitePLBallPair ℝ (M.link 0).space
      ((M.link 0).space ∩ {x | A x = 0}) := by
    apply hsource.of_homeomorph inter_subset_left d.symm hd.symm
    intro x
    have hfx : f (d.symm x) = (x : E) := congrArg Subtype.val (d.apply_symm_apply x)
    have hz := hfzero (d.symm x) (hDs.subset (hlinksub (d.symm x).property))
    rw [hfx] at hz
    exact ⟨fun hx => ⟨(d.symm x).property, hz.mp hx.2⟩,
      fun hx => ⟨x.property, hz.mpr hx.2⟩⟩
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, L, _, hC, hcv, h0C, hCV, hdisj, hstar, hL, hrep, _, _⟩ :=
    M.exists_small_closedStar_halfspace_neighborhood hM h0M hV h0V coords
  obtain ⟨J, hJ, hJC⟩ := finite_triangulation_of_linear_unit_halfspaces hC L hrep
  have hrespect : (M.link 0).RespectsAffineHyperplane A.toAffineMap := by
    intro s hs
    exact Or.inr (fun x hx => hMpositive x (M.convexHull_subset_space hs.1 hx))
  obtain ⟨e, he, hezero⟩ :=
    M.exists_finitePL_link_convex_frontier_chart_preserving_zero hM A hrespect
      hC hcv h0C hdisj L hL hrep
  let w := (M.closedStar 0).space ∩ frontier C
  have hw : IsFinitePLBallPair ℝ w (w ∩ {x | A x = 0}) := by
    apply htarget.of_homeomorph inter_subset_left e.symm he.symm
    intro x
    have hz := hezero (e.symm x)
    rw [e.apply_symm_apply] at hz
    exact ⟨fun hx => ⟨(e.symm x).property, hz.mp hx.2⟩,
      fun hx => ⟨x.property, hz.mpr hx.2⟩⟩
  obtain ⟨a, b, hab, hboundary⟩ := hw.exists_boundary_eq_pair
  have ha : a ∈ w ∩ {x | A x = 0} := hboundary.symm.subset (Or.inl rfl)
  have hb : b ∈ w ∩ {x | A x = 0} := hboundary.symm.subset (Or.inr rfl)
  have hwab : IsFinitePLBallPair ℝ w {a, b} := hboundary ▸ hw
  have hproper : w \ {a, b} ⊆
      (frontier C ∩ {x | 0 ≤ A x}) \ (frontier C ∩ {x | A x = 0}) := by
    intro x hx
    refine ⟨⟨hx.1.2, hMpositive x (SimplicialComplex.space_subset_of_le
      (show M.closedStar 0 ≤ M from fun _ hs => hs.1) hx.1.1)⟩, ?_⟩
    exact fun hz => hx.2 (hboundary.subset ⟨hx.1, hz.2⟩)
  have hSC : S ∩ C = M.space ∩ C := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      exact ⟨hMs.symm.subset (hfull.subset ⟨hx, hCV hxC⟩).1, hxC⟩
    · rintro ⟨hx, hxC⟩
      exact ⟨(hfull.symm.subset ⟨hMs.subset hx, hCV hxC⟩).1, hxC⟩
  have hcone : S ∩ C = convexJoin ℝ {0} w := by
    rw [hSC, hstar]
    exact (M.convexJoin_closedStar_frontier_eq_inter hC hcv h0C hdisj
      ⟨a, ha.1⟩).symm
  obtain ⟨hnegative, hpositive⟩ := linear_signs_in_zero_neighborhood h0C A hA
  obtain ⟨H, hHs, hHt, hH, hHi, hH0, hHA, hHS⟩ :=
    exists_standard_boundary_pair_chart hdim J hJ hC hcv hJC h0C A
      hnegative hpositive hab ha.1.2 hb.1.2 ha.2 hb.2 hwab hproper hcone
  exact ⟨H, hHs.symm.subset h0C, fun _ hx => hCV (interior_subset (hHs.subset hx)),
    hHt, hH, hHi, hH0, hHA, hHS⟩

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.BoundaryCharts.AtlasPatch
section
/-!
# Actual original-atlas boundary surface pair charts

The source and domain halfspace equations give a finite embedded
half-plane patch. The original embedding identifies its whole local
image with the full surface image. See rigidity derivation012, section4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The actual original source and target halfspace charts,
together with an embedded polyhedral map and its exact signs,
produce a complete original-X boundary pair chart. No local surface
flattening or normal product is assumed. See rigidity012. -/
theorem exists_original_boundary_source_pair_chart
    {V X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3}
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → X} (hj : PolyhedralPLInCharts e j K.space)
    (hemb : Topology.IsEmbedding (fun z : K.space => j z))
    (z : K.space) (H : OpenPartialHomeomorph V V2)
    (hzH : (z : V) ∈ H.source) (hHz : H z = 0)
    (hHi : LocallyPiecewiseAffineOn H.symm H.target)
    (B : V2 →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (hhalf : ∀ x ∈ H.source, x ∈ K.space ↔ 0 ≤ B (H x))
    (G : OpenPartialHomeomorph X V3)
    (hcompat : ∀ i, (e i).symm.trans G ∈ piecewiseAffineGroupoid V3)
    (hzG : j z ∈ G.source) (hGz : G (j z) = 0)
    (A : V3 →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (hpositive : ∀ x ∈ K.space, j x ∈ G.source → 0 ≤ A (G (j x)))
    (hzero : ∀ x ∈ K.space, x ∈ H.source → j x ∈ G.source →
      (A (G (j x)) = 0 ↔ B (H x) = 0)) :
    ∃ C : OpenPartialHomeomorph X C3,
      j z ∈ C.source ∧ C.source ⊆ G.source ∧
      C.target = interior (CoordinateHalfBoxes.box 1) ∧ C (j z) = 0 ∧
      (∀ x ∈ C.source, 0 ≤ A (G x) ↔ 0 ≤ (C x).1.1) ∧
      (∀ x ∈ C.source, x ∈ j '' K.space ↔ 0 ≤ (C x).1.1 ∧ (C x).2 = 0) ∧
      ∀ i,
        LocallyPiecewiseAffineOn ((e i).symm.trans C) ((e i).symm.trans C).source ∧
        LocallyPiecewiseAffineOn (C.symm.trans (e i)) (C.symm.trans (e i)).source := by
  classical
  obtain ⟨N, W, hN, hNK, hW, hzW, hWN, hNG, hcoords⟩ :=
    hj.exists_finite_compatible_chart_patch K hK G hcompat z hzG
  have hzN : (z : V) ∈ N.space := hWN ⟨z, hzW, rfl⟩
  obtain ⟨v, T, hT, hNT, hv, hvcoords⟩ := hcoords.exists_locallyPiecewiseAffine_extension
  have hvj (x : V) (hx : x ∈ N.space) : v x = G (j x) := hvcoords hx
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hzO : (z : V) ∈ O := by
    change z ∈ (Subtype.val : K.space → V) ⁻¹' O
    rwa [hOW]
  have hON : O ∩ K.space ⊆ N.space := by
    intro x hx
    have hxW : (⟨x, hx.2⟩ : K.space) ∈ W := by rw [← hOW]; exact hx.1
    exact hWN ⟨⟨x, hx.2⟩, hxW, rfl⟩
  let U := H.target ∩ H.symm ⁻¹' (T ∩ O)
  have hU : IsOpen U := H.isOpen_inter_preimage_symm (hT.inter hO)
  have hHinv0 : H.symm 0 = (z : V) :=
    (congrArg H.symm hHz.symm).trans (H.left_inv hzH)
  have h0U : (0 : V2) ∈ U := by
    refine ⟨hHz ▸ H.map_source hzH, ?_⟩
    change H.symm 0 ∈ T ∩ O
    rw [hHinv0]
    exact ⟨hNT hzN, hzO⟩
  let f : V2 → V3 := v ∘ H.symm
  have hflocal : LocallyPiecewiseAffineOn f U :=
    (hv.comp hHi).mono hU (fun x hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨C0, forms, _, hC0, _, h0C0, hC0U, _, hrep, _, _⟩ :=
    hU.exists_small_convex_halfspace_frontier h0U (ContinuousLinearEquiv.refl ℝ V2)
  let Q := C0 ∩ {x | 0 ≤ B x}
  have hQc : IsCompact Q := hC0.inter_right
    (isClosed_le continuous_const B.continuous_of_finiteDimensional)
  let bounds : Finset (V2 →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (forms i).toAffineMap - AffineMap.const ℝ V2 1)
  have hbounds : C0 = {x | ∀ a ∈ bounds, a x ≤ 0} := by
    rw [hrep]
    ext x
    simp only [bounds, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_sub,
      Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
  have hQrep : Q = {x | ∀ a ∈ insert (-B.toAffineMap) bounds, a x ≤ 0} := by
    ext x
    simp only [Q, mem_inter_iff, hbounds, mem_ofPred_eq, Finset.mem_insert,
      forall_eq_or_imp]
    change ((∀ a ∈ bounds, a x ≤ 0) ∧ 0 ≤ B x) ↔
      (-B x ≤ 0 ∧ ∀ a ∈ bounds, a x ≤ 0)
    rw [neg_nonpos, and_comm]
  obtain ⟨J, hJ, hJQ⟩ := hQc.exists_finite_triangulation_of_halfspaces _ hQrep
  have hQU : Q ⊆ U := fun _ hx => hC0U hx.1
  have hf : FinitePiecewiseAffineOn f Q := by
    rw [← hJQ]
    exact hflocal.finitePiecewiseAffineOn J hJ (hJQ.subset.trans hQU)
  have hqK (x : V2) (hx : x ∈ Q) : H.symm x ∈ K.space := by
    apply (hhalf (H.symm x) (H.map_target (hQU hx).1)).mpr
    rw [H.right_inv (hQU hx).1]
    exact hx.2
  have hqN (x : V2) (hx : x ∈ Q) : H.symm x ∈ N.space :=
    hON ⟨(hQU hx).2.2, hqK x hx⟩
  have hvalue (x : V2) (hx : x ∈ Q) : f x = G (j (H.symm x)) := hvj _ (hqN x hx)
  have hinj : InjOn f Q := by
    intro x hx y hy hxy
    have hjxy : j (H.symm x) = j (H.symm y) :=
      G.injOn (hNG (hqN x hx)) (hNG (hqN y hy))
        ((hvalue x hx).symm.trans (hxy.trans (hvalue y hy)))
    have hxy' : (⟨H.symm x, hqK x hx⟩ : K.space) = ⟨H.symm y, hqK y hy⟩ :=
      hemb.injective hjxy
    have hcoord := congrArg (fun w : K.space => H w) hxy'
    simpa only [H.right_inv (hQU hx).1, H.right_inv (hQU hy).1] using hcoord
  have hf0 : f 0 = 0 := by
    change v (H.symm 0) = 0
    rw [hHinv0, hvj _ hzN, hGz]
  have h0Q : (0 : V2) ∈ Q := ⟨interior_subset h0C0, by simp⟩
  have hfpositive (x : V2) (hx : x ∈ Q) : 0 ≤ A (f x) := by
    rw [hvalue x hx]
    exact hpositive _ (hqK x hx) (hNG (hqN x hx))
  have hfzero (x : V2) (hx : x ∈ Q) : A (f x) = 0 ↔ B x = 0 := by
    rw [hvalue x hx,
      hzero _ (hqK x hx) (H.map_target (hQU hx).1) (hNG (hqN x hx)),
      H.right_inv (hQU hx).1]
  let P := H.symm '' Q
  have hPK : P ⊆ K.space := by rintro _ ⟨x, hx, rfl⟩; exact hqK x hx
  have hPG : MapsTo j P G.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hNG (hqN x hx)
  let W' : Set K.space := Subtype.val ⁻¹' (H.source ∩ H ⁻¹' interior C0)
  have hW' : IsOpen W' :=
    (H.isOpen_inter_preimage isOpen_interior).preimage continuous_subtype_val
  have hzW' : z ∈ W' := by
    refine ⟨hzH, ?_⟩
    change H z ∈ interior C0
    rw [hHz]
    exact h0C0
  have hW'P : Subtype.val '' W' ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨H x, ⟨interior_subset hx.2, (hhalf x hx.1).mp x.property⟩,
      H.left_inv hx.1⟩
  obtain ⟨V, hV, hzV, hVt, hfull⟩ :=
    hemb.exists_open_chart_image_eq_of_patch G hPK hPG z W' hW' hzW' hW'P
  have h0V : (0 : V3) ∈ V := hGz ▸ hzV
  have himage : (G ∘ j) '' P = f '' Q := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, hvalue y hy⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨H.symm y, ⟨y, hy, rfl⟩, (hvalue y hy).symm⟩
  have hfull' : (G '' (j '' K.space ∩ G.source)) ∩ V = (f '' Q) ∩ V := by
    rw [← himage]
    exact hfull
  obtain ⟨C, h0C, hCV, hCt, hC, hCi, hC0', hCA, hCS⟩ :=
    HamiltonIndexOne.exists_pair_chart_of_finitePL_halfplane_patch (by simp)
      hf hinj hf0 h0Q B hB (fun _ hx => hx.2) isOpen_interior h0C0
      (fun _ hx => ⟨fun h => h.2, fun h => ⟨interior_subset hx, h⟩⟩)
      A hA hfpositive hfzero hV h0V hfull'
  let F := G.trans C
  have hzF : j z ∈ F.source := by
    refine ⟨hzG, ?_⟩
    change G (j z) ∈ C.source
    rwa [hGz]
  have hFt : F.target = C.target := by
    apply inter_eq_left.mpr
    exact fun x hx => hVt (hCV (C.map_target hx))
  refine ⟨F, hzF, inter_subset_left, hFt.trans hCt, ?_, ?_, ?_, ?_⟩
  · change C (G (j z)) = 0
    rw [hGz, hC0']
  · intro x hx
    exact hCA (G x) hx.2
  · intro x hx
    have hmem : x ∈ j '' K.space ↔ G x ∈ G '' (j '' K.space ∩ G.source) := by
      constructor
      · intro hjx
        exact ⟨x, ⟨hjx, hx.1⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyG⟩, hyx⟩
        exact G.injOn hyG hx.1 hyx ▸ hy
    exact hmem.trans (hCS (G x) hx.2)
  · intro i
    have hc := (mem_piecewiseAffineGroupoid_iff V3 _).mp (hcompat i)
    have hforward : LocallyPiecewiseAffineOn (((e i).symm.trans G).trans C)
        (((e i).symm.trans G).trans C).source := hC.comp hc.1
    have hinverse : LocallyPiecewiseAffineOn (C.symm.trans (G.symm.trans (e i)))
        (C.symm.trans (G.symm.trans (e i))).source := hc.2.comp hCi
    constructor
    · simpa only [F, OpenPartialHomeomorph.trans_assoc] using hforward
    · simpa only [F, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using hinverse

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CoreRadialCompression
section
/-!
# Radial compression fixing a unit core

The radial map is the identity on the closed unit ball and
sends the exterior radius `r` to `2r/(1+r)`. It gives a
homeomorphism onto the open radius-two ball for any norm.
For the supremum norm its exterior formulas are projective
on the dominant-coordinate sectors. See Hamilton 1976,
pp. 67--68 and M76 derivation 86.
-/

set_option autoImplicit false

open Set Metric

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compress the whole normed space into the radius-two ball,
fixing the unit core. See Hamilton pp. 67--68 and M76 derivation 86. -/
noncomputable def coreCompression (x : E) : E :=
  (2 / (1 + max 1 ‖x‖)) • x

/-- The inverse core-compression formula, used only at norm
less than two. See M76 derivation 86. -/
noncomputable def coreExpansion (y : E) : E :=
  (2 - max 1 ‖y‖)⁻¹ • y

/-- Core compression fixes the entire closed unit ball.
See Hamilton pp. 67--68 and M76 derivation 86. -/
theorem coreCompression_of_norm_le_one {x : E} (hx : ‖x‖ ≤ 1) :
    coreCompression x = x := by
  norm_num [coreCompression, max_eq_left hx]

/-- Outside the unit core the compression has a single rational
radial formula. See M76 derivation 86. -/
theorem coreCompression_of_one_le_norm {x : E} (hx : 1 ≤ ‖x‖) :
    coreCompression x = (2 / (1 + ‖x‖)) • x := by
  rw [coreCompression, max_eq_right hx]

/-- Core expansion also fixes the closed unit ball.
See M76 derivation 86. -/
theorem coreExpansion_of_norm_le_one {y : E} (hy : ‖y‖ ≤ 1) :
    coreExpansion y = y := by
  norm_num [coreExpansion, max_eq_left hy]

/-- Above radius one, expansion has denominator `2 - norm y`.
The inverse interpretation requires norm less than two.
See M76 derivation 86. -/
theorem coreExpansion_of_one_le_norm {y : E} (hy : 1 ≤ ‖y‖) :
    coreExpansion y = (2 - ‖y‖)⁻¹ • y := by
  rw [coreExpansion, max_eq_right hy]

/-- Every compressed point has norm strictly less than two.
See Hamilton pp. 67--68 and M76 derivation 86. -/
theorem norm_coreCompression_lt_two (x : E) : ‖coreCompression x‖ < 2 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [coreCompression_of_norm_le_one hx]
    linarith
  · have hd : 0 < 1 + ‖x‖ := by positivity
    rw [coreCompression_of_one_le_norm (le_of_not_ge hx), norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hd)]
    have he : (2 / (1 + ‖x‖)) * ‖x‖ = (2 * ‖x‖) / (1 + ‖x‖) := by ring
    rw [he]
    exact (div_lt_iff₀ hd).mpr (by linarith)

private theorem coreExpansion_compression (x : E) :
    coreExpansion (coreCompression x) = x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [coreCompression_of_norm_le_one hx, coreExpansion_of_norm_le_one hx]
  · have hr : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hd : 0 < 1 + ‖x‖ := by positivity
    have hn : ‖coreCompression x‖ = (2 / (1 + ‖x‖)) * ‖x‖ := by
      rw [coreCompression_of_one_le_norm hr, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by norm_num) hd)]
    have hr' : 1 ≤ ‖coreCompression x‖ := by
      rw [hn]
      have he : (2 / (1 + ‖x‖)) * ‖x‖ = (2 * ‖x‖) / (1 + ‖x‖) := by ring
      rw [he]
      exact (le_div_iff₀ hd).mpr (by linarith)
    rw [coreExpansion_of_one_le_norm hr', hn, coreCompression_of_one_le_norm hr, smul_smul]
    have he : (2 - (2 / (1 + ‖x‖)) * ‖x‖)⁻¹ * (2 / (1 + ‖x‖)) = 1 := by
      have hd' : 2 - (2 / (1 + ‖x‖)) * ‖x‖ = 2 / (1 + ‖x‖) := by
        field_simp
        ring
      rw [hd', inv_mul_cancel₀ (div_ne_zero (by norm_num) hd.ne')]
    rw [he, one_smul]

private theorem coreCompression_expansion {y : E} (hy : ‖y‖ < 2) :
    coreCompression (coreExpansion y) = y := by
  by_cases hy1 : ‖y‖ ≤ 1
  · rw [coreExpansion_of_norm_le_one hy1, coreCompression_of_norm_le_one hy1]
  · have hr : 1 ≤ ‖y‖ := le_of_not_ge hy1
    have hd : 0 < 2 - ‖y‖ := sub_pos.mpr hy
    have hn : ‖coreExpansion y‖ = ‖y‖ / (2 - ‖y‖) := by
      rw [coreExpansion_of_one_le_norm hr, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
    have hr' : 1 ≤ ‖coreExpansion y‖ := by
      rw [hn]
      exact (le_div_iff₀ hd).mpr (by linarith)
    rw [coreCompression_of_one_le_norm hr', hn, coreExpansion_of_one_le_norm hr, smul_smul]
    have he : (2 / (1 + ‖y‖ / (2 - ‖y‖))) * (2 - ‖y‖)⁻¹ = 1 := by
      have hd' : 1 + ‖y‖ / (2 - ‖y‖) = 2 / (2 - ‖y‖) := by
        field_simp
        ring
      rw [hd']
      field_simp
    rw [he, one_smul]

/-- Core compression is continuous on the whole normed space.
See M76 derivation 86. -/
theorem continuous_coreCompression : Continuous (coreCompression : E → E) := by
  change Continuous (fun x : E => (2 / (1 + max 1 ‖x‖)) • x)
  apply Continuous.smul _ continuous_id
  apply Continuous.div continuous_const
    (continuous_const.add (continuous_const.max continuous_norm))
  intro x
  change 1 + max 1 ‖x‖ ≠ 0
  have h := le_max_left (1 : ℝ) ‖x‖
  linarith

/-- Core expansion is continuous throughout its meaningful open
ball. See M76 derivation 86. -/
theorem continuousOn_coreExpansion : ContinuousOn (coreExpansion : E → E) (ball 0 2) := by
  apply ContinuousOn.smul _ continuousOn_id
  apply ContinuousOn.inv₀
    (continuousOn_const.sub (continuous_const.max continuous_norm).continuousOn)
  intro y hy
  have hnorm : ‖y‖ < 2 := mem_ball_zero_iff.mp hy
  exact (sub_pos.mpr (max_lt (by norm_num) hnorm)).ne'

end NormedSpace

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism from the whole space onto the open radius-two
ball, fixing the closed unit core. The formula itself is not
asserted to be PL. See Hamilton pp. 67--68 and M76 derivation 86. -/
noncomputable def coreCompression : OpenPartialHomeomorph E E where
  toFun := NormedSpace.coreCompression
  invFun := NormedSpace.coreExpansion
  source := univ
  target := ball 0 2
  map_source' x _ := mem_ball_zero_iff.mpr (NormedSpace.norm_coreCompression_lt_two x)
  map_target' _ _ := mem_univ _
  left_inv' x _ := NormedSpace.coreExpansion_compression x
  right_inv' _ hy := NormedSpace.coreCompression_expansion (mem_ball_zero_iff.mp hy)
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := NormedSpace.continuous_coreCompression.continuousOn
  continuousOn_invFun := NormedSpace.continuousOn_coreExpansion

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CoordinateCylinder
section
/-!
# Closed coordinate cylinders for topological handles

Bounding selected coordinates by one models the closed base
of a handle. The cylinder is closed and convex and is retained
by contractions towards the origin. See Hamilton 1976,
pp. 64, 67--68 and M76 derivation 88.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {ι : Type*}

/-- The closed unit coordinate cylinder, with the coordinates
outside `J` unrestricted. See Hamilton p. 64 and M76 derivation 88. -/
def coordinateCylinder (J : Finset ι) : Set (ι → ℝ) :=
  {x | ∀ i ∈ J, |x i| ≤ 1}

/-- Coordinate cylinders are closed in the product topology.
See Hamilton p. 64 and M76 derivation 88. -/
theorem isClosed_coordinateCylinder (J : Finset ι) : IsClosed (coordinateCylinder J) := by
  have he : coordinateCylinder J = ⋂ i ∈ J, {x : ι → ℝ | |x i| ≤ 1} := by
    ext x
    simp [coordinateCylinder]
  rw [he]
  exact isClosed_biInter fun i _ => isClosed_le (continuous_apply i).abs continuous_const

/-- Coordinate cylinders are convex. See Hamilton p. 64 and
M76 derivation 88. -/
theorem convex_coordinateCylinder (J : Finset ι) : Convex ℝ (coordinateCylinder J) := by
  have he : coordinateCylinder J = ⋂ i ∈ J, {x : ι → ℝ | |x i| ≤ 1} := by
    ext x
    simp [coordinateCylinder]
  rw [he]
  apply convex_iInter
  intro i
  apply convex_iInter
  intro _
  simpa only [preimage, mem_Icc, LinearMap.proj_apply, ← abs_le] using
    (convex_Icc (-1 : ℝ) 1).linear_preimage (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)

/-- Contracting by a scalar in the unit interval preserves the
coordinate cylinder. See M76 derivation 88. -/
theorem smul_mem_coordinateCylinder (J : Finset ι) {x : ι → ℝ}
    (hx : x ∈ coordinateCylinder J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x ∈ coordinateCylinder J := by
  intro i hi
  change |t * x i| ≤ 1
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left (hx i hi) ht.1).trans (by simpa using ht.2)

/-- Core radial compression sends each coordinate cylinder into
itself. See Hamilton pp. 67--68 and M76 derivation 88. -/
theorem coreCompression_mem_coordinateCylinder [Fintype ι] (J : Finset ι) {x : ι → ℝ}
    (hx : x ∈ coordinateCylinder J) : NormedSpace.coreCompression x ∈ coordinateCylinder J := by
  apply smul_mem_coordinateCylinder J hx
  have hd : 0 < 1 + max 1 ‖x‖ := by positivity
  refine ⟨(div_pos (by norm_num) hd).le, (div_le_one hd).mpr ?_⟩
  have h := le_max_left (1 : ℝ) ‖x‖
  linarith

/-- The finitely many affine inequalities defining a coordinate
cylinder. See Hamilton pp. 67--68 and M76 derivation 88. -/
noncomputable def coordinateCylinderForms (J : Finset ι) : Finset ((ι → ℝ) →ᵃ[ℝ] ℝ) := by
  classical
  exact (J.image fun i => (LinearMap.proj i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 1) ∪
    (J.image fun i => -(LinearMap.proj i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 1)

/-- Membership in the cylinder is exactly its finite affine
halfspace description. See M76 derivation 88. -/
theorem mem_coordinateCylinder_iff (J : Finset ι) (x : ι → ℝ) :
    x ∈ coordinateCylinder J ↔ ∀ A ∈ coordinateCylinderForms J, A x ≤ 0 := by
  classical
  constructor
  · intro hx A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      change x i - 1 ≤ 0
      exact sub_nonpos.mpr (abs_le.mp (hx i hi)).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      change -x i - 1 ≤ 0
      have h := (abs_le.mp (hx i hi)).1
      linarith
  · intro h i hi
    have hp := h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    have hn := h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    change x i - 1 ≤ 0 at hp
    change -x i - 1 ≤ 0 at hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CoordinateCylinderHalfspace
section
/-!
# Actual PL halfspace charts at coordinate-cylinder corners

The minimum of the active affine face distances has one common
inward slope. Its PL height shear flattens the complete original
cylinder near a boundary point. See Hamilton 1976, pp.64--67 and
M76 derivation339, boundary halfspaces in the marked standard atlas.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

private theorem localPL_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : LocallyPiecewiseAffineOn f univ) :
    LocallyPiecewiseAffineOn (fun y => -f y) univ := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  refine ⟨K, hK, hxK, hKU, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := hfK s hs
  exact ⟨-a, fun y hy => congrArg Neg.neg (ha hy)⟩

private theorem localPL_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → ℝ}
    (hf : LocallyPiecewiseAffineOn f univ) (hg : LocallyPiecewiseAffineOn g univ) :
    LocallyPiecewiseAffineOn (fun y => min (f y) (g y)) univ := by
  apply (localPL_neg ((localPL_neg hf).max (localPL_neg hg))).congr
  intro y _
  change -max (-f y) (-g y) = min (f y) (g y)
  by_cases h : f y ≤ g y
  · rw [max_eq_left (neg_le_neg h), min_eq_left h, neg_neg]
  · rw [max_eq_right (neg_le_neg (le_of_not_ge h)),
      min_eq_right (le_of_not_ge h), neg_neg]

private theorem exists_affine_minimum
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (I : Finset ι) (hI : I.Nonempty)
    (a : ι → E →ᴬ[ℝ] ℝ) :
    ∃ f : E → ℝ, LocallyPiecewiseAffineOn f univ ∧
      (∀ y, ∃ i ∈ I, f y = a i y) ∧
      ∀ y, 0 ≤ f y ↔ ∀ i ∈ I, 0 ≤ a i y := by
  classical
  induction I using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | @insert i I hi ih =>
    by_cases hne : I.Nonempty
    · obtain ⟨f, hf, hselect, hnonneg⟩ := ih hne
      refine ⟨fun y => min (a i y) (f y),
        localPL_min (locallyPiecewiseAffineOn_affine (a i) isOpen_univ) hf, ?_, ?_⟩
      · intro y
        by_cases hle : a i y ≤ f y
        · exact ⟨i, Finset.mem_insert_self _ _, min_eq_left hle⟩
        · obtain ⟨j, hj, hfj⟩ := hselect y
          exact ⟨j, Finset.mem_insert_of_mem hj, (min_eq_right (le_of_not_ge hle)).trans hfj⟩
      · intro y
        simp only [le_min_iff, hnonneg y, Finset.mem_insert, forall_eq_or_imp]
    · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst I
      refine ⟨a i, locallyPiecewiseAffineOn_affine (a i) isOpen_univ, ?_, ?_⟩
      · intro y
        exact ⟨i, Finset.mem_insert_self _ _, rfl⟩
      · intro y
        simp

/-- Every actual cylinder boundary point has a compatible nondegenerate
PL halfspace chart fixing that point. Corners retain all of their active
faces in the same chart. See Hamilton pp.64--67 and derivation339. -/
theorem exists_coordinateCylinder_halfspace_chart
    {ι : Type*} [Fintype ι] (J : Finset ι) {x : ι → ℝ}
    (hx : x ∈ frontier (coordinateCylinder J)) :
    ∃ (ell : (ι → ℝ) →ᴬ[ℝ] ℝ) (w : ι → ℝ)
      (H : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)),
      ell.contLinear w = 1 ∧ x ∈ H.source ∧ H x = x ∧ ell x = 0 ∧
      H ∈ piecewiseAffineGroupoid (ι → ℝ) ∧
      ∀ y ∈ H.source, y ∈ coordinateCylinder J ↔ 0 ≤ ell (H y) := by
  classical
  have hxD : x ∈ coordinateCylinder J := (isClosed_coordinateCylinder J).frontier_subset hx
  have hactive : ∃ i ∈ J, |x i| = 1 := by
    by_contra hn
    push Not at hn
    let U : Set (ι → ℝ) := ⋂ i ∈ J, {y | |y i| < 1}
    have hU : IsOpen U := isOpen_biInter_finset fun i _ =>
      isOpen_lt (continuous_apply i).abs continuous_const
    have hxU : x ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq]
      exact fun i hi => lt_of_le_of_ne (hxD i hi) (hn i hi)
    have hUD : U ⊆ coordinateCylinder J := by
      intro y hy i hi
      exact (mem_iInter₂.mp hy i hi).le
    exact hx.2 (mem_interior.mpr ⟨U, hUD, hU, hxU⟩)
  let I := J.filter (fun i => |x i| = 1)
  have hI : I.Nonempty := by
    obtain ⟨i, hi, hxi⟩ := hactive
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  have hsign (i : ι) (hi : i ∈ I) : x i = 1 ∨ x i = -1 :=
    (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (Finset.mem_filter.mp hi).2
  let a : ι → (ι → ℝ) →ᴬ[ℝ] ℝ := fun i =>
    ContinuousAffineMap.const ℝ (ι → ℝ) 1 -
      x i • (ContinuousLinearMap.proj i).toContinuousAffineMap
  have ha (i : ι) (y : ι → ℝ) : a i y = 1 - x i * y i := rfl
  have haw (i : ι) (hi : i ∈ I) : (a i).contLinear (-x) = 1 := by
    change 0 - x i * (-x i) = 1
    rcases hsign i hi with h | h <;> rw [h] <;> norm_num
  have hax (i : ι) (hi : i ∈ I) : a i x = 0 := by
    rw [ha]
    rcases hsign i hi with h | h <;> rw [h] <;> norm_num
  obtain ⟨f, hf, hselect, hnonneg⟩ := exists_affine_minimum I hI a
  obtain ⟨i0, hi0⟩ := hI
  have hfx : f x = a i0 x := by
    obtain ⟨i, hi, hfi⟩ := hselect x
    rw [hfi, hax i hi, hax i0 hi0]
  obtain ⟨H, hxH, hHx, _, _, hHPL, _, _, hheight⟩ :=
    OpenPartialHomeomorph.exists_finite_affine_height_shear hf convex_univ
      (fun i : {i // i ∈ I} => a i) (-x) (fun i => haw i i.property)
      (fun y _ => by obtain ⟨i, hi, hfi⟩ := hselect y; exact ⟨⟨i, hi⟩, hfi⟩)
      (a i0) (haw i0 hi0) (mem_univ x) hfx
  let U : Set (ι → ℝ) :=
    (⋂ i ∈ J \ I, {y | |y i| < 1}) ∩
      (⋂ i ∈ I, {y | -1 < x i * y i})
  have hU : IsOpen U :=
    (isOpen_biInter_finset fun i _ =>
      isOpen_lt (continuous_apply i).abs continuous_const).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_apply i)))
  have hxU : x ∈ U := by
    constructor
    · simp only [mem_iInter, mem_ofPred_eq]
      intro i hi
      have hiJ := (Finset.mem_sdiff.mp hi).1
      have hni := (Finset.mem_sdiff.mp hi).2
      exact lt_of_le_of_ne (hxD i hiJ) (fun he => hni (Finset.mem_filter.mpr ⟨hiJ, he⟩))
    · simp only [mem_iInter, mem_ofPred_eq]
      intro i hi
      rcases hsign i hi with h | h <;> rw [h] <;> norm_num
  have hmem (y : ι → ℝ) (hy : y ∈ U) :
      y ∈ coordinateCylinder J ↔ 0 ≤ f y := by
    rw [hnonneg]
    constructor
    · intro hyD i hi
      rw [ha]
      have hib := hyD i (Finset.mem_filter.mp hi).1
      rcases hsign i hi with h | h
      · rw [h, one_mul]
        linarith [(abs_le.mp hib).2]
      · rw [h, neg_one_mul]
        linarith [(abs_le.mp hib).1]
    · intro hfnonneg i hiJ
      by_cases hi : i ∈ I
      · have hp := hfnonneg i hi
        rw [ha] at hp
        have hn : -1 < x i * y i := mem_iInter₂.mp hy.2 i hi
        rcases hsign i hi with h | h
        · rw [h, one_mul] at hp hn
          exact abs_le.mpr ⟨hn.le, by linarith⟩
        · rw [h, neg_one_mul] at hp hn
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact (mem_iInter₂.mp hy.1 i (Finset.mem_sdiff.mpr ⟨hiJ, hi⟩)).le
  refine ⟨a i0, -x, H.restr U, haw i0 hi0,
    ⟨hxH, by simpa only [hU.interior_eq] using hxU⟩, hHx, hax i0 hi0,
    closedUnderRestriction' hHPL hU, ?_⟩
  intro y hy
  change y ∈ coordinateCylinder J ↔ 0 ≤ a i0 (H y)
  rw [hheight y hy.1]
  exact hmem y (interior_subset hy.2)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.CenteredHalfspaceCharts
section
/-!
# Centered original halfspace charts with exact linear equations

Translate the actual chart by its selected value. Its same affine
halfspace becomes the nonzero linear part, retaining the complete
region and frontier equations. See rigidity derivation012, section4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry

/-- Center an actual compatible chart without changing its source.
The affine zero equation becomes its literal linear part on every
chart value. See rigidity derivation012. -/
theorem exists_centered_compatible_halfspace_chart
    {X E ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph X E) (H : OpenPartialHomeomorph X E)
    (hcompat : ∀ i, (e i).symm.trans H ∈ piecewiseAffineGroupoid E)
    (x : X) (ell : E →ᴬ[ℝ] ℝ) (hzero : ell (H x) = 0) :
    ∃ G : OpenPartialHomeomorph X E,
      G.source = H.source ∧ G x = 0 ∧
      (∀ i, (e i).symm.trans G ∈ piecewiseAffineGroupoid E) ∧
      ∀ y, ell.toAffineMap.linear (G y) = ell (H y) := by
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-(H x))
  let G := H.trans a.toHomeomorph.toOpenPartialHomeomorph
  have hGs : G.source = H.source := by
    change H.source ∩ H ⁻¹' (univ : Set E) = H.source
    rw [preimage_univ, inter_univ]
  have ha : a.toHomeomorph.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E :=
    ⟨locallyPiecewiseAffineOn_affine a.toContinuousAffineMap isOpen_univ,
      locallyPiecewiseAffineOn_affine a.symm.toContinuousAffineMap isOpen_univ⟩
  refine ⟨G, hGs, ?_, ?_, ?_⟩
  · change -H x + H x = 0
    exact neg_add_cancel _
  · intro i
    simpa only [G, ← OpenPartialHomeomorph.trans_assoc] using
      (piecewiseAffineGroupoid E).trans (hcompat i) ha
  · intro y
    change ell.toAffineMap.linear (-H x + H y) = ell (H y)
    rw [show -H x + H y = H y - H x by abel]
    have h := ell.toAffineMap.linearMap_vsub (H y) (H x)
    change ell.toAffineMap.linear (H y - H x) = ell (H y) - ell (H x) at h
    rwa [hzero, sub_zero] at h

end Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

/-- The given original boundary chart has a centered linear
halfspace model, with the complete old frontier exactly its zero
slice. The original atlas is retained. See rigidity012. -/
theorem PLDomain.exists_centered_boundary_chart
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {x : X} (hx : x ∈ frontier R) :
    ∃ (G : OpenPartialHomeomorph X V3) (A : V3 →ₗ[ℝ] ℝ),
      x ∈ G.source ∧ G x = 0 ∧ A ≠ 0 ∧
      (∀ i, (e i).symm.trans G ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ G.source, y ∈ R ↔ 0 ≤ A (G y)) ∧
      ∀ y ∈ G.source, y ∈ frontier R ↔ A (G y) = 0 := by
  obtain ⟨ell, v, H, hv, hxH, hzero, hcompat, hhalf⟩ := he.halfspace x hx
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  obtain ⟨G, hGs, hGx, hGcompat, hvalue⟩ :=
    exists_centered_compatible_halfspace_chart e H hcompat x ell hzero
  have hfront := H.isImage_frontier_of_affine_nonneg ell hell hhalf
  refine ⟨G, ell.toAffineMap.linear, hGs.symm.subset hxH, hGx, hell, hGcompat, ?_, ?_⟩
  · intro y hy
    rw [hvalue]
    exact hhalf y (hGs.subset hy)
  · intro y hy
    rw [hvalue]
    exact (hfront.apply_mem_iff (hGs.subset hy)).symm

/-- Every point of the whole cube rim, including its corners,
has an actual centered PL halfspace chart with the exact whole
rim as its local zero slice. See rigidity derivation012. -/
theorem exists_centered_disk_rim_chart {z : V2} (hz : z ∈ sphere (0 : V2) 1) :
    ∃ (H : OpenPartialHomeomorph V2 V2) (B : V2 →ₗ[ℝ] ℝ),
      z ∈ H.source ∧ H z = 0 ∧ B ≠ 0 ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ closedBall (0 : V2) 1 ↔ 0 ≤ B (H x)) ∧
      ∀ x ∈ H.source, x ∈ sphere (0 : V2) 1 ↔ B (H x) = 0 := by
  have hcube : coordinateCylinder (Finset.univ : Finset (Fin 2)) =
      closedBall (0 : V2) 1 := by
    ext x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [coordinateCylinder, mem_ofPred_eq, Finset.mem_univ, forall_const,
      Real.norm_eq_abs]
  have hzfront : z ∈ frontier (coordinateCylinder (Finset.univ : Finset (Fin 2))) := by
    rw [hcube, frontier_closedBall _ one_ne_zero]
    exact hz
  obtain ⟨ell, v, H0, hv, hzH0, hH0z, hellz, hH0, hhalf⟩ :=
    exists_coordinateCylinder_halfspace_chart Finset.univ hzfront
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  have hzero : ell (H0 z) = 0 := by rw [hH0z]; exact hellz
  let e : Unit → OpenPartialHomeomorph V2 V2 := fun _ => OpenPartialHomeomorph.refl V2
  have hcompat : ∀ i, (e i).symm.trans H0 ∈ piecewiseAffineGroupoid V2 := by
    intro i
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
      using hH0
  obtain ⟨H, hHs, hHz, hHcompat, hvalue⟩ :=
    exists_centered_compatible_halfspace_chart e H0 hcompat z ell hzero
  have hH : H ∈ piecewiseAffineGroupoid V2 := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
      using hHcompat ()
  have hfront := H0.isImage_frontier_of_affine_nonneg ell hell hhalf
  refine ⟨H, ell.toAffineMap.linear, hHs.symm.subset hzH0, hHz, hell, hH.1, hH.2, ?_, ?_⟩
  · intro x hx
    rw [hvalue, ← hcube]
    exact hhalf x (hHs.subset hx)
  · intro x hx
    rw [hvalue, ← frontier_closedBall (0 : V2) one_ne_zero, ← hcube]
    exact (hfront.apply_mem_iff (hHs.subset hx)).symm

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.SourceDiskPairCharts
section
/-!
# Complete local pair charts of an original-atlas proper disk

The supplied disk and its exact old-boundary incidence produce the
actual local pair charts at every point. No pair chart, collar or
global Euclidean model of the ambient space is assumed. See rigidity
derivation012, sections3--5.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- An actual proper polyhedral disk in the original atlas has
complete plane or boundary half-plane charts. Both transition
directions and the whole original disk image are retained.
See rigidity derivation012. -/
theorem exists_original_proper_disk_pair_chart
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {j : V2 → X}
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (z : D) :
    ∃ H : OpenPartialHomeomorph X C3,
      j z ∈ H.source ∧ H.target = interior (CoordinateHalfBoxes.box 1) ∧
      H (j z) = 0 ∧
      (∀ i,
        LocallyPiecewiseAffineOn ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        LocallyPiecewiseAffineOn (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      ((H.source ⊆ interior R ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ (H x).2 = 0) ∨
       ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0)) := by
  obtain ⟨_, _, _, _, _, _, hmodel, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := hmodel
  have hjK : PolyhedralPLInCharts e j K.space := hKD.symm ▸ hj
  have hembK : Topology.IsEmbedding (fun x : K.space => j x) := by
    exact hemb.comp (Homeomorph.setCongr hKD).isEmbedding
  let zK : K.space := ⟨z, hKD.symm.subset z.property⟩
  by_cases hz : (z : V2) ∈ Q
  · obtain ⟨G, A, hzG, hGz, hA, hGcompat, hGhalf, hGfront⟩ :=
      he.exists_centered_boundary_chart ((hproper z).mpr hz)
    obtain ⟨H, B, hzH, hHz, hB, _, hHi, hHhalf, hHrim⟩ :=
      exists_centered_disk_rim_chart hz
    have hhalf : ∀ x ∈ H.source, x ∈ K.space ↔ 0 ≤ B (H x) := by
      simpa only [hKD] using hHhalf
    have hpositive (x : V2) (hx : x ∈ K.space) (hxG : j x ∈ G.source) :
        0 ≤ A (G (j x)) := (hGhalf (j x) hxG).mp (hDR (hKD.subset hx))
    have hzero (x : V2) (hx : x ∈ K.space) (hxH : x ∈ H.source)
        (hxG : j x ∈ G.source) : A (G (j x)) = 0 ↔ B (H x) = 0 :=
      (hGfront (j x) hxG).symm.trans
        ((hproper ⟨x, hKD.subset hx⟩).trans (hHrim x hxH))
    obtain ⟨C, hzC, hCG, hCt, hCz, hCA, hCS, hCcompat⟩ :=
      exists_original_boundary_source_pair_chart K hK hjK hembK zK H hzH hHz hHi
        B hB hhalf G hGcompat hzG hGz A hA hpositive hzero
    refine ⟨C, hzC, hCt, hCz, hCcompat, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      exact (hGhalf x (hCG hx)).trans (hCA x hx)
    · simpa only [hKD] using hCS
  · have hzint : (z : V2) ∈ interior D := by
      by_contra hnot
      have hfront : (z : V2) ∈ frontier D :=
        isClosed_closedBall.frontier_eq.symm.subset ⟨z.property, hnot⟩
      rw [frontier_closedBall _ one_ne_zero] at hfront
      exact hz hfront
    have hjzint : j z ∈ interior R := by
      by_contra hnot
      exact hz ((hproper z).mp
        (he.closed.frontier_eq.symm.subset ⟨hDR z.property, hnot⟩))
    obtain ⟨i, hi⟩ := he.cover (j z)
    have hzKint : (zK : V2) ∈ interior K.space := by
      simpa only [hKD] using hzint
    obtain ⟨H, hzH, hHsource, hHt, hHz, hHS, hHcompat⟩ :=
      exists_original_interior_disk_pair_chart K hK hjK hembK (e i)
        (fun a => he.compatible a i) zK hzKint hi isOpen_interior hjzint
    refine ⟨H, hzH, hHt, hHz, hHcompat, Or.inl ⟨?_, ?_⟩⟩
    · exact fun x hx => (hHsource hx).1
    · simpa only [hKD] using hHS

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcBranchChart
section
/-!
# The actual opposite-branch plane and moving-branch parameter

The embedded upper disk constructs a complete proper-disk pair chart.
Restrict that chart through one actual branch of the Step and transport
it downstairs. The whole inverse image still consists of the two
original branches. On the other branch, finite chart clipping constructs
the actual inverse disk parameter needed by protected repair.
See Hatcher pp.45--47 and Dehn039, sections2--3. No embedding of the
projected whole disk, ordinary crossing or selected-arc tube is assumed.
-/

set_option autoImplicit false

open Set Metric Topology Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {U M ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}

theorem inverse_branch_chart_PL (step : Step s t)
    (B : OpenPartialHomeomorph t.Carrier s.Carrier)
    (hB : EqOn B (step.projection ∘ step.inclusion) B.source)
    (H : OpenPartialHomeomorph t.Carrier V3) (k : t.Index)
    (hHk : H.source ⊆ (t.charts k).source)
    (hH : (t.charts k).symm.trans H ∈ piecewiseAffineGroupoid V3)
    (l : s.Index) :
    (s.charts l).symm.trans (B.symm.trans H) ∈ piecewiseAffineGroupoid V3 := by
  let A := (s.charts l).symm.trans (B.symm.trans (t.charts k))
  let T := (s.charts l).symm.trans (B.symm.trans H)
  let F := (t.charts k).symm.trans H
  have hA : A ∈ piecewiseAffineGroupoid V3 := by
    simpa only [A, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc] using
      (piecewiseAffineGroupoid V3).symm (step.branch_chart_PL B hB k l)
  have hlocal := ((mem_piecewiseAffineGroupoid_iff_forward F).mp hH).comp
    ((mem_piecewiseAffineGroupoid_iff_forward A).mp hA)
  have hsub : T.source ⊆ A.source ∩ A ⁻¹' F.source := by
    intro z hz
    have hu : B.symm ((s.charts l).symm z) ∈ (t.charts k).source := hHk hz.2.2
    refine ⟨⟨hz.1, hz.2.1, hu⟩, ?_⟩
    change (t.charts k) (B.symm ((s.charts l).symm z)) ∈ F.source
    refine ⟨(t.charts k).map_source hu, ?_⟩
    change (t.charts k).symm ((t.charts k) (B.symm ((s.charts l).symm z))) ∈ H.source
    rw [(t.charts k).left_inv hu]
    exact hz.2.2
  apply (mem_piecewiseAffineGroupoid_iff_forward T).mpr
  apply (hlocal.mono T.open_source hsub).congr
  intro z hz
  change H ((t.charts k).symm ((t.charts k) (B.symm ((s.charts l).symm z)))) =
    H (B.symm ((s.charts l).symm z))
  exact congrArg H ((t.charts k).left_inv (hHk hz.2.2))

/-- The original upper proper disk and an actual double pair construct
the complete opposite-plane chart inside any requested lower neighborhood.
Both actual branch transitions, the whole Step preimage and the literal
old rim are retained. Every finite coordinate carrier also constructs the
other branch's full finite image and injective inverse disk parameter.
The projected disk may have further double curves. See Dehn039 sections2--3. -/
theorem Step.exists_original_double_branch_chart
    (step : Step s t) {R : Set M} (he : PoincareMT.M76.PLDomain e R)
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j D)
    (hemb : IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D (t.projection ⁻¹' R))
    (hproper : ∀ z : D, j z ∈ frontier (t.projection ⁻¹' R) ↔
      (z : V2) ∈ sphere (0 : V2) 1)
    (a b : D) (hab : a ≠ b)
    (hpair : step.projection (step.inclusion (j a)) =
      step.projection (step.inclusion (j b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (j a)) ∈ W) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3),
      j a ∈ w.left.source ∧ j b ∈ w.right.source ∧
      step.projection (step.inclusion (j a)) ∈ Q.source ∧
      Q.source ⊆ W ∩ w.target ∧ Q (step.projection (step.inclusion (j a))) = 0 ∧
      (∀ l, (s.charts l).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      ((Q.source ⊆ interior (s.projection ⁻¹' R) ∧
          ∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (j '' D ∩ w.left.source) ↔
              (c (Q y)).2 = 0) ∨
        ((∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
          (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔
            (c (Q y)).1.1 = 0) ∧
          ∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (j '' D ∩ w.left.source) ↔
              0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)) ∧
      (∀ z : D, step.projection (step.inclusion (j z)) ∈ frontier (s.projection ⁻¹' R) ↔
        (z : V2) ∈ sphere (0 : V2) 1) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (q : V3 → V2), P.faces.Finite ∧
          P.space = (w.right.trans Q) '' (j '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
          FinitePiecewiseAffineOn q P.space ∧ InjOn q P.space ∧ MapsTo q P.space D ∧
          (∀ z ∈ P.space, j (q z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (j (q z)) = z) ∧
          (∀ z ∈ D, j z ∈ (w.right.trans Q).source → (w.right.trans Q) (j z) ∈ J.space →
            q ((w.right.trans Q) (j z)) = z) ∧
          ∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior D →
            q z ∈ interior (q '' P.space) := by
  classical
  let p := step.projection ∘ step.inclusion
  have hp : Continuous p := step.projection.continuous.comp step.inclusion.continuous
  have hjne : j a ≠ j b := fun h => hab (hemb.injective h)
  obtain ⟨w, ha, hb⟩ := step.projectionInclusion_local.exists_twoBranchWindow
    (fun y => (step.projectionInclusion_fiber y).1)
    (fun y => (step.projectionInclusion_fiber y).2) hpair hjne
  obtain ⟨H₀, haH₀, _, hH₀a, hH₀PL, hmodel⟩ :=
    PoincareMT.M76.exists_original_proper_disk_pair_chart
      (t.plDomain_region he) hj hemb hDR hproper a
  obtain ⟨k, hak⟩ := t.cover (j a)
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let T := H₀.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  have hTPL (i : t.Index) : (t.charts i).symm.trans T ∈ piecewiseAffineGroupoid V3 := by
    have h := (locallyPiecewiseAffineOn_affine
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hH₀PL i).1
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact h.mono ((t.charts i).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  let V := w.left.source ∩ ((t.charts k).source ∩ p ⁻¹' W)
  have hV : IsOpen V := w.left.open_source.inter
    ((t.charts k).open_source.inter (hW.preimage hp))
  let H := T.restrOpen V hV
  have haH : j a ∈ H.source := ⟨⟨haH₀, mem_univ _⟩, ha, hak, haW⟩
  have hHk : H.source ⊆ (t.charts k).source := fun _ hx => hx.2.2.1
  have hHH₀ : H.source ⊆ H₀.source := fun _ hx => hx.1.1
  have hHW : MapsTo p H.source W := fun _ hx => hx.2.2.2
  have hHPL : (t.charts k).symm.trans H ∈ piecewiseAffineGroupoid V3 := by
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (hTPL k)).mono
      ((t.charts k).symm.trans H).open_source (fun z hz => ⟨hz.1, hz.2.1⟩)
  let Q := w.left.symm.trans H
  have hleft (x : t.Carrier) (hx : x ∈ w.left.source) : w.left.symm (p x) = x :=
    (congrArg w.left.symm (congrFun w.left_eq x)).symm.trans (w.left.left_inv hx)
  have hproj (y : s.Carrier) (hy : y ∈ w.left.target) : p (w.left.symm y) = y :=
    (congrFun w.left_eq (w.left.symm y)).symm.trans (w.left.right_inv hy)
  have haQ : p (j a) ∈ Q.source := by
    refine ⟨?_, ?_⟩
    · change p (j a) ∈ w.left.target
      have heq : w.left (j a) = p (j a) := congrFun w.left_eq (j a)
      exact (congrArg (fun y => y ∈ w.left.target) heq).mp (w.left.map_source ha)
    · change w.left.symm (p (j a)) ∈ H.source
      rw [hleft (j a) ha]
      exact haH
  have hQW : Q.source ⊆ W ∩ w.target := by
    intro y hy
    refine ⟨?_, w.left_target.subset hy.1⟩
    have h := hHW hy.2
    change p (w.left.symm y) ∈ W at h
    rwa [hproj y hy.1] at h
  have hQzero : Q (p (j a)) = 0 := by
    change c.symm (H₀ (w.left.symm (p (j a)))) = 0
    rw [hleft (j a) ha, hH₀a, map_zero]
  have hQPL (l : s.Index) : (s.charts l).symm.trans Q ∈ piecewiseAffineGroupoid V3 :=
    inverse_branch_chart_PL step w.left (fun x _ => congrFun w.left_eq x) H k hHk hHPL l
  have hbranches (k : t.Index) :
      (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
      (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3 :=
    ⟨step.compatible_branch_chart w.left (fun x _ => congrFun w.left_eq x) Q hQPL k,
      step.compatible_branch_chart w.right (fun x _ => congrFun w.right_eq x) Q hQPL k⟩
  have hwhole : p ⁻¹' Q.source =
      (w.left.source ∩ p ⁻¹' Q.source) ∪ (w.right.source ∩ p ⁻¹' Q.source) := by
    ext x
    constructor
    · intro hx
      have hxw : x ∈ p ⁻¹' w.target := (hQW hx).2
      rw [w.whole_preimage] at hxw
      exact hxw.elim (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inr ⟨h, hx⟩)
    · exact fun hx => hx.elim And.right And.right
  have hcoord (y : s.Carrier) : c (Q y) = H₀ (w.left.symm y) := c.apply_symm_apply _
  have hsheet (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (j '' D ∩ w.left.source) ↔ w.left.symm y ∈ j '' D := by
    constructor
    · rintro ⟨x, ⟨hxD, hx⟩, hxy⟩
      rw [← hxy, hleft x hx]
      exact hxD
    · intro hyD
      exact ⟨w.left.symm y, ⟨hyD, w.left.map_target hy.1⟩, hproj y hy.1⟩
  refine ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, hQPL, hbranches, hwhole, ?_, ?_, ?_⟩
  · rcases hmodel with ⟨hinterior, hplane⟩ | ⟨hregion, hhalfplane⟩
    · refine Or.inl ⟨?_, ?_⟩
      · intro y hy
        have hi := hinterior (hHH₀ hy.2)
        rw [step.region_preimage R] at hi
        have h := step.projectionInclusion_local.isOpenMap.interior_preimage_subset_preimage_interior
          hi
        change p (w.left.symm y) ∈ interior (s.projection ⁻¹' R) at h
        rwa [hproj y hy.1] at h
      · intro y hy
        rw [hsheet y hy, hcoord]
        exact hplane (w.left.symm y) (hHH₀ hy.2)
    · have hr (y : s.Carrier) (hy : y ∈ Q.source) :
          y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1 := by
        have h := hregion (w.left.symm y) (hHH₀ hy.2)
        rw [step.region_preimage R] at h
        change p (w.left.symm y) ∈ s.projection ⁻¹' R ↔
          0 ≤ (H₀ (w.left.symm y)).1.1 at h
        rwa [hproj y hy.1, ← hcoord] at h
      let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
      have hell : ell.toLinearMap ≠ 0 := by
        intro h
        have hv : ell (c.symm ((1, 0), 0)) = 1 := by
          change (c (c.symm ((1, 0), 0))).1.1 = 1
          rw [c.apply_symm_apply]
        change ell.toLinearMap (c.symm ((1, 0), 0)) = 1 at hv
        rw [h, LinearMap.zero_apply] at hv
        exact zero_ne_one hv
      have hfront := Q.isImage_frontier_of_affine_nonneg
        ell.toContinuousAffineMap hell hr
      refine Or.inr ⟨hr, ?_, ?_⟩
      · exact fun y hy => (hfront.apply_mem_iff hy).symm
      · intro y hy
        rw [hsheet y hy, hcoord]
        exact hhalfplane (w.left.symm y) (hHH₀ hy.2)
  · intro z
    have h : j z ∈ frontier (t.projection ⁻¹' R) ↔
        p (j z) ∈ frontier (s.projection ⁻¹' R) := by
      rw [step.frontier_preimage R]
      rfl
    exact h.symm.trans (hproper z)
  · intro J hJ hJQ
    obtain ⟨_, _, _, _, _, _, hmodelD, _⟩ :=
      isFinitePLBallPair_unit_cube (ι := Fin 2)
    obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := hmodelD
    have hjK : PolyhedralPLInCharts t.charts j K.space := hKD.symm ▸ hj
    have hinj : InjOn j K.space := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hemb.injective
        (show j (⟨x, hKD.subset hx⟩ : D) = j (⟨y, hKD.subset hy⟩ : D) from hxy))
    have htarget : (w.right.trans Q).target = Q.target := by
      apply inter_eq_left.mpr
      intro z hz
      exact w.right_target.symm.subset (hQW (Q.map_target hz)).2
    obtain ⟨P, q, hP, hPs, hq, hqD, hright, hleft⟩ :=
      hjK.exists_finite_clipped_chart_inverse K hK hinj (w.right.trans Q)
        (fun k => (hbranches k).2) J hJ (fun z hz => htarget.symm.subset (hJQ hz))
    refine ⟨P, q, hP, ?_, hq, ?_, ?_, hright, ?_, ?_⟩
    · simpa only [hKD] using hPs
    · intro x hx y hy hxy
      exact (hright x hx).2.symm.trans ((congrArg ((w.right.trans Q) ∘ j) hxy).trans
        (hright y hy).2)
    · exact fun z hz => hKD.subset (hqD hz)
    · intro z hz hzQ hzJ
      exact hleft z (hKD.symm.subset hz) hzQ hzJ
    · intro z hz hzJ hzD
      let B := w.right.trans Q
      let O := interior D ∩ j ⁻¹' B.source
      have hO : IsOpen O :=
        (hj.continuousOn.mono interior_subset).isOpen_inter_preimage
          isOpen_interior B.open_source
      have hcomp : ContinuousOn (B ∘ j) O := B.continuousOn.comp
        (hj.continuousOn.mono (fun _ hx => interior_subset hx.1)) (fun _ hx => hx.2)
      have hN : IsOpen (O ∩ (B ∘ j) ⁻¹' interior J.space) :=
        hcomp.isOpen_inter_preimage hO isOpen_interior
      have hpoint : q z ∈ O ∩ (B ∘ j) ⁻¹' interior J.space := by
        refine ⟨⟨hzD, (hright z hz).1⟩, ?_⟩
        change B (j (q z)) ∈ interior J.space
        rw [(hright z hz).2]
        exact hzJ
      have hsub : O ∩ (B ∘ j) ⁻¹' interior J.space ⊆ q '' P.space := by
        intro x hx
        have hxK : x ∈ K.space := hKD.symm.subset (interior_subset hx.1.1)
        have hxB : j x ∈ B.source := hx.1.2
        have hxJ : B (j x) ∈ J.space := interior_subset hx.2
        refine ⟨B (j x), ?_, hleft x hxK hxB hxJ⟩
        rw [hPs]
        exact ⟨⟨j x, ⟨mem_image_of_mem j hxK, hxB⟩, rfl⟩, hxJ⟩
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hN.mem_nhds hpoint) hsub)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ProtectedCarrierRefinement
section
/-!
# One actual refinement retaining the full protected frontier

The whole convex frontier is first triangulated, including the
empty-interior case. Common full subdivision then retains the
source, protection and frontier with their exact original carriers.
See Hudson1969, Lemma4.5, and Dehn029, section5.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An ambient vertex lying in a subcomplex carrier is an
actual vertex of that same subcomplex. See Dehn029, section5. -/
theorem mem_subcomplex_vertices_of_mem_space
    {J K : SimplicialComplex ℝ E} (hKJ : K ≤ J) {v : E}
    (hv : v ∈ J.vertices) (hvK : v ∈ K.space) : v ∈ K.vertices := by
  obtain ⟨s, hs, hvs⟩ := mem_space_iff.mp hvK
  exact K.down_closed hs
    (Finset.singleton_subset_iff.mpr ((J.vertex_mem_convexHull_iff hv (hKJ hs)).mp hvs))
    (Finset.singleton_nonempty v)

/-- A finite convex carrier has an actual finite triangulation
of its entire ambient frontier, even when its interior is empty.
See Dehn029, section5. -/
theorem exists_finite_convex_frontier_triangulation
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space) :
    ∃ B : SimplicialComplex ℝ E, B.faces.Finite ∧ B.space = frontier J.space := by
  have hclosed := (J.isCompact_space_of_finite hJ).isClosed
  by_cases hi : (interior J.space).Nonempty
  · exact ⟨J.frontierSubcomplex J.space, J.frontierSubcomplex_finite _ hJ,
      J.frontierSubcomplex_space hclosed hcv hi rfl⟩
  · have hempty : interior J.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hi
    have hf : frontier J.space = J.space := by
      rw [frontier, hclosed.closure_eq, hempty, sdiff_empty]
    exact ⟨J, hJ, hf.symm⟩

/-- Construct one finite refinement with exact full source,
protection and whole-frontier carriers. Its free source vertices
avoid the entire protected union. See Dehn029, section5. -/
theorem exists_protected_carrier_refinement [FiniteDimensional ℝ E]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (hP₀P : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (hfront : P.space ∩ frontier J.space ⊆ P₀.space) :
    ∃ R K K₀ Q : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      Q ≤ R ∧ Q.space = P₀.space ∪ frontier J.space ∧
      ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices := by
  classical
  obtain ⟨B, hB, hBs⟩ := J.exists_finite_convex_frontier_triangulation hJ hcv
  let M : Option Bool → SimplicialComplex ℝ E
    | none => B
    | some false => P₀
    | some true => P
  have hM : ∀ i, (M i).faces.Finite := by
    intro i
    cases i with
    | none => exact hB
    | some b => cases b <;> assumption
  have hMJ : ∀ i, (M i).space ⊆ J.space := by
    intro i
    cases i with
    | none =>
      change B.space ⊆ J.space
      rw [hBs]
      exact (J.isCompact_space_of_finite hJ).isClosed.frontier_subset
    | some b =>
      cases b
      · exact hP₀P.trans hPJ
      · exact hPJ
  obtain ⟨R, L, hR, hRJ, hL⟩ :=
    J.exists_subdivision_with_finite_full_polyhedra hJ M hM hMJ
  let K := L (some true)
  let K₀ := L (some false)
  let B' := L none
  have hK : K ≤ R := (hL (some true)).1
  have hK₀ : K₀ ≤ R := (hL (some false)).1
  have hB' : B' ≤ R := (hL none).1
  have hKs : K.space = P.space := (hL (some true)).2.1
  have hK₀s : K₀.space = P₀.space := (hL (some false)).2.1
  have hB's : B'.space = frontier J.space := (hL none).2.1.trans hBs
  have hK₀K : K₀ ≤ K := by
    intro s hs
    apply (hL (some true)).2.2 s (hK₀ hs)
    intro v hv
    apply mem_subcomplex_vertices_of_mem_space hK
    · exact R.down_closed (hK₀ hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · rw [hKs]
      exact hP₀P (hK₀s ▸ K₀.subset_space hs hv)
  have hcross : ∀ s ∈ K₀.faces, ∀ t ∈ B'.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) :=
    fun _ hs _ ht => R.inter_subset_convexHull (hK₀ hs) (hB' ht)
  let Q := K₀.unionOfCompatible B' hcross
  have hQ : Q ≤ R := fun _ hs => hs.elim (fun h => hK₀ h) (fun h => hB' h)
  have hQs : Q.space = P₀.space ∪ frontier J.space := by
    rw [space_unionOfCompatible, hK₀s, hB's]
  refine ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀K, hK₀s,
    fun s hs => (hL (some false)).2.2 s (hK hs), hQ, hQs, ?_⟩
  intro v hv hv₀ hvQ
  change v ∈ K₀.vertices ∪ B'.vertices at hvQ
  rcases hvQ with hv₀' | hvB
  · exact hv₀ hv₀'
  · apply hv₀
    apply mem_subcomplex_vertices_of_mem_space hK₀ (hK hv)
    rw [hK₀s]
    exact hfront ⟨hKs ▸ K.vertices_subset_space hv,
      hB's ▸ B'.vertices_subset_space hvB⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineParameterAvoidance
section
/-!
# Actual directions and parameters for finite vertex avoidance

A direction transverse to finitely many proper affine subspaces
leaves at most one forbidden parameter per subspace. Every positive
parameter interval therefore contains an actual allowed parameter.
Empty subspaces and zero-dimensional ambient spaces are included.
See Hudson1969, Lemma4.5, pp.96--97, and Dehn029, section2.
-/

set_option autoImplicit false

open Set

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite family of proper affine subspaces admits an actual
direction outside the directions of all its nonempty members.
Empty affine subspaces impose no restriction. See Dehn029, section2,
implementing the finite avoidance in Hudson Lemma4.5. -/
theorem exists_avoiding_directions [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, A i ≠ ⊤) :
    ∃ u : E, ∀ i, (A i : Set E).Nonempty → u ∉ (A i).direction := by
  let T := {i : ι // (A i : Set E).Nonempty}
  let B : T → AffineSubspace ℝ E := fun i => (A i.val).direction.toAffineSubspace
  have hB : ∀ i, B i ≠ ⊤ := by
    intro i hi
    have hd : (A i.val).direction = ⊤ := by
      apply top_unique
      intro x _
      change x ∈ B i
      rw [hi]
      trivial
    exact hA i.val ((direction_eq_top_iff_of_nonempty i.property).mp hd)
  obtain ⟨u, hu⟩ := (dense_compl_iUnion B hB).nonempty
  refine ⟨u, ?_⟩
  intro i hi hui
  exact hu (mem_iUnion.mpr ⟨⟨i, hi⟩, hui⟩)

/-- A line in a direction outside a nonempty affine subspace's
direction meets that subspace at at most one parameter. The
conditional direction hypothesis also handles an empty subspace.
See Dehn029, section2. -/
theorem subsingleton_line_parameters (A : AffineSubspace ℝ E) (v u : E)
    (hu : (A : Set E).Nonempty → u ∉ A.direction) :
    {t : ℝ | v + t • u ∈ A}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  apply hu ⟨v + a • u, ha⟩
  have hsub : (a - b) • u ∈ A.direction := by
    simpa only [vsub_eq_sub, add_sub_add_left_eq_sub, ← sub_smul] using
      vsub_mem_direction ha hb
  exact (A.direction.smul_mem_iff (sub_ne_zero.mpr hab)).mp hsub

/-- After the actual small-isotopy bound is known, one can choose
a positive parameter below it avoiding every member of the finite
affine family. The parameter is constructed, not assumed generic.
See Dehn029, section2, and Hudson Lemma4.5. -/
theorem exists_pos_small_line_avoiding
    {ι : Type*} [Finite ι] (A : ι → AffineSubspace ℝ E) (v u : E)
    (hu : ∀ i, (A i : Set E).Nonempty → u ∉ (A i).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, a ∈ Ioo 0 ε ∧ ∀ i, v + a • u ∉ A i := by
  have hfinite : (⋃ i, {t : ℝ | v + t • u ∈ A i}).Finite :=
    finite_iUnion (fun i => ((A i).subsingleton_line_parameters v u (hu i)).finite)
  obtain ⟨a, ha, havoid⟩ := (Ioo_infinite hε).exists_notMem_finite hfinite
  exact ⟨a, ha, fun i hi => havoid (mem_iUnion.mpr ⟨i, hi⟩)⟩

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ProtectedVertexDisplacement
section
/-!
# Actual displacement of one unprotected vertex

Affine interpolation on the original faces gives a bounded vertex
height, zero on the whole protected subcomplex. Multiplication by
one fixed vector gives an actual face-affine displacement, without
any variable-product PL assertion. See Hudson1969, Lemma4.5,
pp.96--97, and Dehn029, section2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual affine vertex height is one at the moving vertex,
zero at all other vertices, bounded on the entire carrier, and
zero on the whole protected subcomplex. See Dehn029, section2. -/
theorem exists_protected_vertex_height (J Q : SimplicialComplex ℝ E)
    (hQJ : Q ≤ J) {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices) :
    ∃ f : E → ℝ, J.AffineOnFaces f ∧ f v = 1 ∧
      (∀ w ∈ J.vertices, w ≠ v → f w = 0) ∧
      MapsTo f J.space (Icc 0 1) ∧ EqOn f (fun _ => 0) Q.space := by
  classical
  obtain ⟨f, hf, hfv⟩ := J.exists_affineOnFaces_eqOn_vertices
    (fun x => if x = v then (1 : ℝ) else 0)
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · simpa using hfv hv
  · intro w hw hwv
    simpa only [if_neg hwv] using hfv hw
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs
    rw [ha hxs]
    apply convexHull_min ?_ ((convex_Icc (0 : ℝ) 1).affine_preimage a.toAffineMap) hxs
    intro w hw
    have hwJ : w ∈ J.vertices :=
      J.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
    change a w ∈ Icc (0 : ℝ) 1
    rw [← ha (subset_convexHull ℝ _ hw), hfv hwJ]
    change (if w = v then (1 : ℝ) else 0) ∈ Icc 0 1
    split_ifs <;> norm_num
  · have hfQ : Q.AffineOnFaces f := fun s hs => hf s (hQJ hs)
    apply hfQ.eqOn_of_eqOn_vertices
      (Q.affineOnFaces_affine (ContinuousAffineMap.const ℝ E (0 : ℝ)))
    intro w hw
    have hwv : w ≠ v := fun h => hvQ (h ▸ hw)
    change f w = 0
    simpa only [if_neg hwv] using hfv (hQJ hw)

/-- Multiplying the actual vertex height by a fixed direction
produces a face-affine displacement with a uniform norm bound.
Its zero value holds on every protected point, not only vertices.
See Dehn029, section2. -/
theorem exists_protected_vertex_displacement (J Q : SimplicialComplex ℝ E)
    (hQJ : Q ≤ J) {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices) (u : E) :
    ∃ f : E → E, J.AffineOnFaces f ∧ f v = u ∧
      (∀ w ∈ J.vertices, w ≠ v → f w = 0) ∧
      (∀ x ∈ J.space, ‖f x‖ ≤ ‖u‖) ∧ EqOn f (fun _ => 0) Q.space := by
  obtain ⟨g, hg, hgv, hgw, hgb, hgQ⟩ := J.exists_protected_vertex_height Q hQJ hv hvQ
  let f : E → E := fun x => g x • u
  have hf : J.AffineOnFaces f :=
    hg.postcomp ((ContinuousLinearMap.id ℝ ℝ).smulRight u).toContinuousAffineMap
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · change g v • u = u
    rw [hgv, one_smul]
  · intro w hw hwv
    change g w • u = 0
    rw [hgw w hw hwv, zero_smul]
  · intro x hx
    change ‖g x • u‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgb hx).1]
    nlinarith [(hgb hx).2, norm_nonneg u]
  · intro x hx
    change g x • u = 0
    rw [hgQ hx, zero_smul]

end Geometry.SimplicialComplex
end
