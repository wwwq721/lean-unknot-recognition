import MyMathProject.TopologyPilot.HKSlope

/-!
# Exact geometric obligations for normalization
The PL hypothesis concerns a chart family covering the ambient 3-sphere.
The input to normalization is an actual proper PL disk. Neither a fixed
longitude nor a prescribed isotopy is demanded of the output disk.
-/
noncomputable section
namespace HKRim
open Set Metric Topology HKSpace HKDisk.Tube HKExterior HKPresentation HKCriterion
open HKTile HKHaken PoincareMT.M76 PoincareMT.M76.Dehn Geometry
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}
variable {ι : Type*} {t : ℕ} {P : Triangulation t}
abbrev Charts (ι : Type*) := ι → OpenPartialHomeomorph S3 (Fin 3 → ℝ)

/-- The embedded disk, including the same PL map in the given charts
and the fact that its rim has essential projection. -/
def PLCompression (A : Charts ι) (hr : 0 < r) (he : solid r ⊆ e.source) : Prop :=
  ∃ (j : V → S3) (rim : C(Edge,Wall e r)),
    PolyhedralPLInCharts A j (closedBall 0 1) ∧
    IsEmbedding (fun x : Square => j x) ∧ MapsTo j (closedBall 0 1) (exterior e r) ∧
    (∀ x : Edge, j x = (rim x : S3)) ∧
    (∀ z : Square, j z ∈ frontier (exterior e r) ↔ z.val ∈ sphere 0 1) ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((squareRimLoop.map rim.continuous).map (longitude hr he).continuous)) ≠ 1

theorem PLCompression.embedded {A : Charts ι} {hr : 0 < r} {he : solid r ⊆ e.source}
    (h : PLCompression A hr he) : Compression e r := by
  obtain ⟨j,rim,_,hi,hj,hq,hp,hs⟩ := h
  obtain ⟨γ,inj,ess,_,disk⟩ := output hr he j rim hi hj hq hp hs
  exact ⟨γ,inj,ess,disk⟩

/-- Only existence of some essential normal disk, and only when the
exterior has a proper PL disk with nontrivial longitudinal projection. -/
def NormalizePL (A : Charts ι) (C : Chart P e r) : Prop :=
  PLCompression A C.positive C.source → ∃ x, EssentialDisk C x

/-- The weaker version needed by the first finite test. -/
def NormalizeWeak (A : Charts ι) (C : Chart P e r) : Prop :=
  PLCompression A C.positive C.source → ∃ x, HKMulti.Carries C x

theorem NormalizePL.weak {A : Charts ι} {C : Chart P e r} (reg : NormalizePL A C) :
    NormalizeWeak A C := by
  intro h
  obtain ⟨x,hx⟩ := reg h
  exact ⟨x,HKMulti.carries_of_candidate C ((essential_disk_iff C x).mp hx)⟩

theorem NormalForm.normalize {C : Chart P e r} (reg : NormalForm C) (A : Charts ι) :
    NormalizePL A C := by
  intro h
  obtain ⟨x,hx⟩ := candidate C reg h.embedded
  exact ⟨x,(essential_disk_iff C x).mpr hx⟩

end HKRim
end