import MyMathProject.TopologyPilot.HKLoopTheorem
import MyMathProject.TopologyPilot.HKAtlas
import MyMathProject.TopologyPilot.HKRecognition

/-!
# Recognition in a PL domain with explicit remaining hypotheses

A is a chart family on the entire 3-sphere. A chart compatibility
condition takes care of disk regularity. Normalisation is still required.
No Dehn, TorusClassification, or regular disk hypothesis is an input. The unmarked negative branch needs neither an intersection
formula nor regular coordinates for a spanning disk.
-/
noncomputable section
namespace HKDirect
open HKSpace HKDisk.Tube HKTile HKSearch HKPresentation HKCriterion HKMeridian
open HKExterior HKHaken HKMarkedHaken HKRim HKPeriods Set PoincareMT.M76
variable {t : ℕ} {P : Triangulation t} {e : OpenPartialHomeomorph X S3} {r : ℝ}
    {ι : Type*} {A : Charts ι}

/-- A geometric decision criterion, prior to any normal-surface search.
The domain must have compatible PL charts and spanning coordinates for
PL disk rims. A proof of these conditions for arbitrary inputs is not
supplied by this statement. -/
theorem geometric_iff (hr : 0 < r) (he : solid r ⊆ e.source)
    (pl : PLDomain A (exterior e r)) (reg : RegularPL A (exterior e r)) :
    PLCompression A hr he ↔ Unknot (e '' core) :=
  ⟨pl_sound reg,pl_disk hr he pl⟩

/-- Geometric recognition for an arbitrary topological compression.
Neither the compression nor the boundary parametrisation has to be PL. -/
theorem compression_iff (hr : 0 < r) (he : solid r ⊆ e.source)
    (pl : PLDomain A (exterior e r))
    (compat : HKCenter.CompatibleOn A (interior (exterior e r))) :
    Compression e r ↔ Unknot (e '' core) :=
  (pl_iff_compression hr he pl).symm.trans (geometric_iff hr he pl (HKRoundChart.regular hr he pl compat))

theorem weak_complete (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizeWeak A C) (pass : HKMulti.check P = true) (h : Unknot (e '' core)) :
    HKBoundary.recognize P = true := by
  obtain ⟨x,hx⟩ := reg (pl_disk C.positive C.source pl h)
  exact HKMulti.accept C pass hx

theorem negative (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizeWeak A C) (pass : HKMulti.check P = true)
    (result : HKBoundary.recognize P = false) : ¬ Unknot (e '' core) := by
  intro h
  have eq := weak_complete C pl reg pass h
  simp [result] at eq

theorem weak (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizeWeak A C) (pass : HKMulti.check P = true)
    (m : Marking P) (periods : PeriodLaw C m)
    (compat : HKCenter.CompatibleOn A (interior (exterior e r))) :
    HKBoundary.recognize P = true ↔ Unknot (e '' core) :=
  ⟨fun result => (compression_iff C.positive C.source pl compat).mp (accepted C m periods result),
    weak_complete C pl reg pass⟩

theorem general (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizePL A C) (m : Marking P) (ind : Detects m)
    (periods : PeriodLaw C m)
    (compat : HKCenter.CompatibleOn A (interior (exterior e r)))
    (reduce : Exclusion C ∨ HKMultiParity.check P = true) :
    HKBoundary.recognize P = true ↔ Unknot (e '' core) := by
  refine ⟨fun result => (compression_iff C.positive C.source pl compat).mp
    (accepted C m periods result),fun h => ?_⟩
  have exc := reduce.elim id (HKMultiParity.exclusion C ind periods)
  exact search_complete C ind periods (.inl exc) (normalized C pl reg h)

theorem marked (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizePL A C) (m : List (HKTile.Edge t))
    (mark : Marked C m) (tr : Crosses C)
    (compat : HKCenter.CompatibleOn A (interior (exterior e r)))
    (reduce : Exclude C m ∨ HKMarked.check P m = true) :
    HKSearch.recognize P m = true ↔ Unknot (e '' core) :=
  ⟨fun result => (compression_iff C.positive C.source pl compat).mp
      (marked_accepted mark tr result),
    fun h => marked_complete mark tr reduce (normalized C pl reg h)⟩

/-- Eight-tetrahedron example. C, pl and reg are explicit geometric
inputs. No inference about a named knot is made without them. -/
theorem b5 (C : Chart HKB5.P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizeWeak A C) : ¬ Unknot (e '' core) :=
  negative C pl reg (HKMulti.of_single HKTests.b5Check) HKB5.rejection.1

/-- The single tetrahedron test uses the specified edge as meridian. -/
theorem solid_unknot {C : Chart HKExamples.solid e r}
    (mark : Marked C [HKExamples.a]) (tr : Crosses C)
    (pl : PLDomain A (exterior e r))
    (compat : HKCenter.CompatibleOn A (interior (exterior e r))) : Unknot (e '' core) :=
  (compression_iff C.positive C.source pl compat).mp
    (marked_accepted mark tr HKExamples.solid_test.2.2.2.1)

end HKDirect
end