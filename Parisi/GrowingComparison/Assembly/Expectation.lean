module
public import Parisi.GrowingComparison.Statements.Expectation

public section
open MeasureTheory
namespace Parisi
open Spatial

theorem gcCylinder_of_factor (fac : gcFactorStatement) (piMeas : gcPiMeasStatement) :
    gcCylinderStatement := by
  intro d L F hF
  obtain ⟨f, rfl⟩ := fac d L F hF
  have hf := measurable_of_countable f
  refine ⟨hf.comp (Finset.measurable_restrict (Finset.range 2)), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun τ => ‖f τ‖)
    exact ⟨M, fun σ => hM (Set.mem_range_self ((Finset.range 2).restrict σ))⟩
  · have h (G : Law (Spin (Torus d L))) :
        (∫ σ, f ((Finset.range 2).restrict σ) ∂(replicas G).toMeasure) =
          ∫ τ, f τ ∂Measure.pi (fun _ : gcSlots => G.toMeasure) := by
      exact integral_restrict_infinitePi (s := Finset.range 2) (f := f) (fun _ : ℕ => G.toMeasure)
        hf.stronglyMeasurable.aestronglyMeasurable
    simp_rw [h]
    exact piMeas d L f

theorem gcExpectation_of_integrals (cyl : gcCylinderStatement)
    (integ : gcIntegrateStatement) (laws : gcLawsStatement) : gcExpectationStatement :=
  fun p d L h => laws p d L (integ p d L (cyl d L) h)

end Parisi
