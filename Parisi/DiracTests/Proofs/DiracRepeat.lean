module
public import Parisi.DiracTests.Statements.Entry

namespace Parisi.DiracTests.Proofs

open MeasureTheory

private theorem diag_measurable (k : ℕ) : Measurable (fun (R : Parisi.Arr) (_ : Fin k) => R) :=
  measurable_pi_iff.mpr fun _ => measurable_id

private theorem diagLaw_toMeasure (k : ℕ) (Λ : Parisi.Law Parisi.Arr) :
    (Parisi.diagLaw k Λ).toMeasure =
      Measure.map (fun (R : Parisi.Arr) (_ : Fin k) => R) Λ.toMeasure :=
  rfl

public theorem DiracRepeat : Parisi.DiracRepeatStatement := by
  unfold Parisi.DiracRepeatStatement
  intro Λ k l f hf
  have hΔ : Measurable (fun (R : Parisi.Arr) (_ : Fin k) => R) := diag_measurable k
  have hg : AEStronglyMeasurable (Parisi.diracAtWindow l f)
      (Measure.map (fun (R : Parisi.Arr) (_ : Fin k) => R) Λ.toMeasure) :=
    (Parisi.diracAtWindow l f).continuous.measurable.aestronglyMeasurable
  refine ⟨hΔ, ?_, ?_⟩
  · rw [diagLaw_toMeasure k Λ]
    exact (integrable_map_measure hg hΔ.aemeasurable).mpr hf
  · rw [diagLaw_toMeasure k Λ]
    exact integral_map hΔ.aemeasurable hg

end Parisi.DiracTests.Proofs
