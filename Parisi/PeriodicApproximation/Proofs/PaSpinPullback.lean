module
public import Parisi.PeriodicApproximation.Statements.Pairs

open MeasureTheory

namespace Parisi.PeriodicApproximation.Proofs

private theorem pa_integrable_lattice {d : Dim} (μ : Measure (Spin (Lattice d)))
    [IsFiniteMeasure μ] {g : Spin (Lattice d) → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private theorem pa_map_toMeasure {d : Dim} (L : Side) (G : Law (Spin (Torus d L))) :
    (G.map (Parisi.paRepeat L)).toMeasure = G.toMeasure.map (Parisi.paRepeat L) :=
  ProbabilityMeasure.toMeasure_map G

public theorem PaSpinPullback : Parisi.PaSpinPullbackStatement := by
  unfold Parisi.PaSpinPullbackStatement
  intro d L G hmeas g hg
  have hint : Integrable g (G.map (Parisi.paRepeat L)).toMeasure :=
    pa_integrable_lattice _ hg
  have hint' : Integrable g (G.toMeasure.map (Parisi.paRepeat L)) := by
    rw [← pa_map_toMeasure L G]
    exact hint
  refine ⟨hint, ?_, ?_⟩
  · exact hint'.comp_measurable hmeas
  · rw [pa_map_toMeasure L G]
    exact integral_map hmeas.aemeasurable hint'.aestronglyMeasurable

end Parisi.PeriodicApproximation.Proofs
