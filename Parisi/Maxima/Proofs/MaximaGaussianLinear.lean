module
public import Parisi.Maxima.Statements.Transport
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace Parisi.Maxima.Proofs

open MeasureTheory ProbabilityTheory

private lemma lin_continuous (J : Type) [Fintype J] (a : J → ℝ) :
    Continuous (Parisi.Local.lin a) := by
  unfold Parisi.Local.lin
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private lemma lin_measurable (J : Type) [Fintype J] (a : J → ℝ) :
    Measurable (Parisi.Local.lin a) :=
  (lin_continuous J a).measurable

private lemma lin_integrable (hG : Parisi.Contracts.GaussianStatement) (J : Type) [Fintype J]
    (a : J → ℝ) :
    Integrable (Parisi.Local.lin a) (Parisi.iid J).toMeasure := by
  have hmap : (Parisi.iid J).toMeasure.map (Parisi.Local.lin a)
      = gaussianReal 0 (Parisi.Local.sqNorm a).toNNReal :=
    (hG.2.2.2.1 J a a).1
  have hid : Integrable id ((Parisi.iid J).toMeasure.map (Parisi.Local.lin a)) := by
    rw [hmap]
    exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  exact (integrable_map_measure aestronglyMeasurable_id
    (lin_measurable J a).aemeasurable).mp hid

public theorem MaximaGaussianLinear : Parisi.MaximaGaussianLinearStatement := by
  unfold Parisi.MaximaGaussianLinearStatement
  intro hG J _ a
  exact ⟨lin_measurable J a, lin_integrable hG J a⟩

end Parisi.Maxima.Proofs
