module
public import Parisi.Gaussian.Statements.Analysis
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Parisi.Gaussian.Proofs

public theorem GaussianGrowthTransfer : Parisi.GaussianGrowthTransferStatement := by
  unfold Parisi.GaussianGrowthTransferStatement
  intro f g hf hg hb
  refine ⟨fun x => (hf.differentiable_one x).hasDerivAt, ?_, ?_, ?_⟩
  · refine hg.mono' hf.continuous.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hb x).1
  · refine hg.mono' (hf.continuous_deriv_one).aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hb x).2.1
  · refine hg.mono' (continuous_id.mul hf.continuous).aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hb x).2.2

end Parisi.Gaussian.Proofs
