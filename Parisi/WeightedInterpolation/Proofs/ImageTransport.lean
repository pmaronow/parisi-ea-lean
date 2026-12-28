module
public import Parisi.WeightedInterpolation.Statements.Endpoints

namespace Parisi.WeightedInterpolation.Proofs

open MeasureTheory ProbabilityTheory
open Parisi.WeightedInterpolation

public theorem ImageTransport : Parisi.WeightedInterpolation.ImageTransportStatement := by
  unfold ImageTransportStatement
  intro S _instF _instD w hL n U hF hc hmap hint

  have hint2 : Integrable (logZ w) ((normal n).map (field U)) :=
    (integrable_map_measure hL.aestronglyMeasurable hF.aemeasurable).mpr hint
  rw [hmap] at hint2
  have hgauss : Integrable (fun y : EuclideanSpace ℝ S => logZ w (fun i => y i))
      (multivariateGaussian 0 (gram U)) :=
    (integrable_map_measure hL.aestronglyMeasurable hc.aemeasurable).mp hint2

  have e1 : ∫ g, logZ w (field U g) ∂(normal n) =
      ∫ y : EuclideanSpace ℝ S, logZ w (fun i => y i) ∂(multivariateGaussian 0 (gram U)) := by
    calc ∫ g, logZ w (field U g) ∂(normal n)
        = ∫ y, logZ w y ∂((normal n).map (field U)) :=
          (integral_map hF.aemeasurable hL.aestronglyMeasurable).symm
      _ = ∫ y, logZ w y
            ∂((multivariateGaussian 0 (gram U)).map (fun y : EuclideanSpace ℝ S => fun i => y i)) := by
          rw [hmap]
      _ = ∫ y : EuclideanSpace ℝ S, logZ w (fun i => y i) ∂(multivariateGaussian 0 (gram U)) :=
          integral_map hc.aemeasurable hL.aestronglyMeasurable
  refine ⟨hgauss, e1.trans ?_⟩

  unfold Parisi.Cascade.weightedLog logZ denom
  rfl

end Parisi.WeightedInterpolation.Proofs
