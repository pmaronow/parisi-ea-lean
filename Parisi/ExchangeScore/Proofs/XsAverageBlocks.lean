module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem xsMean_finsetSum_aux (G : Law (XsSpin d L)) (s : Finset (XsJ d L))
    (c : XsJ d L → ℝ) (F : XsJ d L → Test d L)
    (hF : ∀ j ∈ s, Integrable (F j) (replicas G).toMeasure) :
    xsMean G (fun σ => ∑ j ∈ s, c j * F j σ) = ∑ j ∈ s, c j * xsMean G (F j) := by
  unfold xsMean
  have hint : ∀ j ∈ s, Integrable (fun σ => c j * F j σ) (replicas G).toMeasure :=
    fun j hj => (hF j hj).const_mul (c j)
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul]

private theorem xsMean_const_mul_aux (G : Law (XsSpin d L)) (r : ℝ) (F : Test d L) :
    xsMean G (fun σ => r * F σ) = r * xsMean G F := by
  unfold xsMean
  rw [MeasureTheory.integral_const_mul]

public theorem XsAverageBlocks : Parisi.XsAverageBlocksStatement := by
  unfold Parisi.XsAverageBlocksStatement
  intro d L G p x s n U hnice hdbl hpt
  have hint : ∀ j ∈ (Finset.univ : Finset (XsJ d L)),
      Integrable (xsBlock n j U) (replicas G).toMeasure :=
    fun j _ => (hnice j).2.2 G
  calc ∑ j, xsSlope p x s j / 2 * xsMean G (xsDouble n j U)
      = ∑ j, xsSlope p x s j * xsMean G (xsBlock n j U) :=
        Finset.sum_congr rfl fun j _ => by
          rw [hdbl j]
          ring
    _ = xsMean G (fun σ => ∑ j, xsSlope p x s j * xsBlock n j U σ) :=
        (xsMean_finsetSum_aux G Finset.univ (xsSlope p x s) (fun j => xsBlock n j U) hint).symm
    _ = xsMean G (fun σ => p.t * (U σ * score n x s σ)) := by
        congr 1
        funext σ
        exact hpt σ
    _ = p.t * xsMean G (fun σ => U σ * score n x s σ) :=
        xsMean_const_mul_aux G p.t (fun σ => U σ * score n x s σ)

end Parisi.ExchangeScore.Proofs
