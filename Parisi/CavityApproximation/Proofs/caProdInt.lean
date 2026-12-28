module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma integrable_mul_of_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (ha2 : Integrable (fun y => a y ^ 2) μ) (hb2 : Integrable (fun y => b y ^ 2) μ) :
    Integrable (fun y => a y * b y) μ := by
  refine Integrable.mono' ((ha2.add hb2).div_const 2) (ha.mul hb).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  have key : |a y * b y| ≤ (a y ^ 2 + b y ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a y + b y), sq_nonneg (a y - b y)]
  exact key

public theorem caProdInt : Parisi.caProdIntStatement := by
  intro m μ h K hc i j
  have hi := hc i
  have hj := hc j
  exact integrable_mul_of_sq μ _ _ hi.1 hj.1 hi.2.2.1.1 hj.2.2.1.1

end Parisi.CavityApproximation.Proofs
