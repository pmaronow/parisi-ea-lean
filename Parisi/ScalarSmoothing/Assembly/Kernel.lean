module
public import Parisi.ScalarSmoothing.Statements.Kernel

public section
open MeasureTheory
namespace Parisi.ScalarSmoothing

theorem branch_of_nonneg : BranchStatement := by
  intro θ hθ a b
  rcases hθ.eq_or_lt with heq | hpos
  · simp [← heq]
  · simp only [ite_eq_right hpos.ne', ite_eq_left hpos, div_eq_mul_inv, mul_comm b]

theorem positive_of_moment (moment : MomentIntegrableStatement) : PositiveStatement := by
  let _ : IsProbabilityMeasure standard := by
    unfold standard
    infer_instance
  intro θ hθ s hs f hf h
  exact integral_exp_pos (moment θ hθ s hs f hf h)

theorem kernel_of_adapters (growth : GrowthStatement) (mean : MeanIntegrableStatement)
    (moment : MomentIntegrableStatement) (lip : LipAdapterStatement) : KernelStatement :=
  ⟨growth, mean, moment, positive_of_moment moment, lip branch_of_nonneg⟩

theorem agreement_of_adapter (tilt : TiltAdapterStatement) : TiltAgreementStatement :=
  tilt branch_of_nonneg

theorem milestone_of_adapters (agree : TiltAgreementStatement) (lip : UnitLipStatement)
    (shift : TranslationAdapterStatement) (compose : SemigroupAdapterStatement) :
    MilestoneStatement :=
  ⟨shift agree, compose agree lip⟩

theorem zeroVariance_of_adapter (agree : TiltAgreementStatement) (zero : ZeroAdapterStatement) :
    ZeroVarianceStatement :=
  zero agree

end Parisi.ScalarSmoothing
