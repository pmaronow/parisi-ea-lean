-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SKMB.Common.Mathlib.Probability.Distributions.Gaussian.CameronMartinIBP
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option autoImplicit false

@[expose] public section

namespace ColeHopfFoundation
open _root_.MeasureTheory
open _root_.ProbabilityTheory

open MeasureTheory Filter
open scoped _root_.Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsGaussian μ]

theorem cameronMartin_integral_by_parts_of_hasDerivAt
    (x : cameronMartin μ) (F : E → ℝ) (hF : Measurable F)
    (hShift : HasDerivAt (fun t => cameronMartinShiftFun (μ := μ) x F t) (∫ y, (fderiv ℝ F y)
    (cmCoe x) ∂μ) 0) (hTilt : HasDerivAt (fun t => cameronMartinTiltFun (μ := μ) x F t)
        (∫ y, (x y) * F y ∂μ) 0) : (∫ y, (x y) * F y ∂μ) = ∫ y, (fderiv ℝ F y) (cmCoe x) ∂μ := by
  have hEq : (fun t => cameronMartinShiftFun (μ := μ) x F t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cameronMartinTiltFun (μ := μ) x F t) := Filter.Eventually.of_forall (fun t =>
      cameronMartinShiftFun_eq_cameronMartinTiltFun (μ := μ) x F t hF)
  have hShift' : HasDerivAt (fun t => cameronMartinTiltFun (μ := μ) x F t)
        (∫ y, (fderiv ℝ F y) (cmCoe x) ∂μ) 0 := hShift.congr_of_eventuallyEq hEq.symm

  have hderiv_eq := HasDerivAt.unique hShift' hTilt
  simp [hderiv_eq]

end ProbabilityTheory

end ColeHopfFoundation
