module
public import Parisi.CavityApproximation.Statements.Kernel
public import Parisi.CavityApproximation.Assembly.Moments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caKernelFacts_of_covariance (cov : caCovarianceStatement) (meas : caKernelMeasStatement) :
    caKernelFactsStatement := by
  intro p C n
  obtain ⟨h₁, h₂, h₃, h₄⟩ := meas p C n (cov p C n).1
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  intro P
  exact isProbabilityMeasure_bind h₃.aemeasurable (ae_of_all _ h₄)

theorem caExp_of_marginal (cov : caCovarianceStatement) (ker : caKernelFactsStatement)
    (marg : caMarginalStatement) (mgf : caMGFStatement) (mix : caBindBoundStatement) :
    caExpStatement := by
  intro p C _ P hP n i s
  obtain ⟨_, _, hk, hp, _⟩ := ker p C n
  apply mix _ _ P (caKernel p n) hk hp (fun y => Real.exp (s * y i))
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i)))
    (fun _ => (Real.exp_pos _).le) _ (Real.exp_pos _).le
  refine hP.1.mono ?_
  intro R hR
  obtain ⟨psd, hdiag⟩ := (cov p C n).2 R hR
  exact mgf n (caKernel p n R) i _ _ psd.diag_nonneg (hdiag i) (marg p C n R psd i) s

theorem caValues_of_representation (ker : caKernelFactsStatement) (mgf : caExpStatement)
    (samp : caSampleStatement) (bindInt : caBindIntegralStatement)
    (rep : caRepresentationStatement) : caValuesStatement := by
  intro p C hC P hP n hn h
  have hp := (ker p C n).2.2.2.2 P
  obtain ⟨hi, hv⟩ := samp n hn (caMix p P n) (p.t*C) (mgf p C hC P hP n) h
  obtain ⟨h₁, h₂, h₃⟩ := rep bindInt ker p C P n h hi
  exact ⟨hi, h₁, h₂, h₃, h₃.trans hv⟩

end Parisi
