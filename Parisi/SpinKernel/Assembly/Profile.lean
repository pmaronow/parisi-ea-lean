module
public import Parisi.SpinKernel.Statements.Profile
public import Parisi.SpinKernel.Statements.Kernels
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

public section
open MeasureTheory ProbabilityTheory

namespace Parisi

theorem spinKernelAmplitudeBound_of_feature (hf : spinKernelFeatureStatement) :
    spinKernelAmplitudeBoundStatement := by
  intro V _ _ a z σ
  unfold amplitudeEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e _
  rw [abs_mul, hf V σ e, mul_one]

theorem spinKernelLogBound_of_sandwich (hs : spinKernelSandwichStatement)
    (hl : spinKernelLogIntervalStatement) : spinKernelLogBoundStatement := by
  intro V _ _ H D hD
  obtain ⟨lo, hi⟩ := hs V H D hD
  exact hl _ _ D (Nat.one_le_cast.mpr Fintype.card_pos) lo hi

theorem spinKernelCoordinate : spinKernelCoordinateStatement := by
  intro I i
  have hg : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  exact (measurePreserving_eval_infinitePi (fun _ : I => gaussianReal 0 1) i
    ).integrable_comp_of_integrable hg

theorem spinKernelEnvelope_of_coordinate (hc : spinKernelCoordinateStatement) :
    spinKernelEnvelopeStatement := by
  intro I _ a c
  refine (integrable_const c).add (integrable_finsetSum Finset.univ ?_)
  exact fun i _ => ((hc I i).const_mul (a i)).abs

theorem spinKernelAmplitudeMeas : spinKernelAmplitudeMeasStatement := by
  intro V _ _ a σ
  unfold amplitudeEnergy
  refine Finset.measurable_fun_sum Finset.univ ?_
  intro e _
  exact (measurable_const.mul (measurable_pi_apply e)).mul measurable_const

theorem spinKernelLogIntegrable_of_bound (ha : spinKernelAmplitudeMeasStatement)
    (hz : spinKernelPartitionMeasStatement) (hb : spinKernelAmplitudeBoundStatement)
    (hl : spinKernelLogBoundStatement) (he : spinKernelEnvelopeStatement) :
    spinKernelLogIntegrableStatement := by
  intro V _ _ a
  have hm := (hz V (Noise V) (amplitudeEnergy a) (ha V a)).log
  have hi := he (Features V) a (Real.log (Fintype.card (Spin V) : ℝ))
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  rw [Real.norm_eq_abs]
  exact hl V (amplitudeEnergy a z) _ (hb V a z)

theorem spinKernelDelete : spinKernelDeleteStatement := by
  intro V _ _ p K i z τ
  rfl

theorem spinKernelProfile_of_amplitude (ha : spinKernelAmplitudeMeasStatement)
    (hr : spinKernelRealizedStatement) (hi : spinKernelLogIntegrableStatement)
    (hd : spinKernelDeleteStatement) : spinKernelProfileStatement := by
  intro V _ _ p K
  exact ⟨hr V _ (profileKernel p K) (ha V (amplitudes p K)), hi V (amplitudes p K),
    hd V p K⟩

end Parisi
