module
public import Parisi.Retention.Statements.Integration

namespace Parisi.Retention.Proofs

open MeasureTheory Set

private lemma volume_real_Ioo_zero_one : volume.real (Ioo (0 : ℝ) 1) = 1 := by
  simp [Measure.real, Real.volume_Ioo]

private lemma integrableOn_const_Ioo_zero_one (P : ℝ) :
    IntegrableOn (fun _ : ℝ => P) (Ioo (0 : ℝ) 1) := by
  apply integrableOn_const <;>
    first
    | exact enorm_ne_top
    | (rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

public theorem retentionIntegrateBalance : Parisi.retentionIntegrateBalanceStatement := by
  unfold Parisi.retentionIntegrateBalanceStatement
  intro f g h P hf hg hh hpt
  have hcongr : (∫ α in Ioo (0 : ℝ) 1, f α) =
      ∫ α in Ioo (0 : ℝ) 1, (2 * g α + h α - P) :=
    setIntegral_congr_fun measurableSet_Ioo (fun α hα => hpt α hα)
  have hconst : IntegrableOn (fun _ : ℝ => P) (Ioo (0 : ℝ) 1) :=
    integrableOn_const_Ioo_zero_one P
  have h2g : IntegrableOn (fun α => 2 * g α) (Ioo (0 : ℝ) 1) :=
    Integrable.const_mul hg 2
  have hsum : IntegrableOn (fun α => 2 * g α + h α) (Ioo (0 : ℝ) 1) :=
    Integrable.add h2g hh
  rw [hcongr, integral_sub hsum hconst, integral_add h2g hh, integral_const_mul]
  rw [setIntegral_const, volume_real_Ioo_zero_one, smul_eq_mul, one_mul]

end Parisi.Retention.Proofs
