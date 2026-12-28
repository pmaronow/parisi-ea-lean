module
public import Parisi.Chaining.Statements.Bounds

public section
namespace Parisi

theorem chainingSup_of_integrable_mean (integrableSup : ChainingSupIntegrableStatement)
    (meanSup : ChainingSupMeanStatement) : ChainingSupStatement := by
  intro Ω I _ _ _ P X hm hi hc
  obtain ⟨hm', hi'⟩ := integrableSup Ω I P X hm hi
  exact ⟨hm', hi', meanSup Ω I P X hi hc hi'⟩

theorem chainingReal_of_bounds : ChainingRealStatement := by
  intro L M W Γ hL hW hM hΓ
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := L))
    (ENNReal.ofReal_ne_top (r := W))
  have h := ENNReal.toReal_mono hfin hΓ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal hW] at h
  rw [mul_assoc]
  exact hM.trans (mul_le_mul_of_nonneg_left h (by norm_num))

end Parisi
