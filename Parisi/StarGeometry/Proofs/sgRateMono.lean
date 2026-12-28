module
public import Parisi.StarGeometry.Statements.Rates

namespace Parisi.StarGeometry.Proofs

open Parisi

private lemma sgRateMono_exponent_le (C D b t b' t' : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : 0 ≤ b) (hbb : b ≤ b') (htt : t ≤ t') :
    C * (b ^ 3 + (b ^ 2 + t) * D) ≤ C * (b' ^ 3 + (b' ^ 2 + t') * D) := by
  have h2 : b ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ hb hbb 2
  have h3 : b ^ 3 ≤ b' ^ 3 := pow_le_pow_left₀ hb hbb 3
  have hin : (b ^ 2 + t) * D ≤ (b' ^ 2 + t') * D :=
    mul_le_mul_of_nonneg_right (add_le_add h2 htt) hD
  exact mul_le_mul_of_nonneg_left (add_le_add h3 hin) hC

public theorem sgRateMono : Parisi.sgRateMonoStatement := by
  unfold Parisi.sgRateMonoStatement
  intro C D b t b' t' hC hD hb hbb htt
  unfold Parisi.sgRate
  apply Real.exp_le_exp.mpr
  have hex := sgRateMono_exponent_le C D b t b' t' hC.le hD hb hbb htt
  linarith

end Parisi.StarGeometry.Proofs
