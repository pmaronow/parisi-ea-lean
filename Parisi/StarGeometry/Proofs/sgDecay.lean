module
public import Parisi.StarGeometry.Statements.Rates

namespace Parisi.StarGeometry.Proofs

open Parisi

private lemma rpow_tenth_mul_nineteen_tenths (D : ℝ) (hD : 0 < D) :
    Real.rpow D (1/10:ℝ) * Real.rpow D (19/10:ℝ) = D^2 := by
  have h : (1/10:ℝ) + 19/10 = ((2:ℕ):ℝ) := by norm_num
  have e : Real.rpow D ((1/10:ℝ) + 19/10) =
      Real.rpow D (1/10:ℝ) * Real.rpow D (19/10:ℝ) := Real.rpow_add hD _ _
  rw [← e, h]
  exact Real.rpow_natCast D 2

private lemma sgDecay_core (C D b t : ℝ) (hC : 0 < C) (hD : 1 ≤ D)
    (h6 : 6*C ≤ Real.rpow D (1/10:ℝ))
    (hX : b^3 + (b^2+t)*D ≤ 3 * Real.rpow D (19/10:ℝ)) :
    sgRate C D b t ≤ Real.exp (-D^2/2) := by
  have hD0 : 0 < D := by linarith
  have hp : 0 ≤ Real.rpow D (19/10:ℝ) := Real.rpow_nonneg hD0.le _
  have hmul := rpow_tenth_mul_nineteen_tenths D hD0
  have h1 : C * (b^3 + (b^2+t)*D) ≤ C * (3 * Real.rpow D (19/10:ℝ)) :=
    mul_le_mul_of_nonneg_left hX hC.le
  have h3 : 6*C * Real.rpow D (19/10:ℝ) ≤
      Real.rpow D (1/10:ℝ) * Real.rpow D (19/10:ℝ) :=
    mul_le_mul_of_nonneg_right h6 hp
  have h2 : C * (3 * Real.rpow D (19/10:ℝ)) ≤ D^2/2 := by
    linarith
  unfold sgRate
  apply Real.exp_le_exp.mpr
  linarith

public theorem sgDecay : Parisi.sgDecayStatement := by
  unfold Parisi.sgDecayStatement
  intro C D b t hC hD h6 hX
  exact sgDecay_core C D b t hC hD h6 hX

end Parisi.StarGeometry.Proofs
