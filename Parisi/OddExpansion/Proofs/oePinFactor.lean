module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private theorem oePinFactor_core (x : ℝ) (A m v : ℕ) (hx : 0 < x) (hA : 1 ≤ A) (hm : 4 ≤ m)
    (hlog : (m:ℝ)^20 ≤ (A:ℝ) * Real.log x) (hvA : v ≤ A * m^4) :
    2 * (v:ℝ) ≤ Real.rpow x (2 * (A:ℝ)^2 / (m:ℝ)) := by
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith
  have hA0 : (0:ℝ) ≤ (A:ℝ) := by
    have : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
    linarith
  have hvR : (v:ℝ) ≤ (A:ℝ) * (m:ℝ)^4 := by exact_mod_cast hvA

  have hm5 : (m:ℝ)^5 ≤ (m:ℝ)^20 := pow_le_pow_right₀ hm1 (by norm_num)
  have h1 : (v:ℝ) * (m:ℝ) ≤ (A:ℝ) * (m:ℝ)^4 * (m:ℝ) :=
    mul_le_mul_of_nonneg_right hvR hm0.le
  have h2 : (A:ℝ) * (m:ℝ)^4 * (m:ℝ) ≤ (A:ℝ) * (m:ℝ)^20 := by
    have e : (A:ℝ) * (m:ℝ)^4 * (m:ℝ) = (A:ℝ) * (m:ℝ)^5 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm5 hA0
  have h3 : (A:ℝ) * (m:ℝ)^20 ≤ (A:ℝ) * ((A:ℝ) * Real.log x) :=
    mul_le_mul_of_nonneg_left hlog hA0
  have hkey : (v:ℝ) * (m:ℝ) ≤ (A:ℝ)^2 * Real.log x := by
    have e : (A:ℝ) * ((A:ℝ) * Real.log x) = (A:ℝ)^2 * Real.log x := by ring
    linarith

  have h2v : 2 * (v:ℝ) ≤ Real.exp (2 * (v:ℝ)) := by
    have := Real.add_one_le_exp (2 * (v:ℝ))
    linarith
  have hexp : Real.exp (2 * (v:ℝ)) ≤ Real.exp (Real.log x * (2 * (A:ℝ)^2 / (m:ℝ))) := by
    apply Real.exp_le_exp.mpr
    have e : Real.log x * (2 * (A:ℝ)^2 / (m:ℝ)) = (2 * (A:ℝ)^2 * Real.log x) / (m:ℝ) := by
      ring
    rw [e, le_div_iff₀ hm0]
    have e2 : 2 * (v:ℝ) * (m:ℝ) = 2 * ((v:ℝ) * (m:ℝ)) := by ring
    have e3 : 2 * (A:ℝ)^2 * Real.log x = 2 * ((A:ℝ)^2 * Real.log x) := by ring
    rw [e2, e3]
    linarith
  have hr : Real.rpow x (2 * (A:ℝ)^2 / (m:ℝ)) = Real.exp (Real.log x * (2 * (A:ℝ)^2 / (m:ℝ))) :=
    Real.rpow_def_of_pos hx _
  rw [hr]
  linarith

public theorem oePinFactor : Parisi.oePinFactorStatement := by
  unfold Parisi.oePinFactorStatement
  intro d A m b n v R h
  have hx : (0:ℝ) < ((d.val : ℕ) : ℝ) := by exact_mod_cast d.pos
  unfold Parisi.Spatial.extended Parisi.Spatial.regime at h
  obtain ⟨⟨hA, hm, _, hlog, _, _⟩, _, hvA, _⟩ := h
  unfold Parisi.Spatial.budget
  exact oePinFactor_core ((d.val : ℕ) : ℝ) A m v hx hA hm hlog hvA

end Parisi.OddExpansion.Proofs
