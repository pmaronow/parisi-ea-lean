module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma rounding_radius (m R r : ℕ)
    (hr : 2 + (r:ℝ) ≤ Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ))) :
    r ≤ growRadius 60 m R := by
  have hR : (0:ℝ) ≤ 2 + (R:ℝ) := by positivity
  have hsq : (0:ℝ) ≤ (m:ℝ)^2 := by positivity
  have hexp : Real.exp (31*(m:ℝ)^2) ≤ Real.exp (60*(m:ℝ)^2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hceil : Real.exp (60*(m:ℝ)^2) ≤ (⌈Real.exp (60*(m:ℝ)^2)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have h2 : Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ)) ≤ Real.exp (60*(m:ℝ)^2) * (2 + (R:ℝ)) :=
    mul_le_mul_of_nonneg_right hexp hR
  have h3 : Real.exp (60*(m:ℝ)^2) * (2 + (R:ℝ)) ≤
      (⌈Real.exp (60*(m:ℝ)^2)⌉₊ : ℝ) * (2 + (R:ℝ)) :=
    mul_le_mul_of_nonneg_right hceil hR
  have key : (r:ℝ) ≤ ((growRadius 60 m R : ℕ) : ℝ) := by
    unfold growRadius
    push_cast
    linarith
  exact_mod_cast key

private lemma rounding_log (m R r A : ℕ) (hm : 4 ≤ m)
    (hr : 2 + (r:ℝ) ≤ Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ)))
    (hA : Real.log (2 + (R:ℝ)) ≤ (A:ℝ)*m^3) :
    Real.log (2 + (r:ℝ)) ≤ ((A+100:ℕ):ℝ)*m^3 := by
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by linarith
  have hm0 : (0:ℝ) ≤ (m:ℝ) := by linarith
  have hR : (0:ℝ) < 2 + (R:ℝ) := by positivity
  have hrpos : (0:ℝ) < 2 + (r:ℝ) := by positivity
  have hE : (0:ℝ) < Real.exp (31*(m:ℝ)^2) := Real.exp_pos _
  have hlog1 : Real.log (2 + (r:ℝ)) ≤
      Real.log (Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ))) :=
    Real.log_le_log hrpos hr
  have hlog2 : Real.log (Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ))) =
      31*(m:ℝ)^2 + Real.log (2 + (R:ℝ)) := by
    rw [Real.log_mul hE.ne' hR.ne', Real.log_exp]
  have hsq : (m:ℝ)^2 ≤ (m:ℝ)^3 :=
    pow_le_pow_right₀ hm1 (by norm_num)
  have hcube : (0:ℝ) ≤ (m:ℝ)^3 := by positivity
  have hsum : Real.log (2 + (r:ℝ)) ≤ (A:ℝ)*(m:ℝ)^3 + 31*(m:ℝ)^3 := by
    linarith
  have htarget : ((A+100:ℕ):ℝ)*(m:ℝ)^3 = (A:ℝ)*(m:ℝ)^3 + 100*(m:ℝ)^3 := by
    push_cast
    ring
  rw [htarget]
  linarith

public theorem OiVRounding : Parisi.oiVRoundingStatement := by
  intro m R r hm hr
  refine ⟨rounding_radius m R r hr, ?_⟩
  intro A hA
  exact rounding_log m R r A hm hr hA

end Parisi.OddIteration.Proofs
