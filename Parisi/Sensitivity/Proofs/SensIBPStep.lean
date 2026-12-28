module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory

private theorem sensIBP_fiber (hScalar : Parisi.SensScalarStatement)
    (hGauss : Parisi.Contracts.GaussianStatement) (hReg : Parisi.SensMagRegularStatement)
    (hDiff : Parisi.SensMagDiffStatement) {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (j : Parisi.Features V) (z : Parisi.Noise V) :
    ∫ x, x * Parisi.sensMag a j (Function.update z j x) ∂Parisi.standard =
      ∫ x, a j * (1 - Parisi.sensMag a j (Function.update z j x) ^ 2) ∂Parisi.standard :=
  hScalar hGauss (fun x => Parisi.sensMag a j (Function.update z j x)) (a j)
    (fun x => (hReg V a j).2.1 (Function.update z j x))
    (fun x => hDiff V a z j x)

private theorem sensIBP_core (hSlice : Parisi.SensSliceStatement)
    (hReg : Parisi.SensMagRegularStatement) (hDiff : Parisi.SensMagDiffStatement)
    (hScalar : Parisi.SensScalarStatement) (hGauss : Parisi.Contracts.GaussianStatement)
    {V : Type} [Fintype V] [DecidableEq V] (a : Parisi.Noise V) (j : Parisi.Features V) :
    ∫ z, z j * Parisi.sensMag a j z ∂Parisi.sensNoise V =
      a j * (1 - Parisi.sensQ a j) := by
  have hcont : Continuous (Parisi.sensMag a j) := (hReg V a j).1
  have hs : Measurable (Parisi.sensMag a j) := hcont.measurable
  have hm : Measurable (fun z : Parisi.Noise V => z j * Parisi.sensMag a j z) :=
    (measurable_pi_apply j).mul hs
  have hi : Integrable (fun z : Parisi.Noise V => z j * Parisi.sensMag a j z)
      (Parisi.sensNoise V) := (hReg V a j).2.2.2.1
  have hsq : Integrable (fun z : Parisi.Noise V => Parisi.sensMag a j z ^ 2)
      (Parisi.sensNoise V) := (hReg V a j).2.2.1
  have hm2 : Measurable (fun z : Parisi.Noise V => a j * (1 - Parisi.sensMag a j z ^ 2)) :=
    (measurable_const.sub (hs.pow_const 2)).const_mul (a j)
  have hc : Integrable (fun z : Parisi.Noise V => a j * (1 - Parisi.sensMag a j z ^ 2))
      (Parisi.sensNoise V) :=
    ((integrable_const (1 : ℝ)).sub hsq).const_mul (a j)
  have h1 : ∫ z, z j * Parisi.sensMag a j z ∂Parisi.sensNoise V =
      ∫ z, ∫ x, Function.update z j x j * Parisi.sensMag a j (Function.update z j x)
        ∂Parisi.standard ∂Parisi.sensNoise V :=
    hSlice (Parisi.Features V) j (fun z => z j * Parisi.sensMag a j z) hm hi
  have h3 : ∫ z, a j * (1 - Parisi.sensMag a j z ^ 2) ∂Parisi.sensNoise V =
      ∫ z, ∫ x, a j * (1 - Parisi.sensMag a j (Function.update z j x) ^ 2)
        ∂Parisi.standard ∂Parisi.sensNoise V :=
    hSlice (Parisi.Features V) j (fun z => a j * (1 - Parisi.sensMag a j z ^ 2)) hm2 hc
  calc ∫ z, z j * Parisi.sensMag a j z ∂Parisi.sensNoise V
      = ∫ z, ∫ x, Function.update z j x j * Parisi.sensMag a j (Function.update z j x)
          ∂Parisi.standard ∂Parisi.sensNoise V := h1
    _ = ∫ z, ∫ x, x * Parisi.sensMag a j (Function.update z j x)
          ∂Parisi.standard ∂Parisi.sensNoise V := by
        simp only [Function.update_self]
    _ = ∫ z, ∫ x, a j * (1 - Parisi.sensMag a j (Function.update z j x) ^ 2)
          ∂Parisi.standard ∂Parisi.sensNoise V := by
        congr 1
        funext z
        exact sensIBP_fiber hScalar hGauss hReg hDiff a j z
    _ = ∫ z, a j * (1 - Parisi.sensMag a j z ^ 2) ∂Parisi.sensNoise V := h3.symm
    _ = a j * (1 - Parisi.sensQ a j) := by
        unfold Parisi.sensQ
        rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hsq]
        simp

public theorem SensIBPStep : Parisi.SensIBPStepStatement := by
  intro hSlice hReg hDiff hScalar hGauss V _ _ a j
  exact sensIBP_core hSlice hReg hDiff hScalar hGauss a j

end Parisi.Sensitivity.Proofs
