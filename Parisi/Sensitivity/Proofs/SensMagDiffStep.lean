module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open Parisi Parisi.Local

private theorem gibbs_quotient_alg {ι : Type} [Fintype ι] (w f : ι → ℝ) (c : ℝ)
    (hw : ∑ i, w i = 1) (hf : ∀ i, f i * f i = 1) :
    (∑ i, w i * (f i * (c * f i))) - (∑ i, w i * f i) * (∑ i, w i * (c * f i))
      = c * (1 - (∑ i, w i * f i) ^ 2) := by
  have h1 : ∑ i, w i * (f i * (c * f i)) = c := by
    have hterm : ∀ i, w i * (f i * (c * f i)) = c * w i := fun i => by
      linear_combination (c * w i) * hf i
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, hw, mul_one]
  have h2 : ∑ i, w i * (c * f i) = c * ∑ i, w i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2]
  ring

private theorem feature_mul_self (hS : Parisi.SensSignsStatement) (V : Type)
    (σ : Spin V) (j : Features V) : feature σ j * feature σ j = 1 := by
  have h := hS V σ j
  have h2 : feature σ j * feature σ j = |feature σ j| * |feature σ j| :=
    (abs_mul_abs_self _).symm
  rw [h2, h, mul_one]

private theorem weights_sum (hW : Parisi.SensWeightsStatement) (V : Type) [Fintype V]
    [DecidableEq V] (a z : Noise V) : ∑ σ, spinWeight a z σ = 1 :=
  ((hW V a).2 z).2.1

public theorem SensMagDiffStep : Parisi.SensMagDiffStepStatement := by
  intro hAxis hQuot hSigns hWeights V _ _ a z j x
  have hX : ∀ σ : Spin V,
      HasDerivAt (fun r => amplitudeEnergy a (Function.update z j r) σ) (a j * feature σ j) x :=
    fun σ => hAxis V a z j σ x
  have hq := hQuot V (fun r σ => amplitudeEnergy a (Function.update z j r) σ)
    (fun σ => a j * feature σ j) (fun σ => feature σ j) x hX
  dsimp only at hq
  refine HasDerivAt.congr_deriv hq ?_
  exact gibbs_quotient_alg (fun σ => spinWeight a (Function.update z j x) σ)
    (fun σ => feature σ j) (a j) (weights_sum hWeights V a (Function.update z j x))
    (fun σ => feature_mul_self hSigns V σ j)

end Parisi.Sensitivity.Proofs
