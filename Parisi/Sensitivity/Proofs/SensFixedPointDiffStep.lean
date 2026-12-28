module
public import Parisi.Sensitivity.Statements.Path
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace Parisi.Sensitivity.Proofs

open Parisi.Local

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem hasDerivAt_energy_line (a d z : Parisi.Noise V) (σ : Parisi.Spin V) (s : ℝ) :
    HasDerivAt (fun r => Parisi.amplitudeEnergy (Parisi.sensLine a d r) z σ)
      (lin d (gaugeNoise σ z)) s := by
  have hterm : ∀ e ∈ (Finset.univ : Finset (Parisi.Features V)),
      HasDerivAt (fun r => (a e + r * d e) * z e * Parisi.feature σ e)
        (d e * (z e * Parisi.feature σ e)) s := by
    intro e _
    have h := (((hasDerivAt_id s).mul_const (d e)).const_add (a e)).mul_const
      (z e * Parisi.feature σ e)
    convert h using 1
    · funext r
      simp only [id]
      ring
    · simp only [one_mul]
  have hsum := HasDerivAt.fun_sum hterm
  have hfun : (fun r => Parisi.amplitudeEnergy (Parisi.sensLine a d r) z σ) =
      fun r => ∑ e, (a e + r * d e) * z e * Parisi.feature σ e := by
    funext r
    rfl
  rw [hfun]
  convert hsum using 1
  unfold lin gaugeNoise
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

public theorem SensFixedPointDiffStep : Parisi.SensFixedPointDiffStepStatement := by
  intro hQuotient V _ _ a d z f s
  exact hQuotient V (fun r σ => Parisi.amplitudeEnergy (Parisi.sensLine a d r) z σ)
    (fun σ => lin d (gaugeNoise σ z)) (fun σ => f (gaugeNoise σ z)) s
    (fun σ => hasDerivAt_energy_line a d z σ s)

end Parisi.Sensitivity.Proofs
