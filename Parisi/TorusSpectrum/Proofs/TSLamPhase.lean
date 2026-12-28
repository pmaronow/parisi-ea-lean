module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

private theorem inv_two_mul_eq (D S : ℝ) :
    (2 * D)⁻¹ * (2 * S) = S / D := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [← div_eq_inv_mul, mul_div_mul_left S D h2]

private theorem pair_eq (d : Parisi.Dim) (L : Parisi.Side) (k : Parisi.Torus d L)
    (hWave : Parisi.TSWaveStatement) (hAxis : Parisi.TSAxisPhaseStatement) (i : Parisi.Axis d) :
    Parisi.Spatial.wave k (Parisi.axis i) + Parisi.Spatial.wave k (-Parisi.axis i)
      = (((2 * (ZMod.stdAddChar (k i)).re : ℝ)) : ℂ) := by
  rw [(hWave d L k).2.2.2.1 (Parisi.axis i), hAxis d L k i, Complex.add_conj]

public theorem TSLamPhase : Parisi.TSLamPhaseStatement := by
  intro hWave hAxis d L k
  have hsum : ∑ i : Parisi.Axis d,
      (Parisi.Spatial.wave k (Parisi.axis i) + Parisi.Spatial.wave k (-Parisi.axis i))
        = ((2 * ∑ i : Parisi.Axis d, (ZMod.stdAddChar (k i)).re : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl (fun i _ => pair_eq d L k hWave hAxis i), ← Complex.ofReal_sum,
      Finset.mul_sum]
  have hcoef : (2 * ((d.val : ℕ) : ℂ))⁻¹ = (((2 * ((d.val : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum, hcoef, ← Complex.ofReal_mul]
  simp only [Parisi.Spatial.lam, Parisi.mean, Fintype.card_fin]
  congr 1
  exact inv_two_mul_eq _ _

end Parisi.TorusSpectrum.Proofs
