module
public import Parisi.Gauge.Statements.Curvature

namespace Parisi.Gauge.Proofs

private theorem amplitudeEnergy_line {V : Type} [Fintype V] [DecidableEq V]
    (a z w : Parisi.Noise V) (σ : Parisi.Spin V) (r : ℝ) :
    Parisi.amplitudeEnergy a (z + r • w) σ =
      Parisi.amplitudeEnergy a z σ + r * Parisi.amplitudeEnergy a w σ := by
  unfold Parisi.amplitudeEnergy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

private theorem gaussianQuadratic_line {I : Type} [Fintype I] (z w : I → ℝ) (r : ℝ) :
    SpinGlass.gaussianQuadratic (z + r • w) =
      SpinGlass.gaussianQuadratic z + r * Parisi.Local.lin z w +
        Parisi.Local.sqNorm w * r ^ 2 / 2 := by
  unfold SpinGlass.gaussianQuadratic Parisi.Local.lin Parisi.Local.sqNorm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_div]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

public theorem GaugeBackground : Parisi.GaugeBackgroundStatement := by
  intro V _ _ a t z w
  cases t with
  | none =>
    refine ⟨Parisi.Local.lin z w - Parisi.amplitudeEnergy a w (Parisi.Local.allPlus V),
      SpinGlass.gaussianQuadratic z - Parisi.amplitudeEnergy a z (Parisi.Local.allPlus V),
      fun r => ?_⟩
    dsimp only [Parisi.gaugeLine, Parisi.gaugeBackground]
    rw [gaussianQuadratic_line, amplitudeEnergy_line]
    ring
  | some τ =>
    refine ⟨Parisi.Local.lin z w - Parisi.amplitudeEnergy a w (Parisi.Local.allPlus V) -
        Parisi.amplitudeEnergy a w τ,
      SpinGlass.gaussianQuadratic z - Parisi.amplitudeEnergy a z (Parisi.Local.allPlus V) -
        Parisi.amplitudeEnergy a z τ,
      fun r => ?_⟩
    dsimp only [Parisi.gaugeLine, Parisi.gaugeBackground]
    rw [gaussianQuadratic_line, amplitudeEnergy_line, amplitudeEnergy_line]
    ring

end Parisi.Gauge.Proofs
