module
public import Parisi.Gauge.Statements.Density

namespace Parisi.Gauge.Proofs

open MeasureTheory
open Parisi.Local

private theorem exp_neg_real_marginal (Q A Z : ℝ) (hZ : 0 < Z) :
    Real.exp (-((Q - A) + 1 * Real.log Z)) = Real.exp (-Q) * (Real.exp A / Z) := by
  rw [show -((Q - A) + 1 * Real.log Z) = -Q + (A - Real.log Z) by ring,
    Real.exp_add, Real.exp_sub, Real.exp_log hZ]

private theorem exp_neg_gaugePotential_none {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) (hZ : 0 < partition (amplitudeEnergy a z)) :
    Real.exp (-gaugePotential a none z) =
      Real.exp (-SpinGlass.gaussianQuadratic z) * spinWeight a z (allPlus V) :=
  exp_neg_real_marginal (SpinGlass.gaussianQuadratic z) (amplitudeEnergy a z (allPlus V))
    (partition (amplitudeEnergy a z)) hZ

private theorem gaugeLikelihood_none_eq {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) :
    gaugeLikelihood a none z = spinWeight a z (allPlus V) := rfl

public theorem GaugeMarginalDensity : Parisi.GaugeMarginalDensityStatement := by
  unfold Parisi.GaugeMarginalDensityStatement
  intro V _ _ a hreg href
  obtain ⟨hpos, hcont, -, -⟩ := hreg
  unfold Parisi.gaugeVolumeEq Parisi.gaugeRaw
  rw [href, SpinGlass.standardGaussianVector_eq_withDensity]
  have hf : Measurable (fun g : Features V → ℝ =>
      ENNReal.ofReal (Real.exp (-SpinGlass.gaussianQuadratic g))) := by
    unfold SpinGlass.gaussianQuadratic
    fun_prop
  have hg : Measurable (fun z : Noise V => ENNReal.ofReal (gaugeLikelihood a none z)) :=
    (hcont (allPlus V)).measurable.ennreal_ofReal
  rw [← withDensity_mul (volume : Measure (Features V → ℝ)) hf hg]
  congr 1
  funext z
  simp only [Pi.mul_apply]
  rw [gaugeLikelihood_none_eq, exp_neg_gaugePotential_none a z (hpos z),
    ENNReal.ofReal_mul (Real.exp_pos _).le]

end Parisi.Gauge.Proofs
