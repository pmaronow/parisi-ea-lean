module
public import Parisi.Gauge.Statements.Density

namespace Parisi.Gauge.Proofs

open MeasureTheory Local
open scoped ENNReal

section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem gaussianQuadratic_reflect (a z : Noise V) :
    SpinGlass.gaussianQuadratic (gaugeReflect a z) = SpinGlass.gaussianQuadratic z := by
  unfold SpinGlass.gaussianQuadratic
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold gaugeReflect gaugeParity
  split_ifs <;> ring

private theorem gaugeLikelihood_eq_posterior {a : Noise V} (ha : gaugeDictionary a)
    (τ : Spin V) (z : Noise V) :
    gaugeLikelihood a (some τ) z =
      SpinGlass.twoReplicaPosteriorWeight (gaugeSites V) (gaugeSquares a) (gaugeReflect a z) τ := by
  obtain ⟨-, -, hW⟩ := ha z
  have h₁ : SpinGlass.monomialGibbsWeight (gaugeSites V) (gaugeSquares a) (gaugeReflect a z)
      (fun _ => true) = spinWeight a z (allPlus V) := hW (allPlus V)
  have h₂ : SpinGlass.monomialGibbsWeight (gaugeSites V) (gaugeSquares a) (gaugeReflect a z) τ =
      spinWeight a z τ := hW τ
  show spinWeight a z (allPlus V) * spinWeight a z τ = _
  rw [SpinGlass.twoReplicaPosteriorWeight, h₁, h₂]

private theorem gaugePotential_eq_posterior {a : Noise V} (ha : gaugeDictionary a)
    (τ : Spin V) (z : Noise V) :
    gaugePotential a (some τ) z =
      SpinGlass.twoReplicaPosteriorPotential (gaugeSites V) (gaugeSquares a) τ (gaugeReflect a z) := by
  obtain ⟨hExp, hPart, -⟩ := ha z
  have hAll : SpinGlass.monomialExponent (gaugeSites V) (gaugeSquares a) (gaugeReflect a z)
      (fun _ => true) = amplitudeEnergy a z (allPlus V) := hExp (allPlus V)
  have hTau : SpinGlass.monomialExponent (gaugeSites V) (gaugeSquares a) (gaugeReflect a z) τ =
      amplitudeEnergy a z τ := hExp τ
  show SpinGlass.gaussianQuadratic z - amplitudeEnergy a z (allPlus V)
      - amplitudeEnergy a z τ + 2 * Real.log (partition (amplitudeEnergy a z)) = _
  unfold SpinGlass.twoReplicaPosteriorPotential
  rw [gaussianQuadratic_reflect, hAll, hTau, hPart]

end

public theorem GaugeJointDensity : Parisi.GaugeJointDensityStatement := by
  intro V _ _ a ha h1 h3 h4 τ
  unfold gaugeReweight at h3 h4
  unfold gaugeVolumeEq
  calc gaugeRaw a (some τ)
      = (iid (Features V)).toMeasure.withDensity
          (fun z => ENNReal.ofReal (gaugeLikelihood a (some τ) z)) := rfl
    _ = (iid (Features V)).toMeasure.withDensity
          ((fun g => ENNReal.ofReal
            (SpinGlass.twoReplicaPosteriorWeight (gaugeSites V) (gaugeSquares a) g τ)) ∘
            gaugeReflect a) := by
        congr 1
        funext z
        exact congrArg ENNReal.ofReal (gaugeLikelihood_eq_posterior ha τ z)
    _ = ((iid (Features V)).toMeasure.withDensity
          (fun g => ENNReal.ofReal
            (SpinGlass.twoReplicaPosteriorWeight (gaugeSites V) (gaugeSquares a) g τ))).map
          (gaugeReflect a) := (h3 _).symm
    _ = ((SpinGlass.standardGaussianVector (Features V)).withDensity
          (fun g => ENNReal.ofReal
            (SpinGlass.twoReplicaPosteriorWeight (gaugeSites V) (gaugeSquares a) g τ))).map
          (gaugeReflect a) := by
        rw [h1]
    _ = ((volume : Measure (Noise V)).withDensity
          (fun g => ENNReal.ofReal (Real.exp
            (-SpinGlass.twoReplicaPosteriorPotential (gaugeSites V) (gaugeSquares a) τ g)))).map
          (gaugeReflect a) := by
        rw [SpinGlass.twoReplicaPosterior_withDensity]
    _ = (volume : Measure (Noise V)).withDensity
          ((fun g => ENNReal.ofReal (Real.exp
            (-SpinGlass.twoReplicaPosteriorPotential (gaugeSites V) (gaugeSquares a) τ g))) ∘
            gaugeReflect a) := h4 _
    _ = (volume : Measure (Noise V)).withDensity
          (fun z => ENNReal.ofReal (Real.exp (-gaugePotential a (some τ) z))) := by
        congr 1
        funext z
        simp only [Function.comp_apply, gaugePotential_eq_posterior ha τ z]

end Parisi.Gauge.Proofs
