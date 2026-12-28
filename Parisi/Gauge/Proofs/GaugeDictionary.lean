module
public import Parisi.Gauge.Statements.Action

namespace Parisi.Gauge.Proofs

private theorem sqrt_square_mul_reflect {I : Type} (a z : I → ℝ) (j : I) :
    Real.sqrt (Parisi.gaugeSquares a j) * Parisi.gaugeReflect a z j = a j * z j := by
  unfold Parisi.gaugeSquares Parisi.gaugeReflect Parisi.gaugeParity
  rw [Real.sqrt_sq_eq_abs]
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · rw [abs_of_nonneg (not_lt.mp h)]
    ring

private theorem exponent_eq_energy (V : Type) [Fintype V] [DecidableEq V]
    (hV : Parisi.gaugeCharacters V) (a z : Parisi.Noise V) (σ : Parisi.Spin V) :
    SpinGlass.monomialExponent (Parisi.gaugeSites V) (Parisi.gaugeSquares a)
        (Parisi.gaugeReflect a z) σ =
      Parisi.amplitudeEnergy a z σ := by
  have hsm : ∀ (τ : Parisi.Spin V) (j : Parisi.Features V),
      SpinGlass.spinMonomial (Parisi.gaugeSites V) j τ = Parisi.feature τ j := hV.1
  unfold SpinGlass.monomialExponent Parisi.amplitudeEnergy
  apply Finset.sum_congr rfl
  intro j _
  rw [sqrt_square_mul_reflect a z j, hsm σ j]

private theorem partition_eq_energy (V : Type) [Fintype V] [DecidableEq V]
    (hV : Parisi.gaugeCharacters V) (a z : Parisi.Noise V) :
    SpinGlass.monomialPartition (Parisi.gaugeSites V) (Parisi.gaugeSquares a)
        (Parisi.gaugeReflect a z) =
      Parisi.partition (Parisi.amplitudeEnergy a z) := by
  unfold SpinGlass.monomialPartition Parisi.partition
  simp only [exponent_eq_energy V hV a z]
  convert rfl

private theorem weight_eq_spinWeight (V : Type) [Fintype V] [DecidableEq V]
    (hV : Parisi.gaugeCharacters V) (a z : Parisi.Noise V) (σ : Parisi.Spin V) :
    SpinGlass.monomialGibbsWeight (Parisi.gaugeSites V) (Parisi.gaugeSquares a)
        (Parisi.gaugeReflect a z) σ =
      Parisi.Local.spinWeight a z σ := by
  unfold SpinGlass.monomialGibbsWeight Parisi.Local.spinWeight
  rw [exponent_eq_energy V hV a z σ, partition_eq_energy V hV a z]

public theorem GaugeDictionary : Parisi.GaugeDictionaryStatement := by
  intro V instF instD hV a z
  exact ⟨exponent_eq_energy V hV a z, partition_eq_energy V hV a z,
    weight_eq_spinWeight V hV a z⟩

end Parisi.Gauge.Proofs
