module
public import Parisi.Gauge.Statements.Sampling
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

namespace Parisi.Gauge.Proofs

open MeasureTheory Parisi Parisi.Local

private theorem gaugePort_integral_eq (V : Type) [Fintype V] [DecidableEq V] (a : Noise V)
    (τ : Spin V) (f : Noise V → ℝ)
    (hf : Integrable (gaugePortTest a τ f) (SpinGlass.standardGaussianVector (Features V))) :
    (∫ g, gaugePortDraw a τ f g ∂SpinGlass.standardGaussianVector (Features V)) =
      2 ^ Fintype.card V *
        ∫ g, gaugePortTest a τ f g ∂SpinGlass.standardGaussianVector (Features V) := by
  have h := SpinGlass.twoReplicaSignChange_integrable (gaugeSites V) (gaugeSquares a) τ
    (fun g => f (gaugeReflect a g)) hf
  have hcard : (2 : ℝ) ^ Fintype.card V = (Fintype.card (V → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow]
    norm_num
  rw [hcard]
  convert h using 2 <;>
    first
    | rfl
    | exact Subsingleton.elim _ _
    | (funext g; unfold gaugePortDraw; congr!)
    | congr!

public theorem GaugeWeighted : Parisi.GaugeWeightedStatement := by
  intro V _ _ a htr τ f hint
  obtain ⟨h1, h2, h3⟩ := htr τ f
  unfold gaugeSampleEq
  rw [h1, h2]
  exact gaugePort_integral_eq V a τ f (h3 hint)

end Parisi.Gauge.Proofs
