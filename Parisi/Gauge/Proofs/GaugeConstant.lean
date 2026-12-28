module
public import Parisi.Gauge.Statements.Sampling
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

namespace Parisi.Gauge.Proofs

open MeasureTheory

section
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem spin_card_real :
    ((Fintype.card (V → Bool) : ℕ) : ℝ) = 2 ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

private theorem portDraw_eq_const (a : Noise V) (τ : Spin V) :
    (∫ g, gaugePortDraw a τ (fun _ => 1) g ∂SpinGlass.standardGaussianVector (Features V)) =
      2 ^ Fintype.card V *
        ∫ g, gaugePortTest a τ (fun _ => 1) g ∂SpinGlass.standardGaussianVector (Features V) := by
  have h := SpinGlass.twoReplicaSignChange V (Features V) (gaugeSites V) (gaugeSquares a) τ
    (fun _ => (1 : ℝ)) continuous_const ⟨1, fun _ => by simp⟩
  rw [← spin_card_real]
  unfold gaugePortDraw gaugePortTest
  simp only [mul_one] at h ⊢
  convert h using 2
  all_goals first
    | rfl
    | (congr! 2 <;> first
        | rfl
        | exact congrArg (fun i : Fintype (V → Bool) => @Finset.univ (V → Bool) i)
            (Subsingleton.elim _ _))

end

public theorem GaugeConstant : Parisi.GaugeConstantStatement := by
  unfold Parisi.GaugeConstantStatement
  intro V _ _ a hT τ
  unfold gaugeTransport at hT
  obtain ⟨h1, h2, -⟩ := hT τ (fun _ => 1)
  unfold gaugeSampleEq
  rw [h1, h2]
  exact portDraw_eq_const a τ

end Parisi.Gauge.Proofs
