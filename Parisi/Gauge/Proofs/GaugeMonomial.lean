module
public import Parisi.Gauge.Statements.Curvature
public import Parisi.Vendor.Spin.SpinGlassOrder.FiniteLogPartitionHessian

namespace Parisi.Gauge.Proofs

private theorem gaugePortLog_contDiff {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (a : Noise V) (e : Fin n ≃ Features V) :
    ContDiff ℝ 2 (gaugePortLog a e) :=
  SpinGlass.contDiff_monomialLogPartition (gaugeSites V ∘ e) (gaugeSquares a ∘ e)

private theorem gaugePortLog_posSemidef {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (a : Noise V) (e : Fin n ≃ Features V) (x : Fin n → ℝ) :
    (SpinGlass.Internal.coordinateHessian (gaugePortLog a e) x).PosSemidef :=
  SpinGlass.coordinateHessian_monomialLogPartition_posSemidef
    (gaugeSites V ∘ e) (gaugeSquares a ∘ e) x

private theorem gaugePortLog_quadratic_nonneg {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (a : Noise V) (e : Fin n ≃ Features V) (x u : Fin n → ℝ) :
    0 ≤ dotProduct u ((SpinGlass.Internal.coordinateHessian (gaugePortLog a e) x).mulVec u) := by
  have h := (gaugePortLog_posSemidef a e x).dotProduct_mulVec_nonneg u
  simpa only [star_trivial] using h

public theorem GaugeMonomial : Parisi.GaugeMonomialStatement := by
  intro V _ _ a n e
  exact ⟨gaugePortLog_contDiff a e, fun x u => gaugePortLog_quadratic_nonneg a e x u⟩

end Parisi.Gauge.Proofs
