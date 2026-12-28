module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private theorem hits_zero_or_one {d : Parisi.Dim} {L : Parisi.Side} (n k : ℕ)
    (B : Finset (Parisi.Torus d L)) (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.hits n k B σ = 0 ∨ Parisi.Spatial.hits n k B σ = 1 := by
  unfold Parisi.Spatial.hits
  split_ifs <;> simp

private theorem hits_mul_abs {d : Parisi.Dim} {L : Parisi.Side} (n k : ℕ)
    (B : Finset (Parisi.Torus d L)) (U : (ℕ → Parisi.Spin (Parisi.Torus d L)) → ℝ)
    (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.hits n k B σ * |U σ| = |Parisi.Spatial.hits n k B σ * U σ| := by
  rcases hits_zero_or_one n k B σ with h | h <;> simp [h]

private theorem hits_mul_le {d : Parisi.Dim} {L : Parisi.Side} (n k : ℕ)
    (B : Finset (Parisi.Torus d L)) (U : (ℕ → Parisi.Spin (Parisi.Torus d L)) → ℝ)
    (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (hnn : 0 ≤ U σ) :
    Parisi.Spatial.hits n k B σ * U σ ≤ U σ := by
  rcases hits_zero_or_one n k B σ with h | h
  · rw [h, zero_mul]
    exact hnn
  · rw [h, one_mul]

public theorem PsEIndicator : Parisi.PsEIndicatorStatement := by
  intro d L G B n k U hU hhU
  constructor
  · unfold Parisi.psEval
    have hfun : (fun σ => Parisi.Spatial.hits n k B σ * |U σ|) =
        fun σ => |Parisi.Spatial.hits n k B σ * U σ| :=
      funext fun σ => hits_mul_abs n k B U σ
    rw [hfun]
    exact abs_integral_le_integral_abs
  · intro hnn
    unfold Parisi.psEval
    exact integral_mono hhU hU (fun σ => hits_mul_le n k B U σ (hnn σ))

end Parisi.PinSeries.Proofs
