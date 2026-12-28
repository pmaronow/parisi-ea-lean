module
public import Parisi.Guerra.Statements.Pressure

namespace Parisi.Guerra.Proofs

private theorem spin_card_real (V : Type) [Fintype V] [DecidableEq V] :
    (Fintype.card (Parisi.Spin V) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow]
  norm_num

private theorem partition_bounds (V : Type) [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (B : ℝ) (hH : ∀ σ, |H σ| ≤ B) :
    (2 : ℝ) ^ Fintype.card V * Real.exp (-B) ≤ Parisi.partition H ∧
      Parisi.partition H ≤ (2 : ℝ) ^ Fintype.card V * Real.exp B := by
  have hcard := spin_card_real V
  unfold Parisi.partition
  constructor
  · have hsum : ∑ _σ : Parisi.Spin V, Real.exp (-B) ≤ ∑ σ, Real.exp (H σ) := by
      apply Finset.sum_le_sum
      intro σ _
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp (hH σ)).1
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
    exact hsum
  · have hsum : ∑ σ, Real.exp (H σ) ≤ ∑ _σ : Parisi.Spin V, Real.exp B := by
      apply Finset.sum_le_sum
      intro σ _
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp (hH σ)).2
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
    exact hsum

public theorem GuerraSpinLogBound : Parisi.GuerraSpinLogBoundStatement := by
  intro V _ _ H B hH
  obtain ⟨hlo, hhi⟩ := partition_bounds V H B hH
  have hA : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hpos : 0 < (2 : ℝ) ^ Fintype.card V * Real.exp (-B) := by positivity
  have hZpos : 0 < Parisi.partition H := lt_of_lt_of_le hpos hlo
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) hl2
  have hlog_lo := Real.log_le_log hpos hlo
  have hlog_hi := Real.log_le_log hZpos hhi
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog_lo
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog_hi
  rw [abs_le]
  constructor <;> linarith

end Parisi.Guerra.Proofs
