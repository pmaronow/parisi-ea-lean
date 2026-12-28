module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

theorem oi_aux_bound (X C : ℝ) (m a u b : ℕ) (hC : 0 < C) (hX : 2 ≤ X)
    (hub : (u:ℝ) + b ≤ X) (hca : C * ((a+m : ℕ) : ℝ) ≤ X) :
    (u:ℝ) * wordCost C a m + u * shortSize m u ≤ 8 * X^(4*m+2) ∧
    (u:ℝ) * wordCost C a m ≤ 8 * X^(4*m+2) ∧
    ((u:ℝ)+b)^2 * wordCost C a m ≤ 8 * X^(4*m+2) := by
  have hX0 : (0:ℝ) ≤ X := by linarith
  have hu0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
  have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hux : (u:ℝ) ≤ X := by linarith
  have hc0 : (0:ℝ) ≤ C * ((a+m : ℕ) : ℝ) := mul_nonneg hC.le (Nat.cast_nonneg _)
  have hW0 : 0 ≤ wordCost C a m := by
    unfold wordCost; exact pow_nonneg hc0 _
  have hW : wordCost C a m ≤ X^(4*m) := by
    unfold wordCost; exact pow_le_pow_left₀ hc0 hca _
  have h2 : (2:ℝ)^(4*m) ≤ X^(4*m) := pow_le_pow_left₀ (by norm_num) hX _
  have hS : shortSize m u = (u:ℝ) * (4 * 2^(4*m)) := by
    unfold shortSize; ring
  have hXX : X ≤ X * X := by nlinarith
  have hY0 : (0:ℝ) ≤ X^(4*m) := pow_nonneg hX0 _
  have hT0 : (0:ℝ) ≤ X^(4*m+2) := pow_nonneg hX0 _
  have hT : X^(4*m+2) = X^(4*m) * (X*X) := by ring
  have hT2 : X^(4*m+2) = X^2 * X^(4*m) := by ring

  have huW : (u:ℝ) * wordCost C a m ≤ X^(4*m) * (X*X) := by
    have h1 : (u:ℝ) * wordCost C a m ≤ X * X^(4*m) := mul_le_mul hux hW hW0 hX0
    have h3 : X * X^(4*m) ≤ X*X * X^(4*m) := mul_le_mul_of_nonneg_right hXX hY0
    have e : X*X * X^(4*m) = X^(4*m) * (X*X) := by ring
    linarith

  have hu2 : (u:ℝ)^2 ≤ X^2 := pow_le_pow_left₀ hu0 hux 2
  have hp : (u:ℝ)^2 * 2^(4*m) ≤ X^2 * X^(4*m) :=
    mul_le_mul hu2 h2 (by positivity) (by positivity)
  have hsq : ((u:ℝ)+b)^2 ≤ X^2 := pow_le_pow_left₀ (by positivity) hub 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    have e1 : (u:ℝ) * ((u:ℝ) * (4 * 2^(4*m))) = 4 * ((u:ℝ)^2 * 2^(4*m)) := by ring
    linarith [huW, hT, hT2, hp, e1, hT0]
  · linarith [huW, hT, hT0]
  · have h4 : ((u:ℝ)+b)^2 * wordCost C a m ≤ X^2 * X^(4*m) :=
      mul_le_mul hsq hW hW0 (by positivity)
    linarith [h4, hT2, hT0]

theorem oi_local_of_base (hbase : oiBaseCostStatement) : oiLocalCostStatement := by
  intro C m n v b hC hm
  dsimp only
  have h0 := hbase C m n v b 0 0 hC hm (Nat.zero_le _) (Nat.zero_le _)
  dsimp only at h0
  obtain ⟨hX0, -, -⟩ := h0
  constructor
  · unfold oiH
    have h1 : (1:ℝ) ≤ oiX C m n v b ^ (4*m+2) := one_le_pow₀ (by linarith)
    linarith
  · intro a u ha hu
    have hb := hbase C m n v b a u hC hm ha hu
    dsimp only at hb
    obtain ⟨hX, hub, hca⟩ := hb
    obtain ⟨h1, h2, h3⟩ := oi_aux_bound (oiX C m n v b) C m a u b hC hX hub hca
    unfold oiH
    exact ⟨h1, h2, h3⟩

public theorem OiPowerCost : Parisi.oiPowerCostStatement := by
  intro hbase
  exact oi_local_of_base hbase

end Parisi.OddIteration.Proofs
