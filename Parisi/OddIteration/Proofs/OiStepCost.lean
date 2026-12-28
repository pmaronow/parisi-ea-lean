module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi
open Parisi.Spatial

private theorem oiRadiusBase_ge_one (m R : ℕ) : 1 ≤ 1 + 3 * (growRadius 60 m R : ℝ) := by
  have h : (0:ℝ) ≤ (growRadius 60 m R : ℝ) := Nat.cast_nonneg _
  linarith

private theorem oiJ_ge_one (C : ℝ) (m n v R : ℕ) (hH : 1 ≤ oiH C m n v 0) :
    1 ≤ oiJ C m n v R := by
  unfold oiJ
  exact one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ (oiRadiusBase_ge_one m R))

private theorem oiStepTerm (C : ℝ) (m n v R a u S : ℕ) (hH : 1 ≤ oiH C m n v 0)
    (hloc : (u:ℝ)^2 * wordCost C a m ≤ oiH C m n v 0)
    (hS : S ≤ growRadius 60 m R) :
    (u:ℝ)^2 * wordCost C a m * (1 + 3 * (S:ℝ))^m ≤ oiJ C m n v R := by
  unfold oiJ
  have hSR : (S:ℝ) ≤ (growRadius 60 m R : ℝ) := by exact_mod_cast hS
  have hpow : (1 + 3 * (S:ℝ))^m ≤ (1 + 3 * (growRadius 60 m R : ℝ))^m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have hH0 : (0:ℝ) ≤ oiH C m n v 0 := by linarith
  exact mul_le_mul hloc hpow (by positivity) hH0

public theorem OiStepCost : Parisi.oiStepCostStatement := by
  intro hLocal C m n v R hC hm
  obtain ⟨hH, hall⟩ := hLocal C m n v 0 hC hm
  refine ⟨oiJ_ge_one C m n v R hH, ?_⟩
  intro a u S ha hu hS
  have hloc := (hall a u ha hu).2.2
  simp only [Nat.cast_zero, add_zero] at hloc
  exact oiStepTerm C m n v R a u S hH hloc hS

end Parisi.OddIteration.Proofs
