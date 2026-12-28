module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.Spatial Parisi.PC
open scoped Classical

private theorem triple_sum_const_eq {d : Dim} {L : Side} (B : Finset (Torus d L)) (q : ℕ)
    (M : ℝ) :
    (∑ j ∈ Finset.range (q+1), ∑ _A ∈ B.powerset, ∑ _D : ExpList B j, M) =
      (∑ j ∈ Finset.range (q+1), ∑ _A ∈ B.powerset, ∑ _D : ExpList B j, (1:ℝ)) * M := by
  simp only [Finset.sum_mul, one_mul]

private theorem single_sum_const_eq {d : Dim} {L : Side} (B : Finset (Torus d L)) (q : ℕ)
    (M : ℝ) :
    (∑ _D : ExpList B (q+1), M) = (∑ _D : ExpList B (q+1), (1:ℝ)) * M := by
  simp only [Finset.sum_mul, one_mul]

private theorem expSums_abs_le {d : Dim} {L : Side} (B : Finset (Torus d L)) (q : ℕ)
    (U : (j : ℕ) → Finset (Torus d L) → ExpList B j → ℝ)
    (V : ExpList B (q+1) → ℝ) (M : ℝ)
    (hU : ∀ j, j ≤ q → ∀ A, A ⊆ B → ∀ D, |U j A D| ≤ M)
    (hV : ∀ D, |V D| ≤ M) :
    |(∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D, U j A D) + ∑ D, V D| ≤
      expCard B q * M := by
  have hX : |∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D, U j A D| ≤
      ∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ _D : ExpList B j, M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun j hj => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun A hA => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun D _ => ?_
    exact hU j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) A (Finset.mem_powerset.mp hA) D
  have hY : |∑ D, V D| ≤ ∑ _D : ExpList B (q+1), M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum fun D _ => hV D
  have hX' := triple_sum_const_eq B q M
  have hY' := single_sum_const_eq B q M
  calc |(∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D, U j A D) + ∑ D, V D|
      ≤ |∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D, U j A D| + |∑ D, V D| :=
        abs_add_le _ _
    _ ≤ (∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ _D : ExpList B j, (1:ℝ)) * M +
          (∑ _D : ExpList B (q+1), (1:ℝ)) * M := by
        rw [← hX', ← hY']
        exact add_le_add hX hY
    _ = expCard B q * M := by
        simp only [expCard, add_mul]

public theorem PCExpBound : Parisi.PCExpBoundStatement := by
  unfold Parisi.PCExpBoundStatement
  intro d L B q hcard U V M hM hU hV
  refine le_trans (expSums_abs_le B q U V M hU hV) ?_
  exact mul_le_mul_of_nonneg_right hcard hM

end Parisi.PinCoefficients.Proofs
