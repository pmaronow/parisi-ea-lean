module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial

private theorem psDTerm_bound_aux {d : Dim} {L : Side} (x s : Torus d L)
    (hs : ∀ h (σ : Config d L), |score h x s σ| ≤ 8 * (h:ℝ)^2)
    (n : ℕ) (U : Test d L) (σ : Config d L) :
    ∀ j : ℕ, |psDTerm x s n U j σ| ≤ psDGrowth n j * |U σ| := by
  intro j
  induction j with
  | zero =>
    simp [psDTerm, psDGrowth]
  | succ j ih =>
    have hstep : psDTerm x s n U (j+1) σ = psDTerm x s n U j σ * score (n+2*j) x s σ := rfl
    have hsc : |score (n+2*j) x s σ| ≤ 8 * ((n:ℝ) + 2*(j:ℝ))^2 := by
      have h := hs (n+2*j) σ
      push_cast at h
      exact h
    have hA : (0:ℝ) ≤ (n:ℝ) + 2*(j:ℝ) := by positivity
    have hAB : (n:ℝ) + 2*(j:ℝ) ≤ (n:ℝ) + 2*((j+1:ℕ):ℝ) := by
      push_cast
      linarith
    have hpow : ((n:ℝ) + 2*(j:ℝ))^(2*j+2) ≤ ((n:ℝ) + 2*((j+1:ℕ):ℝ))^(2*j+2) :=
      pow_le_pow_left₀ hA hAB _
    have hG : 0 ≤ psDGrowth n j * |U σ| :=
      mul_nonneg (by unfold psDGrowth; positivity) (abs_nonneg _)
    rw [hstep, abs_mul]
    calc |psDTerm x s n U j σ| * |score (n+2*j) x s σ|
        ≤ (psDGrowth n j * |U σ|) * (8 * ((n:ℝ) + 2*(j:ℝ))^2) :=
          mul_le_mul ih hsc (abs_nonneg _) hG
      _ = 8^j * ((n:ℝ) + 2*(j:ℝ))^(2*j) * (8 * ((n:ℝ) + 2*(j:ℝ))^2) * |U σ| := by
          unfold psDGrowth
          ring
      _ = 8^(j+1) * ((n:ℝ) + 2*(j:ℝ))^(2*j+2) * |U σ| := by
          ring
      _ ≤ 8^(j+1) * ((n:ℝ) + 2*((j+1:ℕ):ℝ))^(2*j+2) * |U σ| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (abs_nonneg _)
      _ = psDGrowth n (j+1) * |U σ| := by
          unfold psDGrowth
          push_cast
          ring

public theorem PsDTermBound : Parisi.PsDTermBoundStatement := by
  unfold Parisi.PsDTermBoundStatement
  intro d L x s hs n U j σ
  exact psDTerm_bound_aux x s hs n U σ j

end Parisi.PinSeries.Proofs
