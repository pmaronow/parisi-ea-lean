module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private theorem exp_neg_four_eq (y : ℝ) :
    Real.exp (-4 * y) = (Real.exp (-1 * y)) ^ 4 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem lap_neg_one {X : Type} [Fintype X] (w Y : X → ℝ) :
    lap w Y (-1) = ∑ τ, w τ * Real.exp (-1 * Y τ) := rfl

private theorem lap_neg_four {X : Type} [Fintype X] (w Y : X → ℝ) :
    lap w Y (-4) = ∑ τ, w τ * (Real.exp (-1 * Y τ)) ^ 4 := by
  unfold lap avg
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only
  rw [exp_neg_four_eq]

public theorem BranchSquares : Parisi.BranchSquaresStatement := by
  unfold BranchSquaresStatement
  intro X _ w Y hw
  unfold prob at hw
  obtain ⟨hnn, hsum⟩ := hw
  have hpow :=
    Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset X) w
      (fun τ => Real.exp (-1 * Y τ)) (fun i _ => hnn i) hsum
      (fun i _ => (Real.exp_pos _).le) 4
  rw [lap_neg_one, lap_neg_four]
  exact hpow

end Parisi.Branch.Proofs
