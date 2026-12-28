module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

set_option maxHeartbeats 400000

private theorem sq_expand {ι : Type*} [Fintype ι] (P g v : ι → ℝ) (q : ℝ)
    (h1 : ∑ i, P i = 1) :
    ∑ i, P i * (g i - (∑ j, P j * g j) + q * v i) ^ 2 =
      (∑ i, P i * g i ^ 2) - (∑ j, P j * g j) ^ 2 + q ^ 2 * (∑ i, P i * v i ^ 2)
        + 2 * q * ((∑ i, P i * (g i * v i)) - (∑ j, P j * g j) * (∑ j, P j * v j)) := by
  have e : ∀ i, P i * (g i - (∑ j, P j * g j) + q * v i) ^ 2 =
      P i * g i ^ 2 + (∑ j, P j * g j) ^ 2 * P i + q ^ 2 * (P i * v i ^ 2)
        - 2 * (∑ j, P j * g j) * (P i * g i) + 2 * q * (P i * (g i * v i))
        - 2 * (∑ j, P j * g j) * q * (P i * v i) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1]
  ring

public theorem StRoSquare : Parisi.StRoSquareStatement := by
  unfold Parisi.StRoSquareStatement
  intro d L P g v B hP hg q
  have hP0 : ∀ σ, 0 ≤ P σ := fun σ => le_of_lt (hP.1 σ)
  have hsum : ∑ σ, P σ = 1 := hP.2
  have hS0 : ∑ σ, P σ * g σ ^ 2 ≤ B ^ 2 := by
    calc ∑ σ, P σ * g σ ^ 2 ≤ ∑ σ, P σ * B ^ 2 :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hg σ) (hP0 σ)
      _ = B ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hnn : 0 ≤ ∑ σ, P σ * (g σ - (∑ j, P j * g j) + q * v σ) ^ 2 :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hP0 σ) (sq_nonneg _)
  rw [sq_expand P g v q hsum] at hnn
  simp only [Parisi.ST.roMean, Parisi.ST.roCov]
  nlinarith [hnn, hS0, sq_nonneg (∑ j, P j * g j)]

end Parisi.SingleTransfer.Proofs
