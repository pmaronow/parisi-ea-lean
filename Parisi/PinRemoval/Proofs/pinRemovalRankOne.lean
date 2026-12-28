module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private theorem av_const_mul {U : Type} [Fintype U] (p g : U → ℝ) (c : ℝ) :
    av p (fun u => c * g u) = c * av p g := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

private theorem av_mul_const {U : Type} [Fintype U] (p g : U → ℝ) (c : ℝ) :
    av p (fun u => g u * c) = av p g * c := by
  simp only [av, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by ring

public theorem pinRemovalRankOne : Parisi.pinRemovalRankOneStatement := by
  intro U _ p g n t
  have h1 : (∑ a, ∑ b, g (t a) * g (t b)) = (∑ a, g (t a)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ a, av p (fun u => g (t a) * g u)) = (∑ a, g (t a)) * av p g := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => av_const_mul p g (g (t a))
  have h3 : av p (fun u => g u * g u) = av p (fun u => g u ^ 2) := by
    simp only [av, sq]
  have h4 : av p (fun u => av p (fun v => g u * g v)) = av p g ^ 2 := by
    simp only [av_const_mul, av_mul_const, sq]
  simp only [diagCoef, coef, slope]
  rw [h1, h2, h3, h4]
  ring

end Parisi.PinRemoval.Proofs
