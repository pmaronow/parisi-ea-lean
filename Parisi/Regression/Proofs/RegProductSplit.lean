module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

private lemma split_exponent {V : Type} [Fintype V] (ω M0 Ma : ℝ) (sd s0 sa z : V → ℝ) :
    (↑(ω * (M0 + ∑ j, sd j * s0 j * z j)) : ℂ) * Complex.I
        + ↑(-2 * (Ma + ∑ j, sd j * sa j * z j)) =
      (↑(ω * M0) : ℂ) * Complex.I - ↑(2 * Ma)
        + ∑ j, (↑(sd j) * (↑(ω * s0 j) * Complex.I - ↑(2 * sa j))) * ↑(z j) := by
  have hs : ∑ j, (↑(sd j) * (↑(ω * s0 j) * Complex.I - ↑(2 * sa j))) * ↑(z j) =
      (↑(ω * ∑ j, sd j * s0 j * z j) : ℂ) * Complex.I
        - ↑(2 * ∑ j, sd j * sa j * z j) := by
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hs]
  push_cast
  ring

public theorem RegProductSplit : Parisi.RegProductSplitStatement := by
  intro p C s ω a x hY z
  have h0 := hY z 0
  have ha := hY z a
  unfold Parisi.regProduct Parisi.Local.phase
  rw [h0, ha, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  exact split_exponent (V := s.U) ω (regM p s 0 x) (regM p s a x) (regSD p s)
    (fun j => sign (x.2 0 j)) (fun j => sign (x.2 a j)) z

end Parisi.Regression.Proofs
