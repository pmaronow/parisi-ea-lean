module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open Parisi

private lemma avgNest {a b : ℕ} (X : Fin a → ℝ) (Y : Fin b → ℝ) :
    caAvg (fun i => caAvg (fun l => X i * Y l)) = caAvg X * caAvg Y := by
  have h1 : ∀ i, caAvg (fun l => X i * Y l) = X i * caAvg Y := by
    intro i
    unfold caAvg
    simp only [← Finset.mul_sum, mul_div_assoc]
  have h2 : caAvg (fun i => caAvg (fun l => X i * Y l)) = caAvg (fun i => X i * caAvg Y) := by
    simp only [h1]
  rw [h2]
  unfold caAvg
  simp only [← Finset.sum_mul]
  rw [mul_div_right_comm]

public theorem caProductAvg : Parisi.caProductAvgStatement := by
  intro m j k hj hk h y
  have hL : caHead hj h y * caHead hk h y =
      caAvg (fun i : Fin j => caU h (y (Fin.castLE hj i))) *
        caAvg (fun l : Fin k => caU h (y (Fin.castLE hk l))) := rfl
  rw [hL]
  exact (avgNest (fun i : Fin j => caU h (y (Fin.castLE hj i)))
    (fun l : Fin k => caU h (y (Fin.castLE hk l)))).symm

end Parisi.CavityApproximation.Proofs
