module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open scoped Classical
open Parisi Parisi.PC

private lemma expPart_eq_prod_pow {d : Dim} {L : Side} (B : Finset (Torus d L))
    (s : B → ℝ) (A : Finset (Torus d L)) :
    expPart B s A = ∏ x : B, s x ^ (if x.val ∈ A then 1 else 0) := by
  unfold expPart
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases h : x.val ∈ A <;> simp [h]

private lemma expIdx_site {d : Dim} {L : Side} {B : Finset (Torus d L)} {j : ℕ}
    (s : B → ℝ) (A : Finset (Torus d L)) (D : ExpList B j) (x : B) :
    s x ^ ((if x.val ∈ A then 1 else 0) + ∑ l, if x.val ∈ (D l).val then 1 else 0)
      = s x ^ (if x.val ∈ A then 1 else 0) *
          ∏ l, s x ^ (if x.val ∈ (D l).val then 1 else 0) := by
  rw [pow_add, Finset.prod_pow_eq_pow_sum]

private lemma expIdx_prod {d : Dim} {L : Side} (B : Finset (Torus d L)) {j : ℕ}
    (s : B → ℝ) (A : Finset (Torus d L)) (D : ExpList B j) :
    mono (expIdx B A D) s = expPart B s A * ∏ l, expPart B s (D l).val := by
  simp only [expPart_eq_prod_pow]
  simp only [mono, expIdx, expIdx_site]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

public theorem PCExpProduct : Parisi.PCExpProductStatement := by
  intro d L B s j A D
  exact expIdx_prod B s A D

end Parisi.PinCoefficients.Proofs
