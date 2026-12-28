module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

private theorem smComplement_core {J : Type} [Fintype J] (A : Finset J) (f b : J → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ k, 0 ≤ b k) (hsum : ∑ k, b k = 1)
    (hf : ∀ k, k ∉ A → f k ≤ C * b k) :
    ∑ k, f k ≤ C + ∑ k ∈ A, f k := by
  classical
  rw [← Finset.sum_add_sum_compl A f]
  have h1 : ∑ k ∈ Aᶜ, f k ≤ ∑ k ∈ Aᶜ, C * b k :=
    Finset.sum_le_sum (fun k hk => hf k (Finset.mem_compl.mp hk))
  have h2 : ∑ k ∈ Aᶜ, b k ≤ ∑ k, b k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hb k)
  have h3 : ∑ k ∈ Aᶜ, C * b k = C * ∑ k ∈ Aᶜ, b k := (Finset.mul_sum _ _ _).symm
  have h4 : C * ∑ k ∈ Aᶜ, b k ≤ C := by
    have h5 := mul_le_mul_of_nonneg_left h2 hC
    rwa [hsum, mul_one] at h5
  linarith

public theorem SmComplement : Parisi.SmComplementStatement := by
  intro J _ A f b C hC hb hsum hf
  exact smComplement_core A f b C hC hb hsum hf

end Parisi.SpectralMoments.Proofs
