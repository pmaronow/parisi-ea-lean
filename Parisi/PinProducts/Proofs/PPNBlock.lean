module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.Spatial
open scoped Classical

public theorem PPNBlock : Parisi.PPNBlockStatement := by
  intro p i d L B A env h1 h2 h3

  have hnum : numerator p i B (fun _ => 1) env A =
      (∑ σ, if PP.negatives B σ = A then Real.exp (PP.zeroH p i B env σ) else 0) /
        (∑ σ, if PP.negatives B σ = ∅ then Real.exp (PP.zeroH p i B env σ) else 0) := by
    change (∑ σ, if PP.negatives B σ = A then 1 * Real.exp (PP.zeroH p i B env σ) else 0) /
        (∑ σ, if PP.negatives B σ = ∅ then Real.exp (PP.zeroH p i B env σ) else 0) =
      (∑ σ, if PP.negatives B σ = A then Real.exp (PP.zeroH p i B env σ) else 0) /
        (∑ σ, if PP.negatives B σ = ∅ then Real.exp (PP.zeroH p i B env σ) else 0)
    simp only [one_mul]

  have hsum : (∑ σ, if PP.negatives B σ = A then Real.exp (PP.zeroH p i B env σ) else 0) =
      (∑ σ, if σ ∈ pinEvent B then
        Real.exp (PP.zeroH p i B env σ) * PP.tilt p d (PP.delta B A σ) env.1 else 0) := by
    refine (h2 (fun σ => Real.exp (PP.zeroH p i B env σ))).trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ ∈ pinEvent B
    · simp only [hσ, ↓reduceIte]
      exact h3 σ hσ
    · simp [hσ]
  rw [hnum, hsum, Finset.sum_div]
  simp only [h1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold PP.atom
  by_cases hσ : σ ∈ pinEvent B
  · simp only [hσ, ↓reduceIte]
    rw [div_mul_eq_mul_div₀]
  · simp [hσ]

end Parisi.PinProducts.Proofs
