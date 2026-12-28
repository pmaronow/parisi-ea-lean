module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

private theorem pcMomReindex_numerator {V : Type} [Fintype V] [DecidableEq V]
    (B A : Finset V) (T : Parisi.Spin V → Parisi.Spin V) (Z Q F : Parisi.Spin V → ℝ)
    (hT : Function.Involutive T)
    (hiff : ∀ σ, Parisi.PC.Mom.negSet B (T σ) = A ↔ Parisi.PC.Mom.negSet B σ = ∅)
    (hZ : ∀ σ, Z (T σ) = Z σ + Q σ) :
    ∑ σ : Parisi.Spin V, (if Parisi.PC.Mom.negSet B σ = A then F σ * Real.exp (Z σ) else 0)
      = ∑ σ : Parisi.Spin V, (if Parisi.PC.Mom.negSet B σ = ∅ then
          F (T σ) * Real.exp (Z σ) * Real.exp (Q σ) else 0) := by
  symm
  refine Fintype.sum_bijective T hT.bijective _ _ (fun τ => ?_)
  rw [hZ τ, Real.exp_add]
  by_cases h1 : Parisi.PC.Mom.negSet B τ = ∅
  · have h2 : Parisi.PC.Mom.negSet B (T τ) = A := (hiff τ).2 h1
    simp only [h1, h2, ↓reduceIte]
    ring
  · have h2 : ¬ Parisi.PC.Mom.negSet B (T τ) = A := fun h => h1 ((hiff τ).1 h)
    simp only [h1, h2, ↓reduceIte]

public theorem PCMomReindex : Parisi.PCMomReindexStatement := by
  intro V _ _ B A T Z Q F hT hiff hZ
  have hnum := pcMomReindex_numerator B A T Z Q F hT hiff hZ
  have hR : ∑ σ : Parisi.Spin V, Parisi.PC.Mom.weight B Z σ * F (T σ) * Real.exp (Q σ)
      = (∑ σ : Parisi.Spin V, (if Parisi.PC.Mom.negSet B σ = ∅ then
          F (T σ) * Real.exp (Z σ) * Real.exp (Q σ) else 0))
        / (∑ ρ : Parisi.Spin V, if Parisi.PC.Mom.negSet B ρ = ∅ then Real.exp (Z ρ) else 0) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    unfold Parisi.PC.Mom.weight
    split_ifs <;> ring
  rw [hR, hnum]

end Parisi.PinCoefficients.Proofs
