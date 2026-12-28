module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private lemma sq_integral_le_integral_of_sq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ x, f x ^ 2 = g x) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, g x ∂μ := by
  set B := ∫ x, f x ∂μ with hB
  have hexp : (fun x => (f x - B) ^ 2) = fun x => (g x - (2 * B) * f x) + B ^ 2 := by
    funext x
    rw [← hfg x]
    ring
  have hnonneg : 0 ≤ ∫ x, (f x - B) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hI1 : Integrable (fun x => g x - (2 * B) * f x) μ := hg.sub (hf.const_mul (2 * B))
  have hI2 : Integrable (fun _ : Ω => B ^ 2) μ := integrable_const _
  have hint : ∫ x, (f x - B) ^ 2 ∂μ = (∫ x, g x ∂μ) - (2 * B) * B + B ^ 2 := by
    rw [hexp, integral_add hI1 hI2, integral_sub hg (hf.const_mul (2 * B)),
      integral_const_mul, integral_const, ← hB]
    simp
  rw [hint] at hnonneg
  nlinarith [hnonneg]

private lemma exp_tilt_sq {r : ℕ} (d : Fin r → ℝ) (y : Fin r → ℝ) :
    Real.exp (Parisi.FiniteRecursion.tilt d (-1) y) ^ 2 =
      Real.exp (Parisi.FiniteRecursion.tilt d (-2) y) := by
  rw [sq, ← Real.exp_add]
  congr 1
  simp only [Parisi.FiniteRecursion.tilt]
  ring

public theorem SecondMoment : Parisi.FiniteRecursion.SecondMomentStatement := by
  intro r d wz h1 h2
  obtain ⟨hf, -⟩ := h1
  obtain ⟨hg, -⟩ := h2
  have key := sq_integral_le_integral_of_sq wz.1.toMeasure
    (fun α => Real.exp (Parisi.FiniteRecursion.tilt d (-1) (Parisi.Cascade.pathMarks α wz.2)))
    (fun α => Real.exp (Parisi.FiniteRecursion.tilt d (-2) (Parisi.Cascade.pathMarks α wz.2)))
    hf hg (fun α => exp_tilt_sq d (Parisi.Cascade.pathMarks α wz.2))
  exact key

end Parisi.FiniteRecursion.Proofs
