module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private theorem sq_integrable_of_dominated {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g G : X → ℝ} (hg : Measurable g) (hG : Integrable G μ)
    (h : ∀ y, g y ^ 2 ≤ G y) : Integrable (fun y => g y ^ 2) μ := by
  refine Integrable.mono' hG (hg.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h y

private theorem avg_sq_integrable {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (f : Fin n → X → ℝ) (hf : ∀ i, Integrable (fun y => f i y ^ 2) μ) :
    Integrable (fun y => (∑ i, f i y ^ 2) / n) μ :=
  (integrable_finsetSum Finset.univ (fun i _ => hf i)).div_const _

private theorem integral_avg_sq_le {X : Type} [MeasurableSpace X] {μ : Measure X} {K : ℝ}
    {n : ℕ} (hn : 0 < n) (f : Fin n → X → ℝ) (hf : ∀ i, Integrable (fun y => f i y ^ 2) μ)
    (hK : ∀ i, ∫ y, f i y ^ 2 ∂μ ≤ K) :
    (∫ y, (∑ i, f i y ^ 2) / n ∂μ) ≤ K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hf i), div_le_iff₀ hn']
  have hsum : ∑ i, ∫ y, f i y ^ 2 ∂μ ≤ ∑ _i : Fin n, K :=
    Finset.sum_le_sum (fun i _ => hK i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

public theorem caAvgBound : Parisi.caAvgBoundStatement := by
  intro X _ μ K n hn f g hg hf hgy
  have hf2 : ∀ i, Integrable (fun y => f i y ^ 2) μ ∧ ∫ y, f i y ^ 2 ∂μ ≤ K := fun i => hf i
  have hf' : ∀ i, Integrable (fun y => f i y ^ 2) μ := fun i => (hf2 i).1
  have hK : ∀ i, ∫ y, f i y ^ 2 ∂μ ≤ K := fun i => (hf2 i).2
  have hgy' : ∀ y, g y ^ 2 ≤ (∑ i, f i y ^ 2) / n := fun y => hgy y
  have hG : Integrable (fun y => (∑ i, f i y ^ 2) / n) μ := avg_sq_integrable f hf'
  have hsq : Integrable (fun y => g y ^ 2) μ := sq_integrable_of_dominated hg hG hgy'
  have hmono : (∫ y, g y ^ 2 ∂μ) ≤ ∫ y, (∑ i, f i y ^ 2) / n ∂μ :=
    integral_mono hsq hG hgy'
  show Integrable (fun y => g y ^ 2) μ ∧ (∫ y, g y ^ 2 ∂μ) ≤ K
  exact ⟨hsq, hmono.trans (integral_avg_sq_le hn f hf' hK)⟩

end Parisi.CavityApproximation.Proofs
