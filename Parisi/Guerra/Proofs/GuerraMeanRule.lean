module
public import Parisi.Guerra.Statements.Trials

namespace Parisi.Guerra.Proofs

open MeasureTheory

private lemma guerra_mean_integrable {V : Type} [Fintype V] [Nonempty V]
    (μ : Measure (V → ℝ)) (F : V → (V → ℝ) → ℝ) (hF : ∀ i, Integrable (F i) μ) :
    Integrable (fun h => Parisi.mean (fun i => F i h)) μ := by
  have hs : Integrable (fun h => ∑ i, F i h) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hF i)
  simp only [Parisi.mean]
  exact hs.div_const _

private lemma guerra_mean_integral {V : Type} [Fintype V] [Nonempty V]
    (μ : Measure (V → ℝ)) (F : V → (V → ℝ) → ℝ) (m : ℝ)
    (hF : ∀ i, Integrable (F i) μ ∧ (∫ h, F i h ∂μ) = m) :
    (∫ h, Parisi.mean (fun i => F i h) ∂μ) = m := by
  have hint : ∀ i, Integrable (F i) μ := fun i => (hF i).1
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i, ∫ h, F i h ∂μ = (Fintype.card V : ℝ) * m := by
    rw [Finset.sum_congr rfl (fun i _ => (hF i).2), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  simp only [Parisi.mean]
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hint i), hsum,
    mul_div_cancel_left₀ m hn]

public theorem GuerraMeanRule : Parisi.GuerraMeanRuleStatement := by
  intro p V _ _ F m c hF
  have hint : ∀ i, Integrable (F i) (Parisi.guerraFields p V) := fun i => (hF i).1
  have h1 := guerra_mean_integrable (Parisi.guerraFields p V) F hint
  have h2 : (∫ h, Parisi.mean (fun i => F i h) ∂Parisi.guerraFields p V) = m :=
    guerra_mean_integral (Parisi.guerraFields p V) F m hF
  refine ⟨h1.sub (integrable_const c), ?_⟩
  refine (integral_sub h1 (integrable_const c)).trans ?_
  simp only [h2, integral_const, probReal_univ, one_smul]

end Parisi.Guerra.Proofs
