-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.LogSobolev

@[expose] public section

open MeasureTheory

namespace FormalizeSampling.LogSobolevPi

open FormalizeSampling.LogSobolev

variable {d : ℕ}

noncomputable def gradSq (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ g x (Pi.single i 1)) ^ 2

theorem measurable_gradSq (g : (Fin d → ℝ) → ℝ) : Measurable (gradSq g) := by
  unfold gradSq
  exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ g _).pow_const 2

def LSIClassPi (g : (Fin d → ℝ) → ℝ) : Prop :=
  Differentiable ℝ g ∧ (∃ M, ∀ x, |g x| ≤ M) ∧ (∃ K, ∀ x, gradSq g x ≤ K) ∧
    ∃ c > 0, ∀ x, c ≤ g x

def FunctionalLSIPi (μ : Measure (Fin d → ℝ)) (C : ℝ) : Prop :=
  ∀ g, LSIClassPi g → ent μ (fun x => g x ^ 2) ≤ 2 * C * ∫ x, gradSq g x ∂μ

theorem gradSq_nonneg (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : 0 ≤ gradSq g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end FormalizeSampling.LogSobolevPi
