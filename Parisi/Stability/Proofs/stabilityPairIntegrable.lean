module
public import Parisi.Stability.Statements.Moment

namespace Parisi.Stability.Proofs

open MeasureTheory ProbabilityTheory Filter Set Parisi

private lemma integrable_of_bounded_prob {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

private lemma measurable_pair_weighted {V : Type} [Fintype V] (w : V → ℝ) :
    Measurable (fun σ : ℕ → Spin V => weighted w σ 0 1) := by
  unfold weighted u
  refine Finset.measurable_sum _ fun x _ => Measurable.const_mul ?_ _
  have h0 : Measurable (fun σ : ℕ → Spin V => σ 0 x) :=
    (measurable_pi_apply x).comp (measurable_pi_apply 0)
  have h1 : Measurable (fun σ : ℕ → Spin V => σ 1 x) :=
    (measurable_pi_apply x).comp (measurable_pi_apply 1)
  exact ((measurable_of_finite Parisi.sign).comp h0).mul
    ((measurable_of_finite Parisi.sign).comp h1)

public theorem stabilityPairIntegrable : Parisi.stabilityPairIntegrableStatement := by
  unfold Parisi.stabilityPairIntegrableStatement
  intro V _ _ P w C hC hmeas
  have hinner : ∀ G : Law (Spin V),
      Integrable (fun σ => weighted w σ 0 1) (replicas G).toMeasure := fun G =>
    integrable_of_bounded_prob _ (measurable_pair_weighted w) C.val hC
  refine ⟨hinner, ?_⟩
  refine Integrable.mono' (integrable_const C.val) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun G => ?_)
  show ‖∫ σ, weighted w σ 0 1 ∂(replicas G).toMeasure‖ ≤ C.val
  have hb := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure)
    (f := fun σ => weighted w σ 0 1) (C := C.val)
    (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hC σ)
  rw [probReal_univ, mul_one] at hb
  exact hb

end Parisi.Stability.Proofs
