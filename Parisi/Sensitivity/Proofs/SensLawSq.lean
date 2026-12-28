module
public import Parisi.Sensitivity.Statements.Energy

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi.Sensitivity.Proofs

private lemma sign_mul_sign_abs_le (x y : Bool) :
    |Parisi.sign x * Parisi.sign y| ≤ 1 := by
  cases x <;> cases y <;> simp [Parisi.sign]

private lemma feature_abs_le_one {V : Type} (σ : Parisi.Spin V) (j : Parisi.Features V) :
    |Parisi.feature σ j| ≤ 1 := by
  rcases j with i | e
  · show |Parisi.sign (σ i)| ≤ 1
    cases σ i <;> simp [Parisi.sign]
  · show |Parisi.edgeSign σ e| ≤ 1
    unfold Parisi.edgeSign
    have key : ∀ s : Sym2 V,
        |Sym2.lift ⟨fun i k => Parisi.sign (σ i) * Parisi.sign (σ k),
          fun _ _ => mul_comm _ _⟩ s| ≤ 1 := by
      intro s
      refine Sym2.ind (fun x y => ?_) s
      exact sign_mul_sign_abs_le (σ x) (σ y)
    exact key e.val

private lemma abs_integral_feature_le {V : Type} (j : Parisi.Features V)
    (G : Parisi.Law (Parisi.Spin V)) :
    |∫ σ, Parisi.feature σ j ∂G.toMeasure| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := G.toMeasure)
    (f := fun σ => Parisi.feature σ j) (C := 1)
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact feature_abs_le_one σ j)
  simpa [Real.norm_eq_abs] using h

private lemma sensLawSq_le_one {V : Type} (j : Parisi.Features V)
    (G : Parisi.Law (Parisi.Spin V)) :
    Parisi.sensLawSq j G ≤ 1 := by
  unfold Parisi.sensLawSq
  have h := abs_integral_feature_le j G
  have hsq := sq_abs (∫ σ, Parisi.feature σ j ∂G.toMeasure)
  nlinarith [abs_nonneg (∫ σ, Parisi.feature σ j ∂G.toMeasure)]

private lemma sensLawSq_nonneg {V : Type} (j : Parisi.Features V)
    (G : Parisi.Law (Parisi.Spin V)) :
    0 ≤ Parisi.sensLawSq j G := by
  unfold Parisi.sensLawSq
  positivity

private lemma measurable_real_singleton {V : Type} [Fintype V] [DecidableEq V]
    (σ : Parisi.Spin V) :
    Measurable fun G : Parisi.Law (Parisi.Spin V) => G.toMeasure.real {σ} := by
  have hm : Measurable fun G : Parisi.Law (Parisi.Spin V) => G.toMeasure {σ} :=
    (Measure.measurable_coe (measurableSet_singleton σ)).comp measurable_subtype_coe
  exact hm.ennreal_toReal

private lemma integral_feature_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    (j : Parisi.Features V) (G : Parisi.Law (Parisi.Spin V)) :
    (∫ σ, Parisi.feature σ j ∂G.toMeasure) =
      ∑ σ, G.toMeasure.real {σ} * Parisi.feature σ j := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

private lemma measurable_sensLawSq {V : Type} [Fintype V] [DecidableEq V]
    (j : Parisi.Features V) :
    Measurable (Parisi.sensLawSq j) := by
  have hsum : Measurable fun G : Parisi.Law (Parisi.Spin V) =>
      ∑ σ, G.toMeasure.real {σ} * Parisi.feature σ j :=
    Finset.measurable_fun_sum Finset.univ fun σ _ =>
      (measurable_real_singleton σ).mul_const _
  have heq : Parisi.sensLawSq j = fun G : Parisi.Law (Parisi.Spin V) =>
      (∑ σ, G.toMeasure.real {σ} * Parisi.feature σ j) ^ 2 := by
    funext G
    unfold Parisi.sensLawSq
    rw [integral_feature_eq_sum]
  rw [heq]
  exact hsum.pow_const 2

public theorem SensLawSq : Parisi.SensLawSqStatement := by
  intro _hSigns V _ _ j
  refine ⟨measurable_sensLawSq j, fun P => ?_⟩
  refine Integrable.of_bound (measurable_sensLawSq j).aestronglyMeasurable 1
    (ae_of_all _ fun G => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sensLawSq_nonneg j G)]
  exact sensLawSq_le_one j G

end Parisi.Sensitivity.Proofs
