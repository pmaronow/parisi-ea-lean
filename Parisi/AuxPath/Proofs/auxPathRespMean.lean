module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma abs_sign_bool (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma abs_sign_mul_le_one {V : Type} (x y : V) (σ : Parisi.Spin V) :
    |Parisi.sign (σ x) * Parisi.sign (σ y)| ≤ 1 := by
  rw [abs_mul, abs_sign_bool, abs_sign_bool, one_mul]

private lemma integrable_sign_mul {V : Type} [Fintype V] [DecidableEq V] (x y : V)
    (G : Parisi.Law (Parisi.Spin V)) :
    Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ x) * Parisi.sign (σ y)) G.toMeasure :=
  Integrable.of_finite

private lemma pairMean_eq_sum {V : Type} [Fintype V] [DecidableEq V] (x y : V)
    (G : Parisi.Law (Parisi.Spin V)) :
    Parisi.AuxPath.pairMean x y G =
      ∑ σ : Parisi.Spin V, G.toMeasure.real {σ} * (Parisi.sign (σ x) * Parisi.sign (σ y)) := by
  unfold Parisi.AuxPath.pairMean
  rw [integral_fintype (integrable_sign_mul x y G)]
  simp [smul_eq_mul]

private lemma measurable_atom {V : Type} [Fintype V] [DecidableEq V] (σ : Parisi.Spin V) :
    Measurable fun G : Parisi.Law (Parisi.Spin V) => G.toMeasure.real {σ} := by
  have h1 : Measurable fun G : Parisi.Law (Parisi.Spin V) => G.toMeasure {σ} :=
    (Measure.measurable_coe (measurableSet_singleton σ)).comp measurable_subtype_coe
  exact h1.ennreal_toReal

private lemma measurable_pairMean {V : Type} [Fintype V] [DecidableEq V] (x y : V) :
    Measurable (Parisi.AuxPath.pairMean x y) := by
  have hfun : Parisi.AuxPath.pairMean x y =
      fun G : Parisi.Law (Parisi.Spin V) =>
        ∑ σ : Parisi.Spin V, G.toMeasure.real {σ} * (Parisi.sign (σ x) * Parisi.sign (σ y)) :=
    funext (pairMean_eq_sum x y)
  rw [hfun]
  exact Finset.measurable_sum _ fun σ _ => (measurable_atom σ).mul_const _

private lemma abs_pairMean_le_one {V : Type} (x y : V) (G : Parisi.Law (Parisi.Spin V)) :
    |Parisi.AuxPath.pairMean x y G| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := G.toMeasure)
    (f := fun σ : Parisi.Spin V => Parisi.sign (σ x) * Parisi.sign (σ y)) (C := 1)
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact abs_sign_mul_le_one x y σ)
  simpa [Parisi.AuxPath.pairMean, Real.norm_eq_abs] using h

public theorem auxPathRespMean : Parisi.auxPathRespMeanStatement := by
  unfold Parisi.auxPathRespMeanStatement
  intro V _ _ x y
  refine ⟨measurable_pairMean x y, fun G => ⟨integrable_sign_mul x y G, abs_pairMean_le_one x y G⟩⟩

end Parisi.AuxPath.Proofs
