module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

open MeasureTheory

private lemma nfPair_norm_sign (s : Bool) : ‖Parisi.sign s‖ = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma nfPair_norm_sign_mul {V : Type} (σ : Parisi.Spin V) (i j : V) :
    ‖Parisi.sign (σ i) * Parisi.sign (σ j)‖ ≤ 1 := by
  rw [norm_mul, nfPair_norm_sign, nfPair_norm_sign]
  norm_num

private lemma nfPair_eq_sum {V : Type} [Fintype V] [DecidableEq V] (G : Law (Parisi.Spin V))
    (i j : V) :
    Parisi.twoPoint G i j = ∑ σ : Parisi.Spin V,
      G.toMeasure.real {σ} * (Parisi.sign (σ i) * Parisi.sign (σ j)) := by
  have hint : Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j))
      G.toMeasure := Integrable.of_finite
  unfold Parisi.twoPoint
  rw [integral_fintype hint]
  simp only [smul_eq_mul]

private lemma nfPair_measurable_real {V : Type} [Fintype V] [DecidableEq V] (σ : Parisi.Spin V) :
    Measurable (fun G : Law (Parisi.Spin V) => G.toMeasure.real {σ}) := by
  have h : Measurable (fun G : Law (Parisi.Spin V) => G.toMeasure {σ}) :=
    (Measure.measurable_coe (measurableSet_singleton σ)).comp measurable_subtype_coe
  exact h.ennreal_toReal

private lemma nfPair_measurable {V : Type} [Fintype V] [DecidableEq V] (i j : V) :
    Measurable (fun G : Law (Parisi.Spin V) => Parisi.twoPoint G i j) := by
  have h : (fun G : Law (Parisi.Spin V) => Parisi.twoPoint G i j) =
      fun G => ∑ σ : Parisi.Spin V,
        G.toMeasure.real {σ} * (Parisi.sign (σ i) * Parisi.sign (σ j)) := by
    funext G
    exact nfPair_eq_sum G i j
  rw [h]
  exact Finset.measurable_sum _ fun σ _ => (nfPair_measurable_real σ).mul_const _

private lemma nfPair_sq_measurable {V : Type} [Fintype V] [DecidableEq V] (i j : V) :
    Measurable (fun G : Law (Parisi.Spin V) => Parisi.twoPoint G i j ^ 2) :=
  (nfPair_measurable i j).pow_const 2

private lemma nfPair_abs_le {V : Type} [Fintype V] [DecidableEq V] (G : Law (Parisi.Spin V))
    (i j : V) : ‖Parisi.twoPoint G i j‖ ≤ 1 := by
  unfold Parisi.twoPoint
  have h := norm_integral_le_of_norm_le_const (μ := G.toMeasure)
    (f := fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j)) (C := 1)
    (ae_of_all _ fun σ => nfPair_norm_sign_mul σ i j)
  simpa using h

private lemma nfPair_norm_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : Law (Parisi.Spin V))
    (i j : V) : ‖Parisi.twoPoint G i j ^ 2‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := nfPair_abs_le G i j
  rw [Real.norm_eq_abs] at h
  nlinarith [abs_nonneg (Parisi.twoPoint G i j), sq_abs (Parisi.twoPoint G i j)]

public theorem nfPairTest : Parisi.nfPairTestStatement := by
  unfold Parisi.nfPairTestStatement
  intro V _ _ i j
  have hm := nfPair_sq_measurable (V := V) i j
  refine ⟨hm, fun P => ?_⟩
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun G => nfPair_norm_sq_le G i j)

end Parisi.NearFull.Proofs
