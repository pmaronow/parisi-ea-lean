module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open MeasureTheory

private lemma integrable_replicas_of_bound {X : Type} [MeasurableSpace X]
    (G : Parisi.Law X) {F : (ℕ → X) → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ σ, |F σ| ≤ C) :
    Integrable F (Parisi.replicas G).toMeasure := by
  refine (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact hb σ

private lemma measurable_replicas_integral {X : Type} [MeasurableSpace X]
    (hR : Measurable (Parisi.replicas (X := X))) {F : (ℕ → X) → ℝ} (hF : Measurable F)
    {C : ℝ} (hb : ∀ σ, |F σ| ≤ C) :
    Measurable fun G : Parisi.Law X => ∫ σ, F σ ∂(Parisi.replicas G).toMeasure := by
  have hμ : Measurable fun G : Parisi.Law X => (Parisi.replicas G).toMeasure :=
    measurable_subtype_coe.comp hR
  have hpos : Measurable fun μ : Measure (ℕ → X) => ∫⁻ σ, ENNReal.ofReal (F σ) ∂μ :=
    Measure.measurable_lintegral hF.ennreal_ofReal
  have hneg : Measurable fun μ : Measure (ℕ → X) => ∫⁻ σ, ENNReal.ofReal (-F σ) ∂μ :=
    Measure.measurable_lintegral hF.neg.ennreal_ofReal
  have heq : (fun G : Parisi.Law X => ∫ σ, F σ ∂(Parisi.replicas G).toMeasure) =
      fun G : Parisi.Law X =>
        ENNReal.toReal (∫⁻ σ, ENNReal.ofReal (F σ) ∂(Parisi.replicas G).toMeasure) -
        ENNReal.toReal (∫⁻ σ, ENNReal.ofReal (-F σ) ∂(Parisi.replicas G).toMeasure) := by
    funext G
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_replicas_of_bound G hF hb)
  rw [heq]
  exact ((hpos.comp hμ).ennreal_toReal).sub ((hneg.comp hμ).ennreal_toReal)

public theorem AKEvalBound : Parisi.AKEvalBoundStatement := by
  unfold Parisi.AKEvalBoundStatement
  intro hR d L F C hF hb
  unfold Parisi.Contracts.ReplicasStatement at hR
  obtain ⟨hA, -⟩ := hR
  have hmeas : Measurable (Parisi.replicas (X := Parisi.Spin (Parisi.Torus d L))) :=
    (hA (X := Parisi.Spin (Parisi.Torus d L))).1
  refine ⟨?_, fun G => ⟨integrable_replicas_of_bound G hF hb, ?_⟩⟩
  · exact measurable_replicas_integral hmeas hF hb
  · calc |Parisi.akEval F G|
        = ‖∫ σ, F σ ∂(Parisi.replicas G).toMeasure‖ := (Real.norm_eq_abs _).symm
      _ ≤ C * (Parisi.replicas G).toMeasure.real Set.univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun σ => by
            rw [Real.norm_eq_abs]
            exact hb σ)
      _ = C := by simp

end Parisi.AuxKernel.Proofs
