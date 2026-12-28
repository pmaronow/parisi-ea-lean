module
public import Parisi.Profile.Statements.Addition

namespace Parisi.Profile.Proofs

open MeasureTheory

public theorem profileNestedIntegral : Parisi.profileNestedIntegralStatement := by
  unfold Parisi.profileNestedIntegralStatement
  intro H A B _ _ _ μ ν ρ _ _ _ F hF

  have hT : MeasurePreserving (MeasurableEquiv.prodAssoc : (H × A) × B ≃ᵐ H × A × B)
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) :=
    measurePreserving_prodAssoc μ ν ρ
  have hFe : Integrable (F ∘ MeasurableEquiv.prodAssoc) ((μ.prod ν).prod ρ) :=
    (hT.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding (g := F)).2 hF

  have hG : Integrable (fun p : H × A => ∫ b, F (p.1, p.2, b) ∂ρ) (μ.prod ν) :=
    hFe.integral_prod_left

  have hmain : Integrable (fun h => ∫ a, ∫ b, F (h, a, b) ∂ρ ∂ν) μ :=
    hG.integral_prod_left
  refine ⟨hmain, ?_⟩
  have hA : (∫ x, F x ∂(μ.prod (ν.prod ρ)))
      = ∫ p, ∫ b, F (p.1, p.2, b) ∂ρ ∂(μ.prod ν) := by
    rw [← hT.integral_comp' F]
    exact integral_prod (fun x => F (MeasurableEquiv.prodAssoc x)) hFe
  rw [hA]
  exact integral_prod (fun p : H × A => ∫ b, F (p.1, p.2, b) ∂ρ) hG

end Parisi.Profile.Proofs
