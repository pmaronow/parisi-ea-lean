module
public import Parisi.Gauge.Statements.Sampling

set_option maxHeartbeats 400000

namespace Parisi.Gauge.Proofs

open MeasureTheory Parisi Parisi.Local

private lemma norm_le_one_of_unit {x : ℝ} (h : 0 < x ∧ x ≤ 1) : ‖x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos h.1]
  exact h.2

private lemma integrable_mul_weight {V : Type} [Fintype V] [DecidableEq V]
    {μ : Measure (Noise V)} {c h : Noise V → ℝ}
    (hc : Continuous c) (hb : ∀ z, ‖c z‖ ≤ 1) (hh : Integrable h μ) :
    Integrable (fun z => c z * h z) μ :=
  hh.bdd_mul (c := 1) hc.aestronglyMeasurable (ae_of_all _ hb)

private lemma integrable_comp_noise {V : Type} [Fintype V] [DecidableEq V]
    {μ : Measure (Noise V)} {f : Noise V → ℝ} (σ : Spin V)
    (hσ : MeasurePreserving (gaugeNoise σ) μ μ) (hf : Integrable f μ) :
    Integrable (fun z => f (gaugeNoise σ z)) μ :=
  hσ.integrable_comp_of_integrable hf

public theorem GaugeSampleBounds : Parisi.GaugeSampleBoundsStatement := by
  intro V _ _ a hreg hpres t f hf
  obtain ⟨-, hcont, hbnd, -⟩ := hreg
  have hint : ∀ σ : Spin V,
      Integrable (fun z => f (gaugeNoise σ z)) (iid (Features V)).toMeasure :=
    fun σ => integrable_comp_noise σ (hpres σ) hf
  unfold gaugeSampleIntegrable
  refine ⟨?_, ?_⟩
  · cases t with
    | none =>
      show Integrable
        (fun z => ∑ σ, spinWeight a z σ * f (gaugeNoise σ z)) (iid (Features V)).toMeasure
      exact integrable_finsetSum Finset.univ fun σ _ =>
        integrable_mul_weight (hcont σ) (fun z => norm_le_one_of_unit (hbnd z σ)) (hint σ)
    | some τ =>
      show Integrable
        (fun z => ∑ σ, spinWeight a z σ * spinWeight a z (spinProduct σ τ) *
          f (gaugeNoise σ z)) (iid (Features V)).toMeasure
      refine integrable_finsetSum Finset.univ fun σ _ => ?_
      have key : Integrable
          (fun z => spinWeight a z σ * (spinWeight a z (spinProduct σ τ) * f (gaugeNoise σ z)))
          (iid (Features V)).toMeasure :=
        integrable_mul_weight (hcont σ) (fun z => norm_le_one_of_unit (hbnd z σ))
          (integrable_mul_weight (hcont (spinProduct σ τ))
            (fun z => norm_le_one_of_unit (hbnd z (spinProduct σ τ))) (hint σ))
      exact key.congr (ae_of_all _ fun z => (mul_assoc _ _ _).symm)
  · cases t with
    | none =>
      exact integrable_mul_weight (hcont (allPlus V))
        (fun z => norm_le_one_of_unit (hbnd z (allPlus V))) hf
    | some τ =>
      have key : Integrable
          (fun z => spinWeight a z (allPlus V) * (spinWeight a z τ * f z))
          (iid (Features V)).toMeasure :=
        integrable_mul_weight (hcont (allPlus V))
          (fun z => norm_le_one_of_unit (hbnd z (allPlus V)))
          (integrable_mul_weight (hcont τ) (fun z => norm_le_one_of_unit (hbnd z τ)) hf)
      exact key.congr (ae_of_all _ fun z => (mul_assoc _ _ _).symm)

end Parisi.Gauge.Proofs
