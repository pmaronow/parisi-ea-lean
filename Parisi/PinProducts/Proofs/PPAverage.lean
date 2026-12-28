module
public import Parisi.PinProducts.Statements.Observables

namespace Parisi.PinProducts.Proofs

open MeasureTheory
open Spatial

section

variable {d : Dim} {L : Side}

theorem measurable_mass_of_law (σ : Spin (Torus d L)) :
    Measurable (fun g : Law (Spin (Torus d L)) => PP.mass g σ) := by
  have h1 : Measurable (fun g : Law (Spin (Torus d L)) => g.toMeasure) :=
    measurable_subtype_coe
  have h2 : Measurable (fun μ : Measure (Spin (Torus d L)) => μ {σ}) :=
    Measure.measurable_coe (measurableSet_singleton σ)
  exact (h2.comp h1).ennreal_toReal

theorem measurable_avg_of_law (T : Finset (Torus d L)) :
    Measurable (fun g : Law (Spin (Torus d L)) => PP.avg g T) := by
  unfold PP.avg
  exact Finset.measurable_sum _ fun σ _ => (measurable_mass_of_law σ).mul_const _

theorem avg_eq_integral_of_character (T : Finset (Torus d L))
    (g : Law (Spin (Torus d L))) :
    (∫ σ, character T σ ∂g.toMeasure) = PP.avg g T := by
  rw [integral_fintype (Integrable.of_finite)]
  unfold PP.avg PP.mass
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, mul_comm]

theorem abs_avg_le_one_of_character (T : Finset (Torus d L))
    (h : ∀ σ, |character T σ| = 1) (g : Law (Spin (Torus d L))) :
    |PP.avg g T| ≤ 1 := by
  rw [← avg_eq_integral_of_character T g, ← Real.norm_eq_abs]
  have hb : ∀ᵐ σ ∂g.toMeasure, ‖character T σ‖ ≤ 1 :=
    ae_of_all _ fun σ => by rw [Real.norm_eq_abs, h σ]
  have := norm_integral_le_of_norm_le_const hb
  simpa using this

end

public theorem PPAverage : Parisi.PPAverageStatement := by
  intro d L T h
  refine ⟨measurable_avg_of_law T, fun g => ⟨abs_avg_le_one_of_character T h g, ?_⟩⟩
  exact avg_eq_integral_of_character T g

end Parisi.PinProducts.Proofs
