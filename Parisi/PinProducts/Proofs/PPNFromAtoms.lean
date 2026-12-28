module
public import Parisi.PinProducts.Statements.Numerator

@[expose] public section
noncomputable section
open MeasureTheory

namespace Parisi.PinProducts.Proofs
open Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma denom_measurable (B : Finset (Torus d L))
    (H : Env d L → Spin (Torus d L) → ℝ)
    (hH : ∀ σ, Measurable (fun env => H env σ)) :
    Measurable (fun env => ∑ ρ, if PP.negatives B ρ = ∅ then Real.exp (H env ρ) else 0) := by
  refine Finset.measurable_fun_sum _ fun ρ _ => ?_
  by_cases h : PP.negatives B ρ = ∅
  · simp only [h, ite_true]
    exact Real.continuous_exp.measurable.comp (hH ρ)
  · simp only [h, ite_false]
    exact measurable_const

private lemma atom_measurable (B : Finset (Torus d L))
    (H : Env d L → Spin (Torus d L) → ℝ)
    (hH : ∀ σ, Measurable (fun env => H env σ)) (σ : Spin (Torus d L)) :
    Measurable (fun env => PP.atom B (H env) σ) := by
  unfold PP.atom
  by_cases hp : σ ∈ pinEvent B
  · simp only [hp, ite_true]
    exact (Real.continuous_exp.measurable.comp (hH σ)).div (denom_measurable B H hH)
  · simp only [hp, ite_false]
    exact measurable_const

public theorem PPNFromAtoms : Parisi.PPNFromAtomsStatement := by
  intro d L B g H hmass hH

  have hsing : ∀ σ : Spin (Torus d L), Measurable (fun env => (g env).toMeasure {σ}) := by
    intro σ
    have h1 : (fun env => (g env).toMeasure {σ}) =
        fun env => ENNReal.ofReal (PP.atom B (H env) σ) := by
      funext env
      have hfin : (g env).toMeasure {σ} ≠ ⊤ := measure_ne_top _ _
      rw [← hmass env σ]
      unfold PP.mass Measure.real
      rw [ENNReal.ofReal_toReal hfin]
    rw [h1]
    exact (atom_measurable B H hH σ).ennreal_ofReal

  have hevalE : ∀ E : Set (Spin (Torus d L)), Measurable (fun env => (g env).toMeasure E) := by
    intro E
    have h2 : (fun env => (g env).toMeasure E) =
        fun env => ∑ σ ∈ (Set.toFinite E).toFinset, (g env).toMeasure {σ} := by
      funext env
      rw [sum_measure_singleton, Set.Finite.coe_toFinset]
    rw [h2]
    exact Finset.measurable_fun_sum _ fun σ _ => hsing σ
  have hmeas : Measurable (fun env => (g env).toMeasure) :=
    Measure.measurable_of_measurable_coe _ fun E _ => hevalE E
  exact Measurable.subtype_mk hmeas

end Parisi.PinProducts.Proofs
