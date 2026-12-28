module
public import Parisi.Concentration.Statements.Density

namespace Parisi.Concentration.Proofs

open MeasureTheory Set
open scoped ENNReal
open Parisi.Local

private theorem concChange_symm_comp {I J : Type} (e : I ≃ J) (x : I → ℝ) :
    concChange e.symm (concChange e x) = x := by
  funext i
  simp [concChange]

private theorem densityOn_map_concChange {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (hR : MeasurePreserving (concChange e) volume volume)
    (hT : Measurable (concChange e.symm))
    (P : Law (I → ℝ)) (U : (I → ℝ) → ℝ) (hU : Continuous U) (hP : densityOn P univ U) :
    densityOn (P.map (concChange e)) univ (U ∘ concChange e.symm) := by
  unfold densityOn at hP ⊢
  obtain ⟨Z, hZ, hPZ⟩ := hP
  refine ⟨Z, hZ, ?_⟩
  have hUT : Measurable (U ∘ concChange e.symm) := hU.measurable.comp hT
  have hg : Measurable fun y : J → ℝ =>
      ENNReal.ofReal (Real.exp (-(U ∘ concChange e.symm) y) / Z) :=
    ((Real.continuous_exp.measurable.comp hUT.neg).div_const Z).ennreal_ofReal
  have hpt : (fun x : I → ℝ => ENNReal.ofReal (Real.exp (-U x) / Z)) =
      (fun y : J → ℝ => ENNReal.ofReal (Real.exp (-(U ∘ concChange e.symm) y) / Z)) ∘
        concChange e := by
    funext x
    simp only [Function.comp_apply, concChange_symm_comp]
  rw [ProbabilityMeasure.toMeasure_map, hPZ, Measure.restrict_univ, Measure.restrict_univ]
  ext B hB
  rw [Measure.map_apply hR.measurable hB, withDensity_apply _ (hR.measurable hB),
    withDensity_apply _ hB, hpt]
  exact hR.setLIntegral_comp_preimage hB hg

public theorem ConcDensity : Parisi.ConcDensityStatement := by
  intro I J _ _ e hR hT P U hU hP
  exact densityOn_map_concChange e hR hT P U hU hP

end Parisi.Concentration.Proofs
