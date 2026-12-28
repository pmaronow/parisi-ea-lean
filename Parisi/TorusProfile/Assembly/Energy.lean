module
public import Parisi.TorusProfile.Statements.Energy
public import Parisi.Core.Interface

public section
open MeasureTheory
namespace Parisi
open Contracts

theorem tpSumBonds_of_terms (step : tpStepTermStatement) : tpSumBondsStatement := by
  intro p d L b hb z σ
  refine Fintype.sum_of_injective b hb.injective _ _ ?_
    (fun q => step p d L b hb.oriented q (hb.entry q) z σ)
  intro e he
  simp only [tpEdgeTerm, amplitudes, Sum.elim_inr, hb.outside e he, mul_zero,
    Real.sqrt_zero, zero_mul]

theorem tpEnergy_of_sums (splitEnergy : tpSplitEnergyStatement)
    (bonds : tpSumBondsStatement) (groupEnergy : tpGroupEnergyStatement) :
    tpEnergyStatement := by
  intro p d L b hb z σ
  rw [splitEnergy, groupEnergy, bonds p d L b hb z σ]

theorem tpRealization_of_energy (spin : SpinKernelStatement) (eqn : tpEnergyStatement) :
    tpRealizationStatement := by
  intro p d L b hb
  refine ⟨(spin.2.2.1 _ p (torusK d L)).1, (spin.2.2.2 p d L).1, ?_⟩
  funext z
  exact congrArg boltzmann (funext (eqn p d L b hb z))

theorem tpEnsemble_of_coupling (bonds : tpBondsStatement) (law : tpDisorderStatement)
    (realization : tpRealizationStatement) : tpEnsembleStatement := by
  intro p d L
  obtain ⟨b, hb, _⟩ := bonds d L
  have transport := law p d L b hb.injective
  obtain ⟨_, hg, eqn⟩ := realization p d L b hb
  apply ProbabilityMeasure.toMeasure_injective
  change (iid (Features (Torus d L))).toMeasure.map (profileKernel p (torusK d L)).realized =
    (disorder p d (Torus d L)).toMeasure.map (gibbs p)
  rw [eqn, ← Measure.map_map hg transport.measurable, transport.map_eq]

end Parisi
