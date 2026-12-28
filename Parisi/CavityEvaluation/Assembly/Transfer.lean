module
public import Parisi.CavityEvaluation.Statements.Transfer
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

theorem ceTransfer_of_bind (hb : ceBindStatement) : ceTransferStatement := by
  intro X Z Y _ _ _ μ ρ k l hk hl he f hf hpos hi ho
  obtain ⟨h₁, e₁⟩ := hb X Y μ k hk f hf hpos
  obtain ⟨h₂, e₂⟩ := hb Z Y ρ l hl f hf hpos
  have hμ := h₁.mpr ⟨hi, ho⟩
  have hρ : Integrable f (ρ.bind l) := he ▸ hμ
  exact ⟨(h₂.mp hρ).1, (h₂.mp hρ).2,
    (e₂ hρ).symm.trans ((congrArg (fun m => ∫ y, f y ∂m) he.symm).trans (e₁ hμ))⟩

theorem ceMeanMeasurable_of_kernel : ceMeanMeasurableStatement := by
  intro X Y _ _ k hk f hf
  let K : Kernel X Y := ⟨k, hk⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem ceProjection_of_map : ceProjectionStatement := by
  intro X _ μ ν e he f hf
  refine ⟨he.integrable_comp hf.aestronglyMeasurable, ?_⟩
  rw [← he.map_eq, integral_map he.measurable.aemeasurable hf.aestronglyMeasurable]

end Parisi
