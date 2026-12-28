module
public import Parisi.NearFull.Statements.Increment

namespace Parisi.NearFull.Proofs

open Parisi Parisi.Local MeasureTheory ProbabilityTheory

public theorem nfAverageField : Parisi.nfAverageFieldStatement := by
  intro p V _ _ _ K hI
  have hsum : Integrable (fun h => ∑ i, siteI p K i h) (gaussianReal 0 p.γ.toNNReal) :=
    integrable_finsetSum Finset.univ (fun i _ => hI i)
  have hbar : Integrable (barI p K) (gaussianReal 0 p.γ.toNNReal) :=
    hsum.div_const (Fintype.card V : ℝ)
  refine ⟨hbar, ?_⟩
  unfold atField
  calc ∫ h, barI p K h ∂(gaussianReal 0 p.γ.toNNReal)
      = ∫ h, (∑ i, siteI p K i h) / (Fintype.card V : ℝ) ∂(gaussianReal 0 p.γ.toNNReal) := rfl
    _ = (∫ h, ∑ i, siteI p K i h ∂(gaussianReal 0 p.γ.toNNReal)) / (Fintype.card V : ℝ) :=
        integral_div (Fintype.card V : ℝ) (fun h => ∑ i, siteI p K i h)
    _ = (∑ i, ∫ h, siteI p K i h ∂(gaussianReal 0 p.γ.toNNReal)) / (Fintype.card V : ℝ) := by
        rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
    _ = mean (fun i => ∫ h, siteI p K i h ∂(gaussianReal 0 p.γ.toNNReal)) := rfl

end Parisi.NearFull.Proofs
