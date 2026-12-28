module
public import Parisi.Lower.Statements.Field

namespace Parisi.Lower.Proofs

open MeasureTheory ProbabilityTheory Filter Topology Parisi.Local

public theorem LowerDominated : Parisi.LowerDominatedStatement := by
  intro p C F f hg hF hlim

  have hmeas : ∀ n, AEStronglyMeasurable (F n) (gaussianReal 0 p.γ.toNNReal) :=
    fun n => (hF n).1.continuous.aestronglyMeasurable

  have hbound : ∀ n, ∀ᵐ h ∂(gaussianReal 0 p.γ.toNNReal),
      ‖F n h‖ ≤ Parisi.lowerEnvelope p C.val h :=
    fun n => ae_of_all _ (hF n).2

  have hint : ∀ n, Integrable (F n) (gaussianReal 0 p.γ.toNNReal) :=
    fun n => hg.mono' (hmeas n) (hbound n)

  have hlim' : ∀ᵐ h ∂(gaussianReal 0 p.γ.toNNReal), Tendsto (fun n => F n h) atTop (𝓝 (f h)) :=
    ae_of_all _ hlim
  have hfmeas : AEStronglyMeasurable f (gaussianReal 0 p.γ.toNNReal) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim'

  have hfbound : ∀ h, ‖f h‖ ≤ Parisi.lowerEnvelope p C.val h := fun h =>
    le_of_tendsto' ((hlim h).norm) (fun n => (hF n).2 h)
  have hfint : Integrable f (gaussianReal 0 p.γ.toNNReal) :=
    hg.mono' hfmeas (ae_of_all _ hfbound)
  refine ⟨hint, hfint, ?_⟩
  unfold atField
  exact tendsto_integral_of_dominated_convergence (Parisi.lowerEnvelope p C.val) hmeas hg
    hbound hlim'

end Parisi.Lower.Proofs
