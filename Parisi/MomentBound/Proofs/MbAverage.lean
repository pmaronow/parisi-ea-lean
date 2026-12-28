module
public import Parisi.MomentBound.Statements.Law

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial MeasureTheory

public theorem MbAverage : Parisi.MbAverageStatement := by
  intro p d L i B hinner hint
  unfold mbAverage
  intro U hU

  have hpt : ∀ ω, (∫ σ, U σ ∂(replicas (mbG p i B ω)).toMeasure)
      = ∑ q, mbMass (mbG p i B ω) q * U (mbFill q) :=
    fun ω => (hinner (mbG p i B ω) U hU).2.2
  have hfun : (fun ω => ∫ σ, U σ ∂(replicas (mbG p i B ω)).toMeasure)
      = fun ω => ∑ q, mbMass (mbG p i B ω) q * U (mbFill q) :=
    funext hpt
  have hint' : Integrable (fun ω => ∑ q, mbMass (mbG p i B ω) q * U (mbFill q))
      (ambient d L) :=
    integrable_finsetSum _ (fun q _ => (hint q).mul_const _)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hint'
  · have h1 : expect p i B U
        = ∫ ω, ∑ q, mbMass (mbG p i B ω) q * U (mbFill q) ∂(ambient d L) := by
      unfold expect markedAverage
      exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [h1]
    have h2 : ∫ ω, ∑ q, mbMass (mbG p i B ω) q * U (mbFill q) ∂(ambient d L)
        = ∑ q, ∫ ω, mbMass (mbG p i B ω) q * U (mbFill q) ∂(ambient d L) :=
      integral_finsetSum _ (fun q _ => (hint q).mul_const _)
    rw [h2]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    unfold mbWeight
    rw [integral_mul_const]

end Parisi.MomentBound.Proofs
