module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open MeasureTheory
open Parisi.Spatial

private theorem alMixture_of_eval (p : Parameters) (d : Dim) (L : Side)
    (hE : ∀ ω : Env d L, alEval (alUnpinned p d L ω))
    (hW : alWeights (alUnpinned p d L)) :
    alMixture p d L := by
  refine ⟨fun q => ∫ ω, alPairWeight (alUnpinned p d L ω) q ∂ambient d L,
    fun q => (hW q).2, ?_⟩
  intro f
  unfold expect markedAverage
  have hpt : ∀ ω : Env d L,
      (∫ σ : Config d L, f (σ 0, σ 1) ∂(replicas (alUnpinned p d L ω)).toMeasure) =
        ∑ q, alPairWeight (alUnpinned p d L ω) q * f q :=
    fun ω => (hE ω f).2
  have hint : ∀ q : ALSpin d L × ALSpin d L,
      Integrable (fun ω : Env d L => alPairWeight (alUnpinned p d L ω) q * f q) (ambient d L) :=
    fun q => (hW q).1.mul_const (f q)
  calc expect p .auxiliary ∅ (fun σ => f (σ 0, σ 1))
      = ∫ ω : Env d L, ∑ q, alPairWeight (alUnpinned p d L ω) q * f q ∂ambient d L :=
        integral_congr_ae (ae_of_all _ fun ω => hpt ω)
    _ = ∑ q, ∫ ω : Env d L, alPairWeight (alUnpinned p d L ω) q * f q ∂ambient d L :=
        integral_finsetSum _ fun q _ => hint q
    _ = ∑ q, (∫ ω : Env d L, alPairWeight (alUnpinned p d L ω) q ∂ambient d L) * f q :=
        Finset.sum_congr rfl fun q _ => integral_mul_const _ _

public theorem ALMixture : Parisi.ALMixtureStatement := by
  intro p d L hE hW
  exact alMixture_of_eval p d L hE hW

end Parisi.AuxLevel.Proofs
