module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.ColumnSwap Parisi.Spatial MeasureTheory

public theorem csIntegrate : Parisi.csIntegrateStatement := by
  intro d L p i B n hW f hf

  have hfun : (fun ω => ∫ σ, f σ ∂(replicas (kernelAt p i B ω)).toMeasure)
      = fun ω => ∑ a : Slots d L n, weight (kernelAt p i B ω) a * f (pad a) := by
    funext ω
    exact (hf ω).2

  have hint : ∀ a ∈ (Finset.univ : Finset (Slots d L n)),
      Integrable (fun ω => weight (kernelAt p i B ω) a * f (pad a)) (ambient d L) :=
    fun a _ => (hW a).mul_const (f (pad a))

  have hsum : Integrable
      (fun ω => ∑ a : Slots d L n, weight (kernelAt p i B ω) a * f (pad a)) (ambient d L) :=
    integrable_finsetSum (f := fun a ω => weight (kernelAt p i B ω) a * f (pad a))
      Finset.univ hint

  have hval : ∫ ω, (∫ σ, f σ ∂(replicas (kernelAt p i B ω)).toMeasure) ∂(ambient d L)
      = ∑ a : Slots d L n, table p i B a * f (pad a) := by
    rw [hfun, integral_finsetSum (f := fun a ω => weight (kernelAt p i B ω) a * f (pad a))
      Finset.univ hint]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_mul_const]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hsum
  · unfold expect markedAverage
    exact hval

end Parisi.ColumnSwap.Proofs
