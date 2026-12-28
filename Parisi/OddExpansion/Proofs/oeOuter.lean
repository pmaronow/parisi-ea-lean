module
public import Parisi.OddExpansion.Statements.Finite

namespace Parisi.OddExpansion.Proofs
open MeasureTheory

public theorem oeOuter : Parisi.oeOuterStatement := by
  intro d L n G f hf _hfi hW hI I
  have hsum : ∀ ω, I ω = ∑ u : Parisi.OETuple d L n,
      Parisi.oeWeight (G ω) u * f (Parisi.oeExtend u) := hI
  have hfun : I = fun ω => ∑ u : Parisi.OETuple d L n,
      Parisi.oeWeight (G ω) u * f (Parisi.oeExtend u) := funext hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact Finset.measurable_fun_sum Finset.univ
      (fun u _ => (hW u).1.mul_const _)
  · rw [hfun]
    exact integrable_finsetSum Finset.univ
      (fun u _ => (hW u).2.mul_const _)
  · rw [hfun, integral_finsetSum Finset.univ
      (fun u _ => (hW u).2.mul_const _)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact integral_mul_const _ _

end Parisi.OddExpansion.Proofs
