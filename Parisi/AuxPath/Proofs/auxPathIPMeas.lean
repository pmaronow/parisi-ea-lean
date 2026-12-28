module
public import Parisi.AuxPath.Statements.IPKernel
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory

public theorem auxPathIPMeas : Parisi.auxPathIPMeasStatement := by
  intro d L Ω A _ _ k z hprob hk hz g hg
  let κ : Kernel Ω A := ⟨k, hk⟩
  have : IsMarkovKernel κ := ⟨hprob⟩
  have hf : StronglyMeasurable (fun q : Ω × A => g (z q.1 q.2)) :=
    (hg.comp hz).stronglyMeasurable
  have hint := StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hf
  have hint' : StronglyMeasurable (fun p : Ω => ∫ a, g (z p a) ∂k p) := hint
  exact hint'.measurable

end Parisi.AuxPath.Proofs
