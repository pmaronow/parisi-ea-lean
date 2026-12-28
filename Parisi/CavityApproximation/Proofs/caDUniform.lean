module
public import Parisi.CavityApproximation.Statements.LimitDerivative

namespace Parisi.CavityApproximation.Proofs

public theorem caDUniform : Parisi.caDUniformStatement := by
  intro D hD
  refine ⟨fun x => Filter.limUnder Filter.atTop (fun n => D n x), ?_⟩
  apply tendstoUniformlyOn_univ.mp
  apply hD.tendstoUniformlyOn_of_tendsto
  intro x _
  exact (hD.cauchySeq (Set.mem_univ x)).tendsto_limUnder

end Parisi.CavityApproximation.Proofs
