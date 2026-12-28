module
public import Parisi.NormalRealization.Statements.Laws

namespace Parisi.NormalRealization.Proofs

private lemma rowSum_continuous (I : Type) [Fintype I] :
    Continuous (fun q : (I → I → ℝ) × (I → ℝ) => fun i => ∑ j, q.1 i j * q.2 j) := by
  fun_prop

public theorem nrJointAction : Parisi.nrJointActionStatement := by
  intro I _ B hB hBm
  dsimp only
  refine ⟨?_, ?_⟩
  · have hB' : ContinuousOn (fun p : Matrix I I ℝ × (I → ℝ) => B p.1) {p | p.1.PosSemidef} :=
      hB.comp continuous_fst.continuousOn fun _ hp => hp
    have hpair : ContinuousOn (fun p : Matrix I I ℝ × (I → ℝ) => (B p.1, p.2))
        {p | p.1.PosSemidef} :=
      hB'.prodMk continuous_snd.continuousOn
    exact (rowSum_continuous I).comp_continuousOn hpair
  · refine Measurable.of_eval fun i => ?_
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hBm.comp measurable_fst))
    · exact (measurable_pi_apply j).comp measurable_snd

end Parisi.NormalRealization.Proofs
