module
public import Parisi.RetentionIdentity.Statements.Addition

namespace Parisi.RetentionIdentity.Proofs

private theorem riWeightSum_slope {V : Type} [Fintype V] [DecidableEq V] (a : ℝ)
    (f : Finset V → ℝ)
    (hpair : ∀ (i : V) (g : Finset V → ℝ),
      (∑ s, Parisi.riOmit a i s * (if i ∈ s then 1 else -1) * g s) =
        ∑ s, Parisi.riMark a i s * (g s - g (s.erase i))) :
    (∑ s, Parisi.riSlope a s * f s) =
      ∑ i : V, ∑ s, Parisi.riMark a i s * (f s - f (s.erase i)) := by
  unfold Parisi.riSlope
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => hpair i f)

public theorem riWeightSumStep : Parisi.riWeightSumStepStatement := by
  unfold Parisi.riWeightSumStepStatement
  intro hP hB
  unfold Parisi.riSignedPairStatement at hP
  unfold Parisi.riBiasStatement at hB
  intro V _ _ _ a ha f
  have hL := riWeightSum_slope a f (fun i g => hP V a ha i g)
  have hB' : Parisi.Local.distinguished a
      (fun s => Parisi.mean (fun i : s => f s - f (s.erase i.val))) =
      Parisi.mean (fun i : V => ∑ s, Parisi.riMark a i s * (f s - f (s.erase i))) :=
    hB V a ha (fun s i => f s - f (s.erase i))
  rw [hB', hL]
  rfl

end Parisi.RetentionIdentity.Proofs
