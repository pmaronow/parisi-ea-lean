module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial Filter

private lemma sizeSq_nonneg_weights {d : Dim} {L : Side} (v : Vec d L) : 0 ≤ sizeSq v :=
  Finset.sum_nonneg fun x _ => sq_nonneg (v x)

private lemma opBound_of_le_weights {d : Dim} {L : Side} {M : Mat d L} {a b : ℝ}
    (h : OpBound M a) (hab : a ≤ b) : OpBound M b := by
  obtain ⟨ha, hM⟩ := h
  refine ⟨ha.trans hab, fun v => (hM v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (sizeSq_nonneg_weights v)

private lemma rowBound_of_le_weights {d : Dim} {L : Side} {M : Mat d L} {a b : ℝ}
    (h : RowBound M a) (hab : a ≤ b) : RowBound M b := by
  obtain ⟨ha, hM⟩ := h
  exact ⟨ha.trans hab, fun x => (hM x).trans (pow_le_pow_left₀ ha hab 2)⟩

public theorem LCWeightsStep : Parisi.LCWeightsStepStatement := by
  intro hSF hN hS
  unfold Parisi.LCNormStatement at hN
  unfold Parisi.LCWeightScalarStatement at hS
  unfold Parisi.LCWeightsStatement
  have hspec : ∀ᶠ d : Dim in atTop, 1 / (2 * (d.val : ℝ)) ≤ eta d ∧ eta d < 1 / 2 :=
    hSF.mono fun d h => (h ⟨3, le_refl 3⟩).1
  filter_upwards [hspec, hN] with d hd hNd
  intro L J r n R hJ σ
  have hA : ∀ σ, OpBound (matrix J σ) ((2 * eta d) ^ len J) ∧
      RowBound (matrix J σ)
        (if len J = 0 then 1 else Real.sqrt (2 / (d.val : ℝ)) * (2 * eta d) ^ (len J - 1)) :=
    (hNd L J r n R hJ).1
  have hs := hS d (len J) hd.1 hd.2
  exact ⟨opBound_of_le_weights (hA σ).1 hs.1, rowBound_of_le_weights (hA σ).2 hs.2⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCWeightsStep : Parisi.LCWeightsStepStatement :=
  Parisi.LocalChain.Proofs.LCWeightsStep
