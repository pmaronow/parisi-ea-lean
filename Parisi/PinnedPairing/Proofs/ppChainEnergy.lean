module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs
open Parisi.Spatial

private theorem ppChain_two_eta_bounds (d : Dim) (L : Side) (hSF : SpectrumFacts d L) :
    0 ≤ 2 * eta d ∧ 2 * eta d ≤ 1 := by
  have h1 : 1 / (2 * (d.val : ℝ)) ≤ eta d ∧ eta d < 1 / 2 := hSF.1
  have hnn : (0 : ℝ) ≤ 1 / (2 * (d.val : ℝ)) := by positivity
  constructor
  · linarith [h1.1, hnn]
  · linarith [h1.2]

private theorem ppChain_act_sizeSq_le (d : Dim) (L : Side) (M : Mat d L) (a : ℝ)
    (v : Vec d L) (hM : OpBound M a) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    sizeSq (act M v) ≤ sizeSq v := by
  have hA : a ^ 2 ≤ 1 := pow_le_one₀ ha ha1
  have hS : 0 ≤ sizeSq v := by
    unfold sizeSq
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB : a ^ 2 * sizeSq v ≤ sizeSq v := mul_le_of_le_one_left hS hA
  exact le_trans (hM.2 v) hB

public theorem ppChainEnergy : Parisi.ppChainEnergyStatement := by
  intro d L J r n R Y hSF hCF hOK hY
  have hη := ppChain_two_eta_bounds d L hSF
  have hB : ∀ σ, OpBound (matrix J σ) ((2 * eta d) ^ len J) ∧
      RowBound (matrix J σ) (if len J = 0 then 1 else Real.sqrt (2 / (d.val : ℝ)) * (2 * eta d) ^ (len J - 1)) :=
    (hCF.2 J r n R hOK).2.1
  unfold ppEnergy at hY ⊢
  intro σ
  have hpow0 : 0 ≤ (2 * eta d) ^ len J := pow_nonneg hη.1 _
  have hpow1 : (2 * eta d) ^ len J ≤ 1 := pow_le_one₀ hη.1 hη.2
  have hOp : OpBound (matrix J σ) ((2 * eta d) ^ len J) := (hB σ).1
  have key : sizeSq (act (matrix J σ) (Y σ)) ≤ sizeSq (Y σ) :=
    ppChain_act_sizeSq_le d L (matrix J σ) ((2 * eta d) ^ len J) (Y σ) hOp hpow0 hpow1
  exact le_trans key (hY σ)

end Parisi.PinnedPairing.Proofs
