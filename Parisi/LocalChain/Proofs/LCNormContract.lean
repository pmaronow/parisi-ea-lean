module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private lemma two_eta_mem_unit {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1 / 2) :
    0 ≤ 2 * η ∧ 2 * η ≤ 1 := by
  constructor <;> linarith

private lemma sq_pow_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) :
    (a ^ j) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ a ^ j := pow_nonneg ha0 j
  have h1 : a ^ j ≤ 1 := pow_le_one₀ ha0 ha1
  exact pow_le_one₀ h0 h1

private lemma sizeSq_nonneg' {d : Dim} {L : Side} (v : Vec d L) : 0 ≤ sizeSq v := by
  unfold sizeSq
  exact Finset.sum_nonneg (fun x _ => sq_nonneg (v x))

public theorem LCNormContract : Parisi.LCNormContractStatement := by
  unfold Parisi.LCNormContractStatement
  intro d L A j h0 hlt hA
  unfold OpBound at hA ⊢
  obtain ⟨_, hbound⟩ := hA
  obtain ⟨hb0, hb1⟩ := two_eta_mem_unit h0 hlt
  have hc : ((2 * eta d) ^ j) ^ 2 ≤ 1 := sq_pow_le_one hb0 hb1 j
  refine ⟨zero_le_one, fun v => ?_⟩
  have hsq : sizeSq (act A v) ≤ ((2 * eta d) ^ j) ^ 2 * sizeSq v := hbound v
  have hs : 0 ≤ sizeSq v := sizeSq_nonneg' v
  calc sizeSq (act A v) ≤ ((2 * eta d) ^ j) ^ 2 * sizeSq v := hsq
    _ ≤ 1 * sizeSq v := mul_le_mul_of_nonneg_right hc hs
    _ = 1 ^ 2 * sizeSq v := by ring

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormContract : Parisi.LCNormContractStatement :=
  Parisi.LocalChain.Proofs.LCNormContract
