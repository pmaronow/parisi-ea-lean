module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private lemma sizeSq_nonneg_LC {d : Dim} {L : Side} (v : Vec d L) : 0 ≤ sizeSq v := by
  unfold sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg (v x)

private lemma cs_LC {d : Dim} {L : Side} (u w : Vec d L) :
    (ip u w) ^ 2 ≤ sizeSq u * sizeSq w := by
  unfold ip sizeSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w

private lemma sq_chain_LC {d : Dim} {L : Side} (u v w : Vec d L) (a b : ℝ)
    (hu : sizeSq u ≤ a ^ 2) (hw : sizeSq w ≤ b ^ 2 * sizeSq v)
    (hvip : sizeSq v = ip u w) :
    sizeSq v * sizeSq v ≤ (a * b) ^ 2 * sizeSq v := by
  have h1 : (sizeSq v) ^ 2 ≤ sizeSq u * sizeSq w := by
    rw [hvip]
    exact cs_LC u w
  have h2 : sizeSq u * sizeSq w ≤ a ^ 2 * sizeSq w :=
    mul_le_mul_of_nonneg_right hu (sizeSq_nonneg_LC w)
  have h3 : a ^ 2 * sizeSq w ≤ a ^ 2 * (b ^ 2 * sizeSq v) :=
    mul_le_mul_of_nonneg_left hw (sq_nonneg a)
  have h4 : (sizeSq v) ^ 2 ≤ a ^ 2 * (b ^ 2 * sizeSq v) :=
    le_trans h1 (le_trans h2 h3)
  calc sizeSq v * sizeSq v = (sizeSq v) ^ 2 := by ring
    _ ≤ a ^ 2 * (b ^ 2 * sizeSq v) := h4
    _ = (a * b) ^ 2 * sizeSq v := by ring

public theorem LCNormDual : Parisi.LCNormDualStatement := by
  intro d L u v w a b hu hw hvip
  have key := sq_chain_LC u v w a b hu hw hvip
  rcases (sizeSq_nonneg_LC v).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact sq_nonneg (a * b)
  · exact le_of_mul_le_mul_right key hpos

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormDual : Parisi.LCNormDualStatement :=
  Parisi.LocalChain.Proofs.LCNormDual
