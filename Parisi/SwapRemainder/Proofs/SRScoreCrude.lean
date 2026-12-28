module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

open Parisi

private lemma srAbs_first {d : Dim} {L : Side} {H : ℕ} {U : Spatial.Test d L}
    (hU : Spatial.First H U) : Spatial.First H (fun σ => |U σ|) := by
  intro σ τ h
  show |U σ| = |U τ|
  rw [hU σ τ h]

public theorem SRScoreCrude : Parisi.SRScoreCrudeStatement := by
  intro hrows d L H j x s U E hU hE
  obtain ⟨q0, hq0, -, hrep0⟩ := hE H
  have hUabs : Spatial.First H (fun σ => |U σ|) := srAbs_first hU
  have hEabs : E (fun σ => |U σ|) = ∑ z, q0 z * |U (sRFill z)| := hrep0 _ hUabs
  have hE0 : 0 ≤ E (fun σ => |U σ|) := by
    rw [hEabs]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hq0 z) (abs_nonneg _)
  refine ⟨hE0, ?_⟩
  unfold Parisi.sRScoreCharge
  refine ⟨mul_nonneg (by positivity) hE0, ?_⟩
  intro q hq hrepq
  unfold Parisi.sRScoreProducts
  intro a a' _
  dsimp only
  have hEq' : E (fun σ => |U σ|) = ∑ z, q z * |U (sRFill z)| := hrepq _ hUabs
  have hprod : ∀ z : Parisi.SRTuple d L H,
      ∏ r ∈ Finset.range j, |Spatial.row s (a r) (a' r) (sRFill z) x| ≤ (4:ℝ)^j := by
    intro z
    calc ∏ r ∈ Finset.range j, |Spatial.row s (a r) (a' r) (sRFill z) x|
        ≤ ∏ _r ∈ Finset.range j, (4:ℝ) :=
          Finset.prod_le_prod₀ (fun r _ => abs_nonneg _)
            (fun r _ => (hrows d L x s (sRFill z) (a r) (a' r)).1)
      _ = (4:ℝ)^j := by rw [Finset.prod_const, Finset.card_range]
  calc ∑ z, (q z * |U (sRFill z)|) * ∏ r ∈ Finset.range j, |Spatial.row s (a r) (a' r) (sRFill z) x|
      ≤ ∑ z, (q z * |U (sRFill z)|) * (4:ℝ)^j :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hprod z) (mul_nonneg (hq z) (abs_nonneg _))
    _ = (∑ z, q z * |U (sRFill z)|) * (4:ℝ)^j := by rw [Finset.sum_mul]
    _ = 4^j * E (fun σ => |U σ|) := by rw [hEq', mul_comm]

end Parisi.SwapRemainder.Proofs
