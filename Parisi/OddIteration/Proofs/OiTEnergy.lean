module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private theorem oiT_sizeSq_le_card {d : Dim} {L : Side} (v : Vec d L)
    (h : ∀ x, |v x| ≤ 1) :
    sizeSq v ≤ (Fintype.card (Torus d L) : ℝ) := by
  unfold sizeSq
  calc ∑ x, (v x) ^ 2 ≤ ∑ _x : Torus d L, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => (sq_le_one_iff_abs_le_one (v x)).2 (h x)
    _ = (Fintype.card (Torus d L) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

public theorem OiTEnergy : Parisi.oiTEnergyStatement := by
  unfold Parisi.oiTEnergyStatement
  intro d L J F M hM hF
  refine ⟨(hM fun _ _ => true).1, fun σ => ?_⟩
  have hact : sizeSq (applyChain J F σ) ≤ M ^ 2 * sizeSq (F σ) :=
    (hM σ).2 (F σ)
  have hsz : sizeSq (F σ) ≤ (Fintype.card (Torus d L) : ℝ) :=
    oiT_sizeSq_le_card (F σ) (hF σ)
  exact le_trans hact (mul_le_mul_of_nonneg_left hsz (sq_nonneg M))

end Parisi.OddIteration.Proofs
