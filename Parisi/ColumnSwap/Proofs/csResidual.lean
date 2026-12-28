module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

private theorem act_sub_mat {d : Dim} {L : Side} (A B : Mat d L) (v : Vec d L) :
    act (A - B) v = act A v - act B v := by
  funext x
  simp only [act, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem sq_le_one_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : t ^ 2 ≤ 1 := by
  have h0 := abs_nonneg t
  nlinarith [sq_abs t]

private theorem sizeSq_le_card {d : Dim} {L : Side} (v : Vec d L)
    (h : ∀ z, |v z| ≤ 1) :
    sizeSq v ≤ (Fintype.card (Torus d L) : ℝ) := by
  unfold sizeSq
  calc ∑ z, v z ^ 2 ≤ ∑ _z : Torus d L, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ => sq_le_one_of_abs_le_one (h z)
    _ = (Fintype.card (Torus d L) : ℝ) := by simp

public theorem csResidual : Parisi.csResidualStatement := by
  intro d L N l b s a e hin hae hop hact σ
  obtain ⟨ha, hb⟩ := hop σ
  have hsq : a ^ 2 ≤ e ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hae) (add_nonneg ha (ha.trans hae))]
  have hcard : (0 : ℝ) ≤ (Fintype.card (Torus d L) : ℝ) := Nat.cast_nonneg _
  have hx : sizeSq (N.input.value σ) ≤ (Fintype.card (Torus d L) : ℝ) :=
    sizeSq_le_card _ (hin σ)
  have hrest : rest N l b s σ =
      act ((matrix N.chain σ - column N.chain b s σ) - pieces (cuts N.chain) b s σ true)
        (N.input.value σ) := by
    simp only [rest]
    rw [act_sub_mat (matrix N.chain σ - column N.chain b s σ)
      (pieces (cuts N.chain) b s σ true), ← hact σ]
  rw [hrest]
  exact (hb _).trans ((mul_le_mul_of_nonneg_left hx (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right hsq hcard))

end Parisi.ColumnSwap.Proofs
