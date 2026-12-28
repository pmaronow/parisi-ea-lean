module
public import Parisi.Permutations.Statements.Relabel

namespace Parisi.Permutations.Proofs

private lemma one_le_card_spin (V : Type) [Fintype V] [DecidableEq V] :
    (1 : ℝ) ≤ (Fintype.card (Parisi.Spin V) : ℝ) := by
  have : Nonempty (Parisi.Spin V) := ⟨fun _ => true⟩
  have h : 1 ≤ Fintype.card (Parisi.Spin V) := Fintype.card_pos
  exact_mod_cast h

public theorem PermPartitionBound : Parisi.PermPartitionBoundStatement := by
  unfold Parisi.PermPartitionBoundStatement
  intro V instF instD H B hH
  have hm : (1 : ℝ) ≤ (Fintype.card (Parisi.Spin V) : ℝ) := one_le_card_spin V
  have hmpos : (0 : ℝ) < (Fintype.card (Parisi.Spin V) : ℝ) := by linarith
  have hsumlow : ∑ _σ : Parisi.Spin V, Real.exp (-B) ≤ Parisi.partition H := by
    unfold Parisi.partition
    apply Finset.sum_le_sum
    intro σ _
    exact Real.exp_le_exp.mpr (abs_le.mp (hH σ)).1
  have hsumhigh : Parisi.partition H ≤ ∑ _σ : Parisi.Spin V, Real.exp B := by
    unfold Parisi.partition
    apply Finset.sum_le_sum
    intro σ _
    exact Real.exp_le_exp.mpr (abs_le.mp (hH σ)).2
  have hconst_low : ∑ _σ : Parisi.Spin V, Real.exp (-B) =
      (Fintype.card (Parisi.Spin V) : ℝ) * Real.exp (-B) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hconst_high : ∑ _σ : Parisi.Spin V, Real.exp B =
      (Fintype.card (Parisi.Spin V) : ℝ) * Real.exp B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst_low] at hsumlow
  rw [hconst_high] at hsumhigh
  have hlowpos : 0 < (Fintype.card (Parisi.Spin V) : ℝ) * Real.exp (-B) :=
    mul_pos hmpos (Real.exp_pos (-B))
  have hhighpos : 0 < (Fintype.card (Parisi.Spin V) : ℝ) * Real.exp B :=
    mul_pos hmpos (Real.exp_pos B)
  have hZpos : 0 < Parisi.partition H := lt_of_lt_of_le hlowpos hsumlow
  have hlog_low : Real.log ((Fintype.card (Parisi.Spin V) : ℝ) * Real.exp (-B))
      ≤ Real.log (Parisi.partition H) :=
    Real.log_le_log hlowpos hsumlow
  have hlog_high : Real.log (Parisi.partition H)
      ≤ Real.log ((Fintype.card (Parisi.Spin V) : ℝ) * Real.exp B) :=
    Real.log_le_log hZpos hsumhigh
  rw [Real.log_mul hmpos.ne' (Real.exp_pos (-B)).ne', Real.log_exp] at hlog_low
  rw [Real.log_mul hmpos.ne' (Real.exp_pos B).ne', Real.log_exp] at hlog_high
  have hlogm : 0 ≤ Real.log (Fintype.card (Parisi.Spin V) : ℝ) := Real.log_nonneg hm
  rw [abs_le]
  constructor <;> linarith

end Parisi.Permutations.Proofs
