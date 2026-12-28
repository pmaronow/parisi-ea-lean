module
public import Parisi.ColumnSwap.Statements.Reduction

namespace Parisi.ColumnSwap.Proofs

private theorem normSq_eq_table_sum {p : Parisi.Parameters} {i : Parisi.Spatial.System}
    {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    (h : Parisi.ColumnSwap.laws p i d L n) (W : Parisi.Spatial.Field d L)
    (hW : Parisi.Spatial.FieldFirst n W) :
    Parisi.Spatial.normSq p i W =
      ∑ t : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i ∅ t * Parisi.mean (fun x => W (Parisi.ColumnSwap.pad t) x ^ 2) := by
  have hsq : ∀ x, Parisi.Spatial.First n (fun σ => W σ x ^ 2) := fun x σ τ hst =>
    congrArg (fun y : ℝ => y ^ 2) (hW x σ τ hst)
  have hx : ∀ x, Parisi.Spatial.expect p i ∅ (fun σ => W σ x ^ 2) =
      ∑ t : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i ∅ t * W (Parisi.ColumnSwap.pad t) x ^ 2 :=
    fun x => (h ∅).2.2 _ (hsq x)
  unfold Parisi.Spatial.normSq
  simp only [hx]
  unfold Parisi.mean
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem mean_sq_le_of_sizeSq {d : Parisi.Dim} {L : Parisi.Side} (a : ℝ)
    (v : Parisi.Spatial.Vec d L)
    (hv : Parisi.Spatial.sizeSq v ≤ a ^ 2 * (Fintype.card (Parisi.Torus d L) : ℝ)) :
    Parisi.mean (fun x => v x ^ 2) ≤ a ^ 2 := by
  unfold Parisi.mean
  rcases Nat.eq_zero_or_pos (Fintype.card (Parisi.Torus d L)) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    exact hv

public theorem csRmsBound : Parisi.csRmsBoundStatement := by
  unfold Parisi.csRmsBoundStatement
  intro p i d L n h W a hW ha hb
  have hle : Parisi.Spatial.normSq p i W ≤ a ^ 2 := by
    rw [normSq_eq_table_sum h W hW]
    calc ∑ t : Parisi.ColumnSwap.Slots d L n,
          Parisi.ColumnSwap.table p i ∅ t * Parisi.mean (fun x => W (Parisi.ColumnSwap.pad t) x ^ 2)
        ≤ ∑ t : Parisi.ColumnSwap.Slots d L n, Parisi.ColumnSwap.table p i ∅ t * a ^ 2 :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left
              (mean_sq_le_of_sizeSq a (W (Parisi.ColumnSwap.pad t)) (hb (Parisi.ColumnSwap.pad t)))
              ((h ∅).1 t)
      _ = a ^ 2 := by rw [← Finset.sum_mul, (h ∅).2.1, one_mul]
  unfold Parisi.Spatial.rms
  calc Real.sqrt (Parisi.Spatial.normSq p i W) ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hle
    _ = a := Real.sqrt_sq ha

end Parisi.ColumnSwap.Proofs
