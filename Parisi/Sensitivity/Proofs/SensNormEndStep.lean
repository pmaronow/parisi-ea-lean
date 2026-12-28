module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem sensBonds_sqNorm_eq {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) :
    Parisi.Local.sqNorm (Parisi.sensBonds a) = ∑ e : Parisi.Edge V, a (Sum.inr e) ^ 2 := by
  unfold Parisi.Local.sqNorm Parisi.sensBonds
  rw [Fintype.sum_sum_type]
  simp

public theorem SensNormEndStep : Parisi.SensNormEndStepStatement := by
  intro hD hE p V _ _ C K hK hrow
  have hdiag : ∀ i, p.t * K i i = 0 := fun i => by rw [hK.2.2 i, mul_zero]
  have hdouble : 2 * ∑ e : Parisi.Edge V, amplitudes p K (Sum.inr e) ^ 2 =
      ∑ i, ∑ j, p.t * K i j :=
    hD V (fun i j => p.t * K i j) (fun e => amplitudes p K (Sum.inr e) ^ 2) hdiag
      (fun i j e he => hE p V K hK i j e he)
  have hsum : ∑ i, ∑ j, p.t * K i j = p.t * ∑ i, Parisi.Local.row K i := by
    simp only [Parisi.Local.row, Finset.mul_sum]
  have hrowsum : ∑ i, Parisi.Local.row K i ≤ (Fintype.card V : ℝ) * C.val := by
    calc ∑ i, Parisi.Local.row K i ≤ ∑ _i : V, C.val :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (Fintype.card V : ℝ) * C.val := by simp [Finset.sum_const, nsmul_eq_mul]
  have hbound : p.t * ∑ i, Parisi.Local.row K i ≤ p.t * ((Fintype.card V : ℝ) * C.val) :=
    mul_le_mul_of_nonneg_left hrowsum (le_of_lt p.ht)
  have key : 2 * ∑ e : Parisi.Edge V, amplitudes p K (Sum.inr e) ^ 2 ≤
      p.t * C.val * (Fintype.card V : ℝ) := by
    rw [hdouble, hsum]
    linarith [hbound]
  rw [sensBonds_sqNorm_eq]
  linarith

end Parisi.Sensitivity.Proofs
