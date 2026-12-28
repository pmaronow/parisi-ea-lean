module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open Parisi

private lemma caCov_diag_le {C : ℝ} (p : Parameters) (n : ℕ) (R : Overlaps C) (i : Fin n) :
    caCov p n R i i ≤ p.t * C := by
  show p.t * (R i.val i.val).val ≤ p.t * C
  exact mul_le_mul_of_nonneg_left (R i.val i.val).2.2 p.ht.le

private lemma sq_entry_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → CaVec n}
    (hB : caRows A B) (i j : Fin n) : (B i j) ^ 2 ≤ A i i := by
  calc (B i j) ^ 2 = B i j * B i j := sq (B i j)
    _ ≤ ∑ k, B i k * B i k :=
        Finset.single_le_sum (f := fun k => B i k * B i k)
          (fun k _ => mul_self_nonneg (B i k)) (Finset.mem_univ j)
    _ = A i i := hB i i

private lemma abs_entry_le {C : ℝ} (p : Parameters) (n : ℕ) (R : Overlaps C)
    (B : Fin n → CaVec n) (hB : caRows (caCov p n R) B) (i j : Fin n) :
    |B i j| ≤ Real.sqrt (p.t * C) :=
  Real.abs_le_sqrt ((sq_entry_le hB i j).trans (caCov_diag_le p n R i))

private lemma caAct_row_le {C : ℝ} (p : Parameters) (n : ℕ) (R : Overlaps C)
    (B : Fin n → CaVec n) (hB : caRows (caCov p n R) B) (z : CaVec n) (i : Fin n) :
    |caAct B z i| ≤ Real.sqrt (p.t * C) * ∑ j, |z j| := by
  show |∑ j, B i j * z j| ≤ Real.sqrt (p.t * C) * ∑ j, |z j|
  calc |∑ j, B i j * z j| ≤ ∑ j, |B i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |B i j| * |z j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j, Real.sqrt (p.t * C) * |z j| :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (abs_entry_le p n R B hB i j) (abs_nonneg _)
    _ = Real.sqrt (p.t * C) * ∑ j, |z j| := by rw [Finset.mul_sum]

public theorem caRowBound : Parisi.caRowBoundStatement := by
  intro p C n R B hB z i
  exact caAct_row_le p n R B hB z i

end Parisi.CavityApproximation.Proofs
