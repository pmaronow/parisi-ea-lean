module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

private lemma lin_companion_eq {d : Dim} {L : Side} (Z : Finset (Parisi.ST.Col d L)) (u : ℝ)
    (a : Parisi.ST.W d L) (ha : ∀ i, i ∉ Z → a i = 0) (w y : Parisi.ST.W d L) :
    Parisi.Local.lin a (Parisi.ST.companion Z u w y) =
      Real.sin u * Parisi.Local.lin a w - Real.cos u * Parisi.Local.lin a y := by
  unfold Parisi.Local.lin Parisi.ST.companion
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Z
  · simp only [hi, ite_true]
    ring
  · simp [hi, ha i hi]

private lemma abs_trig_mul_le (c : ℝ) (hc : |c| ≤ 1) (x : ℝ) :
    |c * x| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hc

public theorem StRoTrig : Parisi.StRoTrigStatement := by
  intro d L Z a ha x u
  show |Parisi.Local.lin a (Parisi.ST.companion Z u x.1 x.2)| ≤
    |Parisi.Local.lin a x.1| + |Parisi.Local.lin a x.2|
  rw [lin_companion_eq Z u a ha x.1 x.2]
  have h1 : |Real.sin u * Parisi.Local.lin a x.1| ≤ |Parisi.Local.lin a x.1| :=
    abs_trig_mul_le _ (Real.abs_sin_le_one u) _
  have h2 : |Real.cos u * Parisi.Local.lin a x.2| ≤ |Parisi.Local.lin a x.2| :=
    abs_trig_mul_le _ (Real.abs_cos_le_one u) _
  calc |Real.sin u * Parisi.Local.lin a x.1 - Real.cos u * Parisi.Local.lin a x.2|
      ≤ |Real.sin u * Parisi.Local.lin a x.1| + |Real.cos u * Parisi.Local.lin a x.2| :=
        abs_sub _ _
    _ ≤ |Parisi.Local.lin a x.1| + |Parisi.Local.lin a x.2| := add_le_add h1 h2

end Parisi.SingleTransfer.Proofs
