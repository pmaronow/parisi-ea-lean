module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

private theorem unit_sum {I : Type} [Fintype I] [DecidableEq I] (x : I) (g : I → ℝ) :
    ∑ m, Parisi.ST.roUnit x m * g m = g x := by
  simp [Parisi.ST.roUnit, ite_mul]

private theorem lin_row_inl {d : Dim} {L : Side} (Z : Finset (Parisi.ST.Col d L)) (u : ℝ)
    (a : Parisi.ST.Col d L) (g : Parisi.ST.RoIndex d L → ℝ) :
    Parisi.Local.lin (Parisi.ST.roRow Z u (Sum.inl a)) g =
      if a ∈ Z then Real.cos u * g (Sum.inl a) + Real.sin u * g (Sum.inr a)
      else g (Sum.inl a) := by
  by_cases h : a ∈ Z
  · simp [Parisi.Local.lin, Parisi.ST.roRow, h, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, unit_sum]
  · simp [Parisi.Local.lin, Parisi.ST.roRow, h, unit_sum]

private theorem lin_row_inr {d : Dim} {L : Side} (Z : Finset (Parisi.ST.Col d L)) (u : ℝ)
    (a : Parisi.ST.Col d L) (g : Parisi.ST.RoIndex d L → ℝ) :
    Parisi.Local.lin (Parisi.ST.roRow Z u (Sum.inr a)) g =
      if a ∈ Z then Real.sin u * g (Sum.inl a) - Real.cos u * g (Sum.inr a)
      else g (Sum.inr a) := by
  by_cases h : a ∈ Z
  · simp [Parisi.Local.lin, Parisi.ST.roRow, h, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, unit_sum]
  · simp [Parisi.Local.lin, Parisi.ST.roRow, h, unit_sum]

public theorem StRoGram : Parisi.StRoGramStatement := by
  unfold Parisi.StRoGramStatement
  intro d L Z u i j
  rcases i with a | a <;> rcases j with b | b
  · rw [lin_row_inl]
    simp only [Parisi.ST.roRow, Parisi.ST.roUnit]
    by_cases hab : a = b <;> by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
    all_goals try simp_all
    all_goals try exact fun h => hab h.symm
    all_goals try nlinarith [Real.sin_sq_add_cos_sq u]
  · rw [lin_row_inl]
    simp only [Parisi.ST.roRow, Parisi.ST.roUnit]
    by_cases hab : a = b <;> by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
    all_goals try simp_all
    all_goals try nlinarith [Real.sin_sq_add_cos_sq u]
  · rw [lin_row_inr]
    simp only [Parisi.ST.roRow, Parisi.ST.roUnit]
    by_cases hab : a = b <;> by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
    all_goals try simp_all
    all_goals try nlinarith [Real.sin_sq_add_cos_sq u]
  · rw [lin_row_inr]
    simp only [Parisi.ST.roRow, Parisi.ST.roUnit]
    by_cases hab : a = b <;> by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
    all_goals try simp_all
    all_goals try exact fun h => hab h.symm
    all_goals try nlinarith [Real.sin_sq_add_cos_sq u]

end Parisi.SingleTransfer.Proofs
