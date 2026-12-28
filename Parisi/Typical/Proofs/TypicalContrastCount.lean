module
public import Parisi.Typical.Statements.Tests

namespace Parisi.Typical.Proofs

private lemma sum_Ico_one_eq_const (n : ℕ) (hn : 1 ≤ n) (m : ℕ → ℝ)
    (hm : ∀ j, 1 ≤ j → m j = m 1) :
    (∑ j ∈ Finset.Ico 1 n, m j) = ((n : ℝ) - 1) * m 1 := by
  have h : (∑ j ∈ Finset.Ico 1 n, m j) = ∑ j ∈ Finset.Ico 1 n, m 1 :=
    Finset.sum_congr rfl (fun j hj => hm j (Finset.mem_Ico.mp hj).1)
  rw [h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

public theorem TypicalContrastCount : Parisi.TypicalContrastCountStatement := by
  unfold Parisi.TypicalContrastCountStatement
  intro n hn m hm
  have hn1 : 1 ≤ n := by omega
  have hmn : m n = m 1 := hm n hn1
  rw [sum_Ico_one_eq_const n hn1 m hm, hmn]
  ring

end Parisi.Typical.Proofs
