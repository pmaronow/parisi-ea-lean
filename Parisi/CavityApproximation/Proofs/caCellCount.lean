module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

private lemma sum_indicator_fin (A : ℝ) (k i : ℕ) (hi : i < k) :
    (∑ l : Fin k, (if i = l.val then A else 0)) = A := by
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin k)]
  · simp
  · intro b _ hb
    have hne : i ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma inner_avg_eq (A B : ℝ) (k i : ℕ) (hi : i < k) (hk : 0 < k) :
    Parisi.caAvg (fun l : Fin k => Parisi.caCell A B i l.val) = B + (A - B) / k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold Parisi.caAvg Parisi.caCell
  rw [Finset.sum_add_distrib, sum_indicator_fin (A - B) k i hi, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hk0]

private lemma outer_avg_eq (A B : ℝ) (j k : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    Parisi.caAvg (fun i : Fin j => Parisi.caAvg (fun l : Fin k => Parisi.caCell A B i.val l.val))
      = B + (A - B) / k := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hk : 0 < k := lt_of_lt_of_le hj hjk
  have hin : ∀ i : Fin j,
      Parisi.caAvg (fun l : Fin k => Parisi.caCell A B i.val l.val) = B + (A - B) / k :=
    fun i => inner_avg_eq A B k i.val (lt_of_lt_of_le i.isLt hjk) hk
  show (∑ i : Fin j, Parisi.caAvg (fun l : Fin k => Parisi.caCell A B i.val l.val)) / (j : ℝ)
      = B + (A - B) / k
  rw [Finset.sum_congr rfl (fun i _ => hin i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hj0]

public theorem caCellCount : Parisi.caCellCountStatement := by
  unfold Parisi.caCellCountStatement
  intro j k hj hjk A B
  exact outer_avg_eq A B j k hj hjk

end Parisi.CavityApproximation.Proofs
