module
public import Parisi.FiniteRecursion.Statements.Rows

namespace Parisi.FiniteRecursion.Proofs

private theorem telescope_fin (m : ℕ) (g : Fin (m+1) → ℝ) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i => g i.succ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at h ⊢
    linarith

public theorem GapFacts : Parisi.FiniteRecursion.GapFactsStatement := by
  unfold Parisi.FiniteRecursion.GapFactsStatement
  intro p r q hq
  have hmono : ∀ i : Fin r, (q i.castSucc).val ≤ (q i.succ).val := fun i =>
    Subtype.coe_le_coe.mpr (hq.monotone (Fin.castSucc_le_succ i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_nonneg p.ht.le (q 0).property.1
  · exact mul_nonneg p.ht.le (sub_nonneg.mpr (q (Fin.last r)).property.2)
  · intro i
    exact mul_nonneg p.ht.le (sub_nonneg.mpr (hmono i))
  · simp only [Parisi.FiniteRecursion.gaps]
    rw [← Finset.mul_sum]
    congr 1
    exact telescope_fin r (fun k => (q k).val)

end Parisi.FiniteRecursion.Proofs
