module
public import Parisi.FiniteRecursion.Statements.Rows

namespace Parisi.FiniteRecursion.Proofs

open Parisi.Cascade

private lemma child_mem_seen {r n : ℕ} (a : Labels r n) (j : Fin n) (i : Fin r) :
    child (a j) i ∈ seen a i := by
  unfold seen
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

private lemma measurable_matrixRead {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n) :
    Measurable (matrixRead p q a) := by
  refine Measurable.of_eval fun j => ?_
  unfold matrixRead
  exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _

private lemma inl_sum {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (z : Marks r ℝ) (j : Fin n) :
    ∑ u : Used a, row p q a j (some (.inl u)) * pick a z u =
      linear (gaps p q) (pathMarks (a j) z) := by
  unfold linear
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (⟨child (a j) i, child_mem_seen a j i⟩ : ↥(seen a i)) ?_]
  · simp [row, pick, pathMarks]
  · rintro ⟨x, hx⟩ hne
    have hne' : x ≠ child (a j) i := fun h => hne (Subtype.ext h)
    simp [row, pick, hne']

private lemma inr_sum {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (e : Fin n → ℝ) (j : Fin n) :
    ∑ k : Fin n, row p q a j (some (.inr k)) * e k = Real.sqrt (lastVar p q) * e j := by
  rw [Fintype.sum_eq_single j ?_]
  · simp [row]
  · intro k hk
    simp [row, hk]

private lemma read_eq {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (v : ℝ × Marks r ℝ × (Fin n → ℝ)) (j : Fin n) :
    matrixRead p q a (pack a v) j = observation p q v.1 v.2.1 a v.2.2 j := by
  have hsplit : ∑ k : Columns a, row p q a j k * pack a v k =
      row p q a j none * pack a v none +
        (∑ u : Used a, row p q a j (some (.inl u)) * pick a v.2.1 u +
          ∑ k : Fin n, row p q a j (some (.inr k)) * v.2.2 k) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    rfl
  unfold matrixRead observation readout
  rw [hsplit, inl_sum, inr_sum]
  simp only [row, pack]
  ring

public theorem ReadRows : Parisi.FiniteRecursion.ReadRowsStatement := by
  unfold Parisi.FiniteRecursion.ReadRowsStatement
  intro p r n q a
  exact ⟨measurable_matrixRead p q a, fun v => funext fun j => read_eq p q a v j⟩

end Parisi.FiniteRecursion.Proofs
