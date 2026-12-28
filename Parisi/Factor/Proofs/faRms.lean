module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

private lemma rowSq_nonneg' {V : Type} [Fintype V] (K : Parisi.Profile V) (i : V) :
    0 ≤ Parisi.Local.rowSq K i := by
  unfold Parisi.Local.rowSq
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma sum_sqrt_le_card_mul_sqrt_thin {V : Type} [Fintype V] [Nonempty V]
    (K : Parisi.Profile V) :
    (∑ i, Real.sqrt (Parisi.Local.rowSq K i)) ≤
      Fintype.card V * Real.sqrt (Parisi.Local.thin K) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := hN.ne'
  have hA : 0 ≤ ∑ i, Parisi.Local.rowSq K i :=
    Finset.sum_nonneg fun i _ => rowSq_nonneg' K i
  have hthin : Parisi.Local.thin K = (∑ i, Parisi.Local.rowSq K i) / Fintype.card V := rfl
  have hthin_nonneg : 0 ≤ Parisi.Local.thin K := by
    rw [hthin]
    exact div_nonneg hA hN.le
  have hsum : (∑ i, Parisi.Local.rowSq K i) = Fintype.card V * Parisi.Local.thin K := by
    rw [hthin]
    field_simp
  have hCS : (∑ i, Real.sqrt (Parisi.Local.rowSq K i)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ i, Parisi.Local.rowSq K i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun i => Real.sqrt (Parisi.Local.rowSq K i))
    simpa [Real.sq_sqrt, rowSq_nonneg', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      using h
  have hsq : (Fintype.card V * Real.sqrt (Parisi.Local.thin K)) ^ 2 =
      (Fintype.card V : ℝ) * ∑ i, Parisi.Local.rowSq K i := by
    rw [mul_pow, Real.sq_sqrt hthin_nonneg, hsum]
    ring
  have hL : 0 ≤ ∑ i, Real.sqrt (Parisi.Local.rowSq K i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hR : 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (Parisi.Local.thin K) := by
    positivity
  nlinarith [hCS, hsq, hL, hR]

public theorem faRms : Parisi.faRmsStatement := by
  unfold Parisi.faRmsStatement
  intro V _ _ K
  exact sum_sqrt_le_card_mul_sqrt_thin K

end Parisi.Factor.Proofs
