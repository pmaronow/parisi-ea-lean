module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

open Parisi

private lemma nf_sq_change (x r : ℝ) : (x - x / r) ^ 2 = x ^ 2 * (1 / r - 1) ^ 2 := by
  ring

private lemma nf_gone_nonneg {V : Type} [DecidableEq V] (s : Finset V) (i : V) :
    0 ≤ nfGone s i := by
  unfold nfGone
  split_ifs <;> norm_num

private lemma nf_both_retained {V : Type} [DecidableEq V] (p : Parameters)
    (K : Profile V) (α : ℝ) (s : Finset V) (hK : ValidProfile K) (i j : V)
    (hi : i ∈ s) (hj : j ∈ s) :
    nfDelta p K (Local.restored K α s) i j ≤
      p.t * K i j * (nfScale α + nfGone s i + nfGone s j) := by
  have hTK : 0 ≤ p.t * K i j := mul_nonneg p.ht.le (hK.2.1 i j)
  have hx : Real.sqrt (p.t * K i j) ^ 2 = p.t * K i j := Real.sq_sqrt hTK
  have hdiv : p.t * (K i j / α) = p.t * K i j / α := (mul_div_assoc _ _ _).symm
  have hB : Local.restored K α s i j = K i j / α := by
    simp [Local.restored, hi, hj]
  have hgi : nfGone s i = 0 := by simp [nfGone, hi]
  have hgj : nfGone s j = 0 := by simp [nfGone, hj]
  unfold nfDelta
  rw [hB, hdiv, Real.sqrt_div hTK, hgi, hgj, add_zero, add_zero, nfScale, nf_sq_change, hx]

private lemma nf_some_lost {V : Type} [DecidableEq V] (p : Parameters)
    (K : Profile V) (α : ℝ) (s : Finset V) (hK : ValidProfile K) (i j : V)
    (h : ¬ (i ∈ s ∧ j ∈ s)) :
    nfDelta p K (Local.restored K α s) i j ≤
      p.t * K i j * (nfScale α + nfGone s i + nfGone s j) := by
  have hTK : 0 ≤ p.t * K i j := mul_nonneg p.ht.le (hK.2.1 i j)
  have hx : Real.sqrt (p.t * K i j) ^ 2 = p.t * K i j := Real.sq_sqrt hTK
  have hB : Local.restored K α s i j = 0 := by
    simp [Local.restored, h]
  have hone : 1 ≤ nfGone s i + nfGone s j := by
    by_cases hi : i ∈ s
    · have hj : j ∉ s := fun hj => h ⟨hi, hj⟩
      have hgj : nfGone s j = 1 := by simp [nfGone, hj]
      have hgi : nfGone s i = 0 := by simp [nfGone, hi]
      rw [hgi, hgj]
      norm_num
    · have hgi : nfGone s i = 1 := by simp [nfGone, hi]
      have hgj : 0 ≤ nfGone s j := nf_gone_nonneg s j
      rw [hgi]
      linarith
  have hS : 0 ≤ nfScale α := by
    unfold nfScale
    exact sq_nonneg _
  have h1 : 1 ≤ nfScale α + nfGone s i + nfGone s j := by linarith
  unfold nfDelta
  rw [hB, mul_zero, Real.sqrt_zero, sub_zero, hx]
  exact le_mul_of_one_le_right hTK h1

public theorem nfCharge : Parisi.nfChargeStatement := by
  intro p V _ K α s hK _ i j
  by_cases h : i ∈ s ∧ j ∈ s
  · exact nf_both_retained p K α s hK i j h.1 h.2
  · exact nf_some_lost p K α s hK i j h

end Parisi.NearFull.Proofs
