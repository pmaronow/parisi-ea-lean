module
public import Parisi.WindowWeights.Statements.Weights

namespace Parisi.WindowWeights.Proofs

open Parisi

private lemma window_card_pos {V : Type} (A : Window V) :
    (0 : ℝ) < (A.val.card : ℝ) := by
  have h : 0 < A.val.card := Finset.card_pos.mpr A.property
  exact_mod_cast h

private lemma window_card_ne {V : Type} (A : Window V) :
    (A.val.card : ℝ) ≠ 0 :=
  ne_of_gt (window_card_pos A)

private lemma wwUniform_nonneg {V : Type} [DecidableEq V] (A : Window V) (y : V) :
    0 ≤ wwUniform A y := by
  unfold wwUniform
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_refl _

private lemma sum_indicator_const {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (c : ℝ) :
    (∑ y, (if y ∈ A then c else 0)) = (A.card : ℝ) * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private lemma wwUniform_sum {V : Type} [Fintype V] [DecidableEq V] (A : Window V) :
    (∑ y, wwUniform A y) = 1 := by
  unfold wwUniform
  rw [sum_indicator_const, mul_inv_cancel₀ (window_card_ne A)]

private lemma wwUniform_sq {V : Type} [DecidableEq V] (A : Window V) (y : V) :
    wwUniform A y ^ 2 = (if y ∈ A.val then ((A.val.card : ℝ)⁻¹) ^ 2 else 0) := by
  unfold wwUniform
  split_ifs <;> norm_num

private lemma wwUniform_sq_sum {V : Type} [Fintype V] [DecidableEq V] (A : Window V) :
    (∑ y, wwUniform A y ^ 2) = 1 / (A.val.card : ℝ) := by
  have hc : (A.val.card : ℝ) ≠ 0 := window_card_ne A
  simp only [wwUniform_sq]
  rw [sum_indicator_const, one_div, sq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

public theorem wwWindowMass : Parisi.wwWindowMassStatement := by
  intro V _ _ A
  refine ⟨fun y => wwUniform_nonneg A y, wwUniform_sum A, wwUniform_sq_sum A⟩

end Parisi.WindowWeights.Proofs
