module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open Parisi Parisi.Local

private def offDiag (V : Type) [DecidableEq V] : Profile V :=
  fun i j => if i = j then 0 else 1

private lemma offDiag_valid (V : Type) [DecidableEq V] : ValidProfile (offDiag V) := by
  unfold ValidProfile
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · simp only [offDiag]
    by_cases h : x = y
    · subst h; rfl
    · simp [h, Ne.symm h]
  · simp only [offDiag]
    split_ifs <;> norm_num
  · simp [offDiag]

private lemma row_offDiag (V : Type) [Fintype V] [DecidableEq V] (i : V) :
    row (offDiag V) i = (Fintype.card V : ℝ) - 1 := by
  have hsplit : ∀ j : V, (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0) :=
    fun j => by split_ifs <;> norm_num
  simp only [row, offDiag, hsplit, Finset.sum_sub_distrib, Fintype.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma mean_row_offDiag (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    mean (row (offDiag V)) = (Fintype.card V : ℝ) - 1 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [mean, row_offDiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma sum_retained_offDiag (V : Type) [DecidableEq V] (s : Finset V) (i : s) :
    ∑ j : s, (if (i : V) = (j : V) then (0 : ℝ) else 1) = (s.card : ℝ) - 1 := by
  have hsplit : ∀ j : s, (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0) :=
    fun j => by split_ifs <;> norm_num
  simp only [Subtype.coe_inj, hsplit, Finset.sum_sub_distrib, Fintype.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

private lemma row_retained_offDiag (V : Type) [Fintype V] [DecidableEq V] (α : ℝ)
    (s : Finset V) (i : s) :
    row (retained (offDiag V) α s) i = ((s.card : ℝ) - 1) / α := by
  simp only [row, retained, offDiag]
  rw [← Finset.sum_div, sum_retained_offDiag]

private lemma mean_retained_offDiag (V : Type) [Fintype V] [DecidableEq V] (α : ℝ)
    (s : Finset V) (hs : s.Nonempty) :
    mean (row (retained (offDiag V) α s)) = ((s.card : ℝ) - 1) / α := by
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast hs.card_pos.ne'
  simp only [mean, row_retained_offDiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]
  field_simp

public theorem nfComplete : Parisi.nfCompleteStatement := by
  unfold Parisi.nfCompleteStatement
  intro V hF hD hN
  exact ⟨offDiag V, offDiag_valid V, mean_row_offDiag V,
    fun α s hs => mean_retained_offDiag V α s hs⟩

end Parisi.NearFull.Proofs
