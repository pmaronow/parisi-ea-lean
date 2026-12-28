module
public import Parisi.Permutations.Statements.Average

namespace Parisi.Permutations.Proofs

open Parisi Parisi.Local

private lemma flat_row {V : Type} [Fintype V] [DecidableEq V] (A : Profile V)
    (hdiag : ∀ i, A i i = 0) (c : ℝ) (hconst : ∀ x y, x ≠ y → A x y = c) (x : V) :
    row A x = ((Fintype.card V : ℝ) - 1) * c := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hsplit : row A x = A x x + ∑ y ∈ Finset.univ.erase x, A x y := by
    unfold row
    rw [Finset.add_sum_erase Finset.univ (A x) (Finset.mem_univ x)]
  have hterm : ∑ y ∈ Finset.univ.erase x, A x y = ∑ y ∈ Finset.univ.erase x, c :=
    Finset.sum_congr rfl (fun y hy => hconst x y (Finset.ne_of_mem_erase hy).symm)
  rw [hsplit, hdiag x, zero_add, hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub hpos, Nat.cast_one]

public theorem PermFlatValue : Parisi.PermFlatValueStatement := by
  intro V _ _ A hcard hdiag hconst i j hij
  have hconst' : ∀ x y, x ≠ y → A x y = A i j :=
    fun x y hxy => hconst x y i j hxy hij
  have hN : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hNpos : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hmean : mean (row A) = ((Fintype.card V : ℝ) - 1) * A i j := by
    unfold mean
    rw [Finset.sum_congr rfl (fun x _ => flat_row A hdiag (A i j) hconst' x),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hN1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    exact this.ne'
  rw [hmean, mul_div_cancel_left₀ _ hN1]

end Parisi.Permutations.Proofs
