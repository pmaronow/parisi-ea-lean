module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open scoped Classical

private lemma nonemptyPart_card_le (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) :
    Fintype.card (Parisi.PC.NonemptyPart B) ≤ 2 ^ B.card := by
  have h : Fintype.card (Parisi.PC.NonemptyPart B) ≤ Fintype.card B.powerset :=
    Fintype.card_le_of_injective
      (fun A => (⟨A.1, Finset.mem_powerset.mpr A.2.1⟩ : B.powerset))
      (by
        intro A A' hA
        simp only [Subtype.mk.injEq] at hA
        exact Subtype.ext hA)
  rw [Fintype.card_coe, Finset.card_powerset] at h
  exact h

private lemma sum_one_expList (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (j : ℕ) :
    (∑ _D : Parisi.PC.ExpList B j, (1:ℝ)) =
      ((Fintype.card (Parisi.PC.NonemptyPart B) ^ j : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin]

private lemma sum_powerset_expList (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (j : ℕ) :
    (∑ _A ∈ B.powerset, ∑ _D : Parisi.PC.ExpList B j, (1:ℝ)) =
      ((2 ^ B.card * Fintype.card (Parisi.PC.NonemptyPart B) ^ j : ℕ) : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, sum_one_expList]
  push_cast
  ring

private lemma nat_count_bound (b N q : ℕ) (hN : N ≤ 2 ^ b) :
    (∑ j ∈ Finset.range (q+1), 2 ^ b * N ^ j) + N ^ (q+1) ≤
      (q + 2) * 2 ^ (b * (q + 2)) := by
  have hterm : ∀ j ∈ Finset.range (q+1), 2 ^ b * N ^ j ≤ 2 ^ (b * (q + 2)) := by
    intro j hj
    have hjq : j ≤ q := by
      have := Finset.mem_range.mp hj
      omega
    have hbj : b * j ≤ b * q := Nat.mul_le_mul_left b hjq
    have hbq : b * (q + 2) = b * q + 2 * b := by ring
    calc 2 ^ b * N ^ j ≤ 2 ^ b * (2 ^ b) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN j)
      _ = 2 ^ (b + b * j) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (b * (q + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlast : N ^ (q+1) ≤ 2 ^ (b * (q + 2)) := by
    have hb : b * (q + 1) ≤ b * (q + 2) := Nat.mul_le_mul_left b (by omega)
    calc N ^ (q+1) ≤ (2 ^ b) ^ (q+1) := Nat.pow_le_pow_left hN _
      _ = 2 ^ (b * (q+1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (b * (q + 2)) := Nat.pow_le_pow_right (by norm_num) hb
  have hsum : (∑ j ∈ Finset.range (q+1), 2 ^ b * N ^ j) ≤
      ∑ _j ∈ Finset.range (q+1), 2 ^ (b * (q + 2)) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  nlinarith [hsum, hlast]

private lemma expCard_eq_nat (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (q : ℕ) :
    Parisi.PC.expCard B q =
      (((∑ j ∈ Finset.range (q+1), 2 ^ B.card * Fintype.card (Parisi.PC.NonemptyPart B) ^ j)
        + Fintype.card (Parisi.PC.NonemptyPart B) ^ (q+1) : ℕ) : ℝ) := by
  unfold Parisi.PC.expCard
  rw [Finset.sum_congr rfl (fun j _ => sum_powerset_expList d L B j), sum_one_expList]
  push_cast
  rfl

public theorem PCExpCardinal : Parisi.PCExpCardinalStatement := by
  unfold Parisi.PCExpCardinalStatement
  intro d L B q
  have hN := nonemptyPart_card_le d L B
  have hnat := nat_count_bound B.card (Fintype.card (Parisi.PC.NonemptyPart B)) q hN
  rw [expCard_eq_nat]
  unfold Parisi.PC.count
  exact_mod_cast hnat

end Parisi.PinCoefficients.Proofs
