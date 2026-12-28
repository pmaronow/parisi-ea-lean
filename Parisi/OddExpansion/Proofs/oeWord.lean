module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

open Parisi

private lemma oeWord_base_ge (c : ℝ) (n m : ℕ) (hc : 0 < c) (hn : 1 ≤ n) :
    16 ≤ 16 * (c + 1) * ((n + m : ℕ) : ℝ) := by
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have ha : (1:ℝ) ≤ ((n + m : ℕ) : ℝ) := by push_cast; linarith
  have hc1 : (1:ℝ) ≤ c + 1 := by linarith
  have h1 : (1:ℝ) ≤ (c + 1) * ((n + m : ℕ) : ℝ) := by nlinarith
  have h2 : 16 * (c + 1) * ((n + m : ℕ) : ℝ) = 16 * ((c + 1) * ((n + m : ℕ) : ℝ)) := by ring
  rw [h2]
  linarith

private lemma oeWord_part1 (c : ℝ) (n m : ℕ) (hc : 0 < c) (hm : 4 ≤ m) :
    16 * Parisi.Spatial.wordCost c n m ≤ Parisi.Spatial.wordCost (Parisi.oeCost c) n m := by
  unfold Parisi.Spatial.wordCost Parisi.oeCost
  have ha0 : (0:ℝ) ≤ ((n + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk : 4 * m ≠ 0 := by omega
  have hmono : 16 * c * ((n + m : ℕ) : ℝ) ≤ 16 * (c + 1) * ((n + m : ℕ) : ℝ) := by
    nlinarith
  have hnn : (0:ℝ) ≤ 16 * c * ((n + m : ℕ) : ℝ) := by
    have : (0:ℝ) ≤ c * ((n + m : ℕ) : ℝ) := mul_nonneg hc.le ha0
    nlinarith
  have hpow : (16 * c * ((n + m : ℕ) : ℝ)) ^ (4 * m)
      ≤ (16 * (c + 1) * ((n + m : ℕ) : ℝ)) ^ (4 * m) :=
    pow_le_pow_left₀ hnn hmono _
  have hsplit : (16 * c * ((n + m : ℕ) : ℝ)) ^ (4 * m)
      = (16:ℝ) ^ (4 * m) * (c * ((n + m : ℕ) : ℝ)) ^ (4 * m) := by
    rw [← mul_pow]
    congr 1
    ring
  have h16 : (16:ℝ) ≤ (16:ℝ) ^ (4 * m) := le_self_pow₀ (by norm_num) hk
  have hca : (0:ℝ) ≤ (c * ((n + m : ℕ) : ℝ)) ^ (4 * m) :=
    pow_nonneg (mul_nonneg hc.le ha0) _
  calc 16 * (c * ((n + m : ℕ) : ℝ)) ^ (4 * m)
      ≤ (16:ℝ) ^ (4 * m) * (c * ((n + m : ℕ) : ℝ)) ^ (4 * m) :=
        mul_le_mul_of_nonneg_right h16 hca
    _ = (16 * c * ((n + m : ℕ) : ℝ)) ^ (4 * m) := hsplit.symm
    _ ≤ (16 * (c + 1) * ((n + m : ℕ) : ℝ)) ^ (4 * m) := hpow

private lemma oeWord_part2 (c : ℝ) (n m : ℕ) (hc : 0 < c) (hn : 1 ≤ n) (hm : 4 ≤ m) :
    (16:ℝ) ≤ Parisi.Spatial.wordCost (Parisi.oeCost c) n m := by
  unfold Parisi.Spatial.wordCost Parisi.oeCost
  have hk : 4 * m ≠ 0 := by omega
  have hbase := oeWord_base_ge c n m hc hn
  calc (16:ℝ) ≤ 16 * (c + 1) * ((n + m : ℕ) : ℝ) := hbase
    _ ≤ (16 * (c + 1) * ((n + m : ℕ) : ℝ)) ^ (4 * m) :=
        le_self_pow₀ (by linarith) hk

private lemma oeWord_part3 (c : ℝ) (n m : ℕ) (hc : 0 < c) (hn : 1 ≤ n) (hm : 4 ≤ m) :
    (2:ℝ) ^ (4 * m + 2) ≤ Parisi.Spatial.wordCost (Parisi.oeCost c) n m := by
  unfold Parisi.Spatial.wordCost Parisi.oeCost
  have hbase := oeWord_base_ge c n m hc hn
  have h1 : (2:ℝ) ^ (4 * m + 2) ≤ (2:ℝ) ^ (4 * (4 * m)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2:ℝ) ^ (4 * (4 * m)) = (16:ℝ) ^ (4 * m) := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
  have h3 : (16:ℝ) ^ (4 * m) ≤ (16 * (c + 1) * ((n + m : ℕ) : ℝ)) ^ (4 * m) :=
    pow_le_pow_left₀ (by norm_num) hbase _
  calc (2:ℝ) ^ (4 * m + 2) ≤ (2:ℝ) ^ (4 * (4 * m)) := h1
    _ = (16:ℝ) ^ (4 * m) := h2
    _ ≤ (16 * (c + 1) * ((n + m : ℕ) : ℝ)) ^ (4 * m) := h3

public theorem oeWord : Parisi.oeWordStatement := by
  intro c n m hc hn hm
  dsimp only
  exact ⟨oeWord_part1 c n m hc hm, oeWord_part2 c n m hc hn hm,
    oeWord_part3 c n m hc hn hm⟩

end Parisi.OddExpansion.Proofs
