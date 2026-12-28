module
public import Parisi.Concentration.Statements.Smoothing

namespace Parisi.Concentration.Proofs

open Parisi Parisi.Local

private lemma clip_contract (k : ℕ) (a b : ℝ) :
    |min (max a (-(k : ℝ))) (k : ℝ) - min (max b (-(k : ℝ))) (k : ℝ)| ≤ |a - b| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_max_sub_max_le_abs _ _ _) ?_)
  rw [sub_self, abs_zero]
  exact abs_nonneg _

private lemma clip_zero (k : ℕ) :
    min (max (0 : ℝ) (-(k : ℝ))) (k : ℝ) = 0 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [max_eq_left (by linarith), min_eq_left hk]

private lemma clip_abs_le_abs (k : ℕ) (r : ℝ) :
    |min (max r (-(k : ℝ))) (k : ℝ)| ≤ |r| := by
  have h := clip_contract k r 0
  rw [clip_zero k, sub_zero, sub_zero] at h
  exact h

private lemma clip_abs_le_k (k : ℕ) (r : ℝ) :
    |min (max r (-(k : ℝ))) (k : ℝ)| ≤ (k : ℝ) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [abs_le]
  constructor
  · exact le_min (le_max_right _ _) (by linarith)
  · exact min_le_right _ _

public theorem ConcClip : Parisi.ConcClipStatement := by
  intro n f L hf k
  refine ⟨?_, ?_⟩
  · intro x y
    show (min (max (f x) (-(k : ℝ))) (k : ℝ) - min (max (f y) (-(k : ℝ))) (k : ℝ)) ^ 2 ≤
      L ^ 2 * sqNorm (x - y)
    have hc := clip_contract k (f x) (f y)
    have hsq : (min (max (f x) (-(k : ℝ))) (k : ℝ) - min (max (f y) (-(k : ℝ))) (k : ℝ)) ^ 2 ≤
        (f x - f y) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
      rwa [sq_abs, sq_abs] at h
    exact hsq.trans (hf x y)
  · intro x
    apply le_min
    · exact clip_abs_le_abs k (f x)
    · exact clip_abs_le_k k (f x)

end Parisi.Concentration.Proofs
