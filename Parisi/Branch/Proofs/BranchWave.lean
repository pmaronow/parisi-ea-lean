module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private lemma norm_phase_eq_one (ω x : ℝ) : ‖Parisi.Local.phase ω x‖ = 1 := by
  unfold Parisi.Local.phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma wave_sub_eq (k : ℝ → ℝ) (ω a b c d : ℝ) :
    Parisi.Branch.wave k ω a b - Parisi.Branch.wave k ω c d =
      ((k a - k c : ℝ) : ℂ) * Parisi.Local.phase ω b +
        (k c : ℂ) * (Parisi.Local.phase ω b - Parisi.Local.phase ω d) := by
  unfold Parisi.Branch.wave
  push_cast
  ring

private lemma norm_wave_sub_le (k : ℝ → ℝ) (R L ω a b c d : ℝ) (hR : 0 ≤ R)
    (hk : ∀ h, |k h| ≤ R) (hL : ∀ h j, |k h - k j| ≤ L * |h - j|)
    (hph : ∀ u v, ‖Parisi.Local.phase ω u - Parisi.Local.phase ω v‖ ≤ |ω| * |u - v|) :
    ‖Parisi.Branch.wave k ω a b - Parisi.Branch.wave k ω c d‖ ≤
      L * |a - c| + R * (|ω| * |b - d|) := by
  rw [wave_sub_eq]
  have h1 : ‖((k a - k c : ℝ) : ℂ) * Parisi.Local.phase ω b‖ = |k a - k c| := by
    rw [norm_mul, norm_phase_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(k c : ℂ) * (Parisi.Local.phase ω b - Parisi.Local.phase ω d)‖ ≤
      R * (|ω| * |b - d|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hk c) (hph b d) (norm_nonneg _) hR
  have h3 := hL a c
  calc ‖((k a - k c : ℝ) : ℂ) * Parisi.Local.phase ω b +
        (k c : ℂ) * (Parisi.Local.phase ω b - Parisi.Local.phase ω d)‖
      ≤ ‖((k a - k c : ℝ) : ℂ) * Parisi.Local.phase ω b‖ +
          ‖(k c : ℂ) * (Parisi.Local.phase ω b - Parisi.Local.phase ω d)‖ := norm_add_le _ _
    _ ≤ |k a - k c| + R * (|ω| * |b - d|) := by
        rw [h1]
        exact add_le_add (le_refl _) h2
    _ ≤ L * |a - c| + R * (|ω| * |b - d|) := by linarith

public theorem BranchWave : Parisi.BranchWaveStatement := by
  intro k R L ω hk hL hkL hph
  unfold Parisi.Branch.bounded at hk
  obtain ⟨hR, _, hbd⟩ := hk
  have hw : 0 ≤ |ω| := abs_nonneg ω
  have hS : 0 ≤ L + R * |ω| := add_nonneg hL (mul_nonneg hR hw)
  unfold Parisi.Branch.lipPair
  refine ⟨2 * (L + R * |ω|), by linarith, ?_⟩
  intro a b c d
  have hn := norm_wave_sub_le k R L ω a b c d hR hbd hkL hph
  have hT : 0 ≤ L * |a - c| + R * (|ω| * |b - d|) :=
    add_nonneg (mul_nonneg hL (abs_nonneg _))
      (mul_nonneg hR (mul_nonneg hw (abs_nonneg _)))
  have hsq : ‖Parisi.Branch.wave k ω a b - Parisi.Branch.wave k ω c d‖ ^ 2 ≤
      (L * |a - c| + R * (|ω| * |b - d|)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hT).mpr hn
  have hA : |a - c| ^ 2 = (a - c) ^ 2 := sq_abs _
  have hB : |b - d| ^ 2 = (b - d) ^ 2 := sq_abs _
  have h1 : (L * |a - c| + R * (|ω| * |b - d|)) ^ 2 ≤
      2 * (L ^ 2 * |a - c| ^ 2) + 2 * (R ^ 2 * |ω| ^ 2 * |b - d| ^ 2) := by
    nlinarith [sq_nonneg (L * |a - c| - R * (|ω| * |b - d|))]
  have h2 : L ^ 2 ≤ (L + R * |ω|) ^ 2 := by
    nlinarith [mul_nonneg hL (mul_nonneg hR hw), sq_nonneg (R * |ω|)]
  have h3 : R ^ 2 * |ω| ^ 2 ≤ (L + R * |ω|) ^ 2 := by
    nlinarith [mul_nonneg hL (mul_nonneg hR hw), sq_nonneg L]
  have h5 : L ^ 2 * |a - c| ^ 2 ≤ (L + R * |ω|) ^ 2 * |a - c| ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h6 : R ^ 2 * |ω| ^ 2 * |b - d| ^ 2 ≤ (L + R * |ω|) ^ 2 * |b - d| ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h7 : 0 ≤ (L + R * |ω|) ^ 2 * (|a - c| ^ 2 + |b - d| ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← hA, ← hB]
  nlinarith [hsq, h1, h5, h6, h7]

end Parisi.Branch.Proofs
