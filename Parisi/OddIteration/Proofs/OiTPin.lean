module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma first_abs {d : Dim} {L : Side} {n : ℕ} {z : Test d L}
    (hz : First n z) : First n (fun σ => |z σ|) := by
  intro σ τ h
  dsimp only
  rw [hz σ τ h]

private lemma first_mul {d : Dim} {L : Side} {n : ℕ} {f z : Test d L}
    (hf : First n f) (hz : First n z) : First n (fun σ => f σ * z σ) := by
  intro σ τ h
  dsimp only
  rw [hf σ τ h, hz σ τ h]

private lemma abs_mul_le_abs_of_unit {d : Dim} {L : Side} {f z : Test d L}
    (hf : ∀ σ, |f σ| ≤ 1) (σ : Config d L) : |f σ * z σ| ≤ |z σ| := by
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_right (hf σ) (abs_nonneg (z σ))
  rwa [one_mul] at h

private lemma budget_nonneg' (d : Dim) (D : ℝ) (m : ℕ) : 0 ≤ budget d D m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

public theorem OiTPin : Parisi.oiTPinStatement := by
  unfold Parisi.oiTPinStatement
  intro hdom p d L haux i B C D A m n f z M hpin hf hz hbound hzM
  unfold Parisi.oiExpectDomStatement at hdom
  unfold pinSumFacts at hpin
  obtain ⟨hB, -, -, -⟩ := hpin

  have h1 : |expect p i B (fun σ => f σ * z σ)| ≤ expect p i B (fun σ => |z σ|) :=
    hdom p d L haux i B n (fun σ => f σ * z σ) (fun σ => |z σ|)
      (first_mul hf hz) (first_abs hz) (fun σ => abs_mul_le_abs_of_unit hbound σ)

  have h2 : expect p i B (fun σ => |z σ|) ≤ budget d D m * expect p i ∅ (fun σ => |z σ|) :=
    hB (fun σ => |z σ|) (first_abs hz) (fun σ => abs_nonneg (z σ))
  exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hzM (budget_nonneg' d D m)))

end Parisi.OddIteration.Proofs
