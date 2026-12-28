module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.Spatial Parisi.PC

private lemma pce_mono_nonneg {ι : Type} [Fintype ι] (β : ι → ℕ) (y : ι → ℝ)
    (h : ∀ x, 0 ≤ y x) : 0 ≤ mono β y := by
  unfold mono
  exact Finset.prod_nonneg fun x _ => pow_nonneg (h x) _

private lemma pce_mono_expPoint (p : Parameters) (d : Dim) (L : Side)
    (B : Finset (Torus d L)) (e : Env d L) (y : B → ℝ) (β : B → ℕ) :
    mono β (expPoint p B e y) =
      tau d ^ (∑ x, β x) * mono β y * mono β (field p B e) := by
  unfold mono expPoint
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma pce_mono_le {d : Dim} {L : Side} (B : Finset (Torus d L)) (y : B → ℝ) (β : B → ℕ)
    (hy : ∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) :
    mono β y ≤ ((B.card:ℝ)+1) ^ (∑ x, β x) := by
  unfold mono
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro x _
    exact pow_nonneg (le_trans zero_le_one ((hy x).1)) _
  · intro x _
    exact pow_le_pow_left₀ (le_trans zero_le_one ((hy x).1)) (hy x).2 _

public theorem PCExpEvaluate : Parisi.PCExpEvaluateStatement := by
  unfold Parisi.PCExpEvaluateStatement
  intro p d L B e y β
  refine ⟨pce_mono_expPoint p d L B e y β, ?_⟩
  intro hy
  rw [pce_mono_expPoint]
  have hτ : 0 ≤ tau d := (Real.exp_pos _).le
  have hF : 0 ≤ mono β (field p B e) :=
    pce_mono_nonneg β _ (fun x => by unfold field; exact (Real.exp_pos _).le)
  have hM : 0 ≤ mono β y :=
    pce_mono_nonneg β y (fun x => le_trans zero_le_one ((hy x).1))
  have hS : 0 ≤ tau d ^ (∑ x, β x) := pow_nonneg hτ _
  have hup : mono β y ≤ ((B.card:ℝ)+1) ^ (∑ x, β x) := pce_mono_le B y β hy
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hS hM) hF), mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hS) hF

end Parisi.PinCoefficients.Proofs
