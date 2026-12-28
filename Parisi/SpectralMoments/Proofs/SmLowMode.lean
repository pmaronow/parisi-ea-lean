module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

private theorem smMode_eq_lam_sq {d : Dim} {L : Side} (v : Vec d L) (k s : Torus d L)
    (hS : SpectrumFacts d L) :
    smMode v k = lam k ^ 2 * ‖ft v k‖ ^ 2 := by
  have h := (hS.2.2.1 v k s).1
  simp only [smMode]
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem abs_lam_le_eta {d : Dim} {L : Side} (k : Torus d L)
    (hk : k ∉ highModes d L) : |lam k| ≤ eta d := by
  by_contra h
  have hmem : k ∈ highModes d L := by
    unfold highModes
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h⟩
  exact hk hmem

private theorem lam_sq_le_eta_sq {d : Dim} {L : Side} (k : Torus d L)
    (hk : k ∉ highModes d L) : lam k ^ 2 ≤ eta d ^ 2 := by
  have hlam := abs_lam_le_eta k hk
  nlinarith [sq_abs (lam k), abs_nonneg (lam k), mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr hlam),
    mul_nonneg (sub_nonneg.mpr hlam) (abs_nonneg (lam k))]

public theorem SmLowMode : Parisi.SmLowModeStatement := by
  unfold Parisi.SmLowModeStatement
  intro d L hS v k s hk hosc
  have hmode := smMode_eq_lam_sq v k s hS
  have h2 := lam_sq_le_eta_sq k hk
  have hn : 0 ≤ ‖ft v k‖ ^ 2 := sq_nonneg _
  have hX : 0 ≤ lam k ^ 2 * ‖ft v k‖ ^ 2 := mul_nonneg (sq_nonneg _) hn
  rw [hmode]
  calc smOsc k s * (lam k ^ 2 * ‖ft v k‖ ^ 2)
      ≤ 4 * (lam k ^ 2 * ‖ft v k‖ ^ 2) := mul_le_mul_of_nonneg_right hosc hX
    _ ≤ 4 * (eta d ^ 2 * ‖ft v k‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 hn
    _ = 4 * eta d ^ 2 * ‖ft v k‖ ^ 2 := by ring

end Parisi.SpectralMoments.Proofs
