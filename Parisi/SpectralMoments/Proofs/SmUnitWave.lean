module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

private lemma stdAddChar_norm_one {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma wave_norm_one {d : Dim} {L : Side} (k s : Torus d L) :
    ‖wave k s‖ = 1 := by
  rw [wave, Complex.norm_prod]
  exact Finset.prod_eq_one fun i _ => stdAddChar_norm_one _

private lemma re_sq_add_im_sq_of_norm_one (w : ℂ) (hw : ‖w‖ = 1) :
    w.re * w.re + w.im * w.im = 1 := by
  have h := Complex.sq_norm w
  rw [hw, one_pow, Complex.normSq_apply] at h
  linarith

public theorem SmUnitWave : Parisi.SmUnitWaveStatement := by
  unfold Parisi.SmUnitWaveStatement
  intro d L k s
  show ‖1 - wave k s‖ ^ 2 = 2 * (1 - (wave k s).re) ∧ 2 * (1 - (wave k s).re) ≤ 4
  have hw : ‖wave k s‖ = 1 := wave_norm_one k s
  have hn : (wave k s).re * (wave k s).re + (wave k s).im * (wave k s).im = 1 :=
    re_sq_add_im_sq_of_norm_one _ hw
  have hre : |(wave k s).re| ≤ 1 := by
    have h := Complex.abs_re_le_norm (wave k s)
    rw [hw] at h
    exact h
  have hlo : -1 ≤ (wave k s).re := (abs_le.mp hre).1
  refine ⟨?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination hn
  · linarith

end Parisi.SpectralMoments.Proofs
