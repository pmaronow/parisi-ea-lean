module
public import Parisi.AuxPath.Statements.Tilt

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma exp_centered_eq (m M x : ℝ) (hm : m ≠ 0) (hM : 0 < M) :
    Real.exp (m * (x - Real.log M / m)) = Real.exp (m * x) / M := by
  have hmlog : m * (Real.log M / m) = Real.log M := by
    field_simp
  rw [mul_sub, hmlog, Real.exp_sub, Real.exp_log hM]

public theorem auxPathNormalize : Parisi.auxPathNormalizeStatement := by
  unfold Parisi.auxPathNormalizeStatement
  intro A _ μ m f hm hreg
  unfold Parisi.AuxPath.regular at hreg
  obtain ⟨_, hint⟩ := hreg
  have hmass : 0 < Parisi.AuxPath.mass μ m f := by
    unfold Parisi.AuxPath.mass
    exact integral_exp_pos hint
  have hdens : ∀ y, Real.exp (m * (f y - Parisi.AuxPath.logMean μ m f))
      = Real.exp (m * f y) / Parisi.AuxPath.mass μ m f := by
    intro y
    unfold Parisi.AuxPath.logMean
    exact exp_centered_eq m _ (f y) hm.ne' hmass
  have hfun : (fun y => Real.exp (m * (f y - Parisi.AuxPath.logMean μ m f)))
      = fun y => Real.exp (m * f y) / Parisi.AuxPath.mass μ m f :=
    funext hdens
  have hnum : ∀ g : A → ℝ, Parisi.AuxPath.tilt μ m f g
      = Parisi.AuxPath.numerator μ m f g / Parisi.AuxPath.mass μ m f := by
    intro g
    unfold Parisi.AuxPath.tilt Parisi.AuxPath.numerator
    have hg : (fun y => Real.exp (m * (f y - Parisi.AuxPath.logMean μ m f)) * g y)
        = fun y => Real.exp (m * f y) * g y / Parisi.AuxPath.mass μ m f := by
      funext y
      rw [hdens y]
      ring
    rw [hg, integral_div]
  unfold Parisi.AuxPath.normalized
  refine ⟨hmass, ?_, ?_, hnum⟩
  · rw [hfun]
    exact hint.div_const _
  · rw [hnum]
    have h1 : Parisi.AuxPath.numerator μ m f (fun _ => 1) = Parisi.AuxPath.mass μ m f := by
      unfold Parisi.AuxPath.numerator Parisi.AuxPath.mass
      simp
    rw [h1, div_self hmass.ne']

end Parisi.AuxPath.Proofs
