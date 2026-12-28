module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

open MeasureTheory Parisi Parisi.Local

private lemma fourier_cont (p : Parameters) (ω : ℝ) :
    Continuous (fun x : ℝ => fourier p ω x) := by
  unfold fourier
  fun_prop

private lemma readOff_cont {n : ℕ} (F : Parisi.Local.Test n) (hF : Continuous F) :
    Continuous (fun Q : ℕ → ℕ → ℝ => readOff F Q) := by
  unfold readOff
  refine hF.comp (continuous_pi fun i => ?_)
  exact (continuous_apply (i.val.2.val)).comp (continuous_apply (i.val.1.val))

private lemma word_cont (p : Parameters) (n : ℕ) (ω : ℝ) :
    Continuous (fun Q : ℕ → ℕ → ℝ =>
      (∑ j ∈ Finset.Ico 1 n, fourier p ω (Q 0 j)) - (n : ℂ) * fourier p ω (Q 0 n)) := by
  have hz : ∀ j : ℕ, Continuous (fun Q : ℕ → ℕ → ℝ => fourier p ω (Q 0 j)) := fun j =>
    (fourier_cont p ω).comp ((continuous_apply j).comp (continuous_apply 0))
  exact (continuous_finsetSum _ fun j _ => hz j).sub (continuous_const.mul (hz n))

public theorem RegSign : Parisi.RegSignStatement := by
  intro p C s n F ω hF hLaw
  let g : (ℕ → ℕ → ℝ) → ℂ := fun Q =>
    (↑(readOff F Q) - ↑(lawMean (regMinus p s) F)) *
      ((∑ j ∈ Finset.Ico 1 n, fourier p ω (Q 0 j)) - (n : ℂ) * fourier p ω (Q 0 n))
  have hg : Continuous g :=
    ((Complex.continuous_ofReal.comp (readOff_cont F hF)).sub continuous_const).mul
      (word_cont p n ω)
  have hL := (hLaw g hg).2.2
  have h1 : regSpinMean (regPlain p s) (regSpinGG p s F ω (regLambda p s F)) =
      regSpinMean (regPlain p s) (fun τ => g (regR s τ)) := rfl
  have h2 : -ggError p (regMinus p s) F ω =
      ∫ R, g (regBoxRead (C := C) R) ∂(regMinus p s).toMeasure := by
    unfold ggError
    rw [← integral_neg]
    congr 1
    funext R
    have hB : regBoxRead (C := C) R = fun a b => (R a b).val := rfl
    simp only [g, hB, Complex.ofReal_sub]
    ring
  rw [h1, ← hL, h2]

end Parisi.Regression.Proofs
