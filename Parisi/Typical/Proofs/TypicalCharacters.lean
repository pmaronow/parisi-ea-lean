module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

private theorem fourier_zero (p : Parisi.Parameters) (x : ℝ) :
    Parisi.Local.fourier p 0 x = 1 := by
  unfold Parisi.Local.fourier
  simp

private theorem fourier_add (p : Parisi.Parameters) (a b x : ℝ) :
    Parisi.Local.fourier p (a + b) x =
      Parisi.Local.fourier p a x * Parisi.Local.fourier p b x := by
  unfold Parisi.Local.fourier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fourier_neg_eq_conj (p : Parisi.Parameters) (a x : ℝ) :
    Parisi.Local.fourier p (-a) x = starRingEnd ℂ (Parisi.Local.fourier p a x) := by
  unfold Parisi.Local.fourier
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

public theorem TypicalCharacters : Parisi.TypicalCharactersStatement := by
  unfold Parisi.TypicalCharactersStatement
  intro p
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [ContinuousMap.one_apply]
    exact fourier_zero p x.val
  · intro a b
    ext x
    rw [ContinuousMap.mul_apply]
    exact fourier_add p a b x.val
  · intro a
    ext x
    rw [ContinuousMap.star_apply]
    exact fourier_neg_eq_conj p a x.val

end Parisi.Typical.Proofs
