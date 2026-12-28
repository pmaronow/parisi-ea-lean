module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

public theorem PCGridEighth : Parisi.PCGridEighthStatement := by
  intro d L a
  dsimp only
  intro hyp
  obtain ⟨hint, heq⟩ := hyp

  have key : ∀ z, Parisi.PC.density a z ^ 8 =
      Real.exp (∑ c, 8 * a c * z c) * Real.exp (-(4 * ∑ c, a c ^ 2)) := by
    intro z
    unfold Parisi.PC.density
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have h1 : ∑ c, 8 * a c * z c = 8 * ∑ c, a c * z c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [h1]
    push_cast
    ring
  have hfun : (fun z => Parisi.PC.density a z ^ 8) =
      fun z => Real.exp (∑ c, 8 * a c * z c) * Real.exp (-(4 * ∑ c, a c ^ 2)) :=
    funext key

  have h2 : ∑ c, (8 * a c) ^ 2 = 64 * ∑ c, a c ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  refine ⟨?_, ?_, ?_⟩
  · unfold Parisi.PC.density
    fun_prop
  · rw [hfun]
    exact hint.mul_const _
  · rw [hfun, integral_mul_const, heq, ← Real.exp_add]
    congr 1
    rw [h2]
    ring

end Parisi.PinCoefficients.Proofs
