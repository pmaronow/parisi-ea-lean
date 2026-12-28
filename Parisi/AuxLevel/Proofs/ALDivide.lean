module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

private lemma al_divide_key (c r u v : ℝ) (hc : c ≠ 0) :
    c * (v / r + u / c) = c / r * v + u := by
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  simp only [div_eq_mul_inv]
  linear_combination u * hcc

public theorem ALDivide : Parisi.ALDivideStatement := by
  intro c r u v t j k hc h
  have hc' : c ≠ 0 := ne_of_gt hc
  have e := al_divide_key c r u v hc'
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte] at h ⊢
    apply mul_left_cancel₀ hc'
    rw [e]
    linear_combination -h
  · simp only [hjk, ↓reduceIte] at h ⊢
    apply mul_left_cancel₀ hc'
    rw [e]
    linear_combination -h

end Parisi.AuxLevel.Proofs
