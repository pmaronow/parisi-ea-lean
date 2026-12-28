module
public import Parisi.CascadeMarking.Statements.Moments

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory Parisi.Cascade

private theorem pointwise_bound (a u : ℝ) :
    2 * a ≤ Real.exp u + a ^ 2 * Real.exp (-u) := by
  have hf : 0 < Real.exp u := Real.exp_pos u
  have hg : Real.exp (-u) * Real.exp u = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ hf.ne']
  have key : Real.exp u * (Real.exp u + a ^ 2 * Real.exp (-u) - 2 * a)
      = (Real.exp u - a) ^ 2 := by
    linear_combination a ^ 2 * hg
  nlinarith [key, sq_nonneg (Real.exp u - a), hf]

private theorem inv_le_of_mul_le (a b : ℝ) (ha : 0 < a) (h1 : a ≤ a ^ 2 * b) :
    a⁻¹ ≤ b := by
  have h2 : a * 1 ≤ a * (a * b) := by
    have e : a * (a * b) = a ^ 2 * b := by ring
    rw [e, mul_one]
    exact h1
  have h3 : 1 ≤ a * b := le_of_mul_le_mul_left h2 ha
  calc a⁻¹ ≤ a⁻¹ * (a * b) := le_mul_of_one_le_right (inv_nonneg.mpr ha.le) h3
    _ = b := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

public theorem Inverse : Parisi.CascadeMarking.InverseStatement := by
  unfold Parisi.CascadeMarking.InverseStatement
  intro r T X p hX hXn
  have hX' := hX
  have hXn' := hXn
  unfold Parisi.CascadeMarking.GoodSection at hX' hXn'
  obtain ⟨hfi, ha⟩ := hX'
  obtain ⟨hgi, -⟩ := hXn'

  have hA : markedSum X p.1 p.2
      = ∫ α, Real.exp (X (pathMarks α p.2)) ∂p.1.toMeasure := rfl
  have hB : markedSum (-X) p.1 p.2
      = ∫ α, Real.exp ((-X) (pathMarks α p.2)) ∂p.1.toMeasure := rfl

  have hpt : ∀ α : Branches r,
      2 * markedSum X p.1 p.2
        ≤ Real.exp (X (pathMarks α p.2))
          + markedSum X p.1 p.2 ^ 2 * Real.exp ((-X) (pathMarks α p.2)) :=
    fun α => pointwise_bound _ _
  have hint : ∫ _α, 2 * markedSum X p.1 p.2 ∂p.1.toMeasure
      ≤ ∫ α, (Real.exp (X (pathMarks α p.2))
          + markedSum X p.1 p.2 ^ 2 * Real.exp ((-X) (pathMarks α p.2)))
          ∂p.1.toMeasure :=
    integral_mono (integrable_const _) (hfi.add (hgi.const_mul _)) hpt
  have hL : ∫ _α, 2 * markedSum X p.1 p.2 ∂p.1.toMeasure = 2 * markedSum X p.1 p.2 := by
    simp
  have hR : ∫ α, (Real.exp (X (pathMarks α p.2))
          + markedSum X p.1 p.2 ^ 2 * Real.exp ((-X) (pathMarks α p.2)))
          ∂p.1.toMeasure
      = markedSum X p.1 p.2 + markedSum X p.1 p.2 ^ 2 * markedSum (-X) p.1 p.2 := by
    rw [integral_add hfi (hgi.const_mul _), integral_const_mul, hA, hB]
  have h1 : markedSum X p.1 p.2 ≤ markedSum X p.1 p.2 ^ 2 * markedSum (-X) p.1 p.2 := by
    rw [hL, hR] at hint
    linarith
  exact inv_le_of_mul_le _ _ ha h1

end Parisi.CascadeMarking.Proofs
