module
public import Parisi.Brascamp.Statements.Energy
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Parisi.Brascamp.Proofs

private theorem blInverse_core {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hH : H.PosDef)
    (hcurv : ∀ v : Fin n → ℝ, c * Parisi.Local.sqNorm v ≤ dotProduct v (H.mulVec v))
    (g : Fin n → ℝ) :
    0 ≤ dotProduct g (H⁻¹.mulVec g) ∧
      c * dotProduct g (H⁻¹.mulVec g) ≤ Parisi.Local.sqNorm g := by
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det (A := H)).mp hH.isUnit
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, H⁻¹.mulVec g = w := ⟨_, rfl⟩
  have hHw : H.mulVec w = g := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (h := hunit), Matrix.one_mulVec]
  rw [hw]

  have hcw : c * Parisi.Local.sqNorm w ≤ dotProduct g w := by
    have h := hcurv w
    rw [hHw, dotProduct_comm] at h
    exact h
  have hq : 0 ≤ Parisi.Local.sqNorm w := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have hcq : 0 ≤ c * Parisi.Local.sqNorm w := mul_nonneg hc.le hq

  have hc2 : c ^ 2 * Parisi.Local.sqNorm w ≤ c * dotProduct g w := by
    have h := mul_le_mul_of_nonneg_left hcw hc.le
    calc c ^ 2 * Parisi.Local.sqNorm w = c * (c * Parisi.Local.sqNorm w) := by ring
      _ ≤ c * dotProduct g w := h

  have hterm : ∑ i, 2 * c * (g i * w i) ≤ ∑ i, (g i ^ 2 + c ^ 2 * w i ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (g i - c * w i)]
  have e1 : ∑ i, 2 * c * (g i * w i) = 2 * c * dotProduct g w := by
    simp only [dotProduct, Finset.mul_sum]
  have e2 : ∑ i, (g i ^ 2 + c ^ 2 * w i ^ 2) = Parisi.Local.sqNorm g + c ^ 2 * Parisi.Local.sqNorm w := by
    unfold Parisi.Local.sqNorm
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [e1, e2] at hterm
  constructor
  · nlinarith [hcw, hcq]
  · nlinarith [hterm, hc2]

public theorem blInverse : Parisi.blInverseStatement := by
  unfold Parisi.blInverseStatement
  intro n H c hc hH hcurv g
  exact blInverse_core H c hc hH hcurv g

end Parisi.Brascamp.Proofs
