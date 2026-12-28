module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

private theorem caM_inv_le (hS : caSingleFlipStatement) (hR : caReciprocalStatement)
    (n : ℕ) (hn : 0 < n) (h : ℝ) (y : CaVec n) :
    (caM h y)⁻¹ ≤ caM h (-y) := by
  have hpos : ∀ i, 0 < caU h (y i) := fun i => (hS h (y i)).1
  have hB := (hR n hn (fun i => caU h (y i)) hpos).2
  have hsum : ∑ i, (caU h (y i))⁻¹ ≤ ∑ i, caU h ((-y) i) :=
    Finset.sum_le_sum fun i _ => (hS h (y i)).2
  have hmono : caAvg (fun i => (caU h (y i))⁻¹) ≤ caAvg (fun i => caU h ((-y) i)) := by
    unfold caAvg
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)
  exact le_trans hB hmono

private theorem caLog_sum_nonneg (hS : caSingleFlipStatement) (hR : caReciprocalStatement)
    (n : ℕ) (hn : 0 < n) (h : ℝ) (y : CaVec n) :
    0 ≤ Real.log (caM h y) + Real.log (caM h (-y)) := by
  have hP : 0 < caM h y := (hR n hn (fun i => caU h (y i)) fun i => (hS h (y i)).1).1
  have hle := caM_inv_le hS hR n hn h y
  have hlog := Real.log_le_log (inv_pos.2 hP) hle
  rw [Real.log_inv] at hlog
  linarith

private theorem caF_neg_field (n : ℕ) (h : ℝ) (y : CaVec n) :
    caF (-h) y = caF h (-y) := by
  have hsum : ∑ i, 2 * Real.cosh (-h + y i) = ∑ i, 2 * Real.cosh (h + (-y) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : -h + y i = -(h + (-y) i) := by
      simp only [Pi.neg_apply]
      ring
    rw [e, Real.cosh_neg]
  unfold caF
  rw [hsum]

public theorem caFlip : Parisi.caFlipStatement := by
  intro hS hR hF n hn h y
  refine ⟨?_, caF_neg_field n h y⟩
  have e1 := hF n hn h y
  have e2 := hF n hn h (-y)
  rw [e1, e2]
  linarith [caLog_sum_nonneg hS hR n hn h y]

end Parisi.CavityApproximation.Proofs
