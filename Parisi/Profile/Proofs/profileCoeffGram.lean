module
public import Parisi.Profile.Statements.Blocks

namespace Parisi.Profile.Proofs

private lemma coeff_mul_term (t k s r : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k) :
    Real.sqrt (t * k) * s * (Real.sqrt (t * k) * r) = t * (k * (s * r)) := by
  have h : Real.sqrt (t * k) * Real.sqrt (t * k) = t * k :=
    Real.mul_self_sqrt (mul_nonneg ht hk)
  calc Real.sqrt (t * k) * s * (Real.sqrt (t * k) * r)
      = (Real.sqrt (t * k) * Real.sqrt (t * k)) * (s * r) := by ring
    _ = t * k * (s * r) := by rw [h]
    _ = t * (k * (s * r)) := by ring

public theorem profileCoeffGram : Parisi.profileCoeffGramStatement := by
  unfold Parisi.profileCoeffGramStatement
  intro p V _ _ K i hK σ a b
  have hnn : ∀ x y, 0 ≤ K x y := hK.2.1
  unfold Parisi.weighted Parisi.u
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold Parisi.profileCoeff
  exact coeff_mul_term p.t (K i j.val) (Parisi.sign (σ a j)) (Parisi.sign (σ b j))
    p.ht.le (hnn i j.val)

end Parisi.Profile.Proofs
