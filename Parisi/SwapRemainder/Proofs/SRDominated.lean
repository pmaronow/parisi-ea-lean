module
public import Parisi.SwapRemainder.Statements.Split

namespace Parisi.SwapRemainder.Proofs

private lemma sq_sum_u_abs_le {X : Type} [Fintype X] (u F : X → ℝ) (hu : ∀ z, 0 ≤ u z) :
    (∑ z, u z * |F z|) ^ 2 ≤ (∑ z, u z) * (∑ z, u z * F z ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun z => Real.sqrt (u z)) (fun z => Real.sqrt (u z) * |F z|)
  have e1 : ∀ z, Real.sqrt (u z) * (Real.sqrt (u z) * |F z|) = u z * |F z| := by
    intro z
    rw [← mul_assoc, Real.mul_self_sqrt (hu z)]
  have e2 : ∀ z, Real.sqrt (u z) ^ 2 = u z := fun z => Real.sq_sqrt (hu z)
  have e3 : ∀ z, (Real.sqrt (u z) * |F z|) ^ 2 = u z * F z ^ 2 := by
    intro z
    rw [mul_pow, Real.sq_sqrt (hu z), sq_abs]
  simp only [e1, e2, e3] at h
  exact h

private lemma second_moment_le {X : Type} [Fintype X] (u p F : X → ℝ) (D : ℝ)
    (hu : ∀ z, u z ≤ D * p z) :
    (∑ z, u z * F z ^ 2) ≤ D * ∑ z, p z * F z ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hF : 0 ≤ F z ^ 2 := sq_nonneg _
  calc u z * F z ^ 2 ≤ (D * p z) * F z ^ 2 := mul_le_mul_of_nonneg_right (hu z) hF
    _ = D * (p z * F z ^ 2) := by ring

private lemma sum_p_sq_nonneg {X : Type} [Fintype X] (p F : X → ℝ) (hp : ∀ z, 0 ≤ p z) :
    0 ≤ ∑ z, p z * F z ^ 2 :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)

public theorem SRDominated : Parisi.SRDominatedStatement := by
  intro X _ u p D H hD hH hp hu huD hA F
  have hP : 0 ≤ ∑ z, p z * F z ^ 2 := sum_p_sq_nonneg p F hp
  have hB0 : 0 ≤ ∑ z, u z * F z ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hu z) (sq_nonneg _)
  have hS := sq_sum_u_abs_le u F hu
  have hB := second_moment_le u p F D huD
  have hAB : (∑ z, u z) * (∑ z, u z * F z ^ 2)
      ≤ (D * H ^ 2) * (D * ∑ z, p z * F z ^ 2) :=
    mul_le_mul hA hB hB0 (mul_nonneg hD (sq_nonneg H))
  have hR : 0 ≤ D * H * Real.sqrt (∑ z, p z * F z ^ 2) :=
    mul_nonneg (mul_nonneg hD hH) (Real.sqrt_nonneg _)
  have hRsq : (D * H * Real.sqrt (∑ z, p z * F z ^ 2)) ^ 2
      = (D * H ^ 2) * (D * ∑ z, p z * F z ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP]
    ring
  have hS0 : 0 ≤ ∑ z, u z * |F z| :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hu z) (abs_nonneg _)
  have hsq : (∑ z, u z * |F z|) ^ 2 ≤ (D * H * Real.sqrt (∑ z, p z * F z ^ 2)) ^ 2 := by
    rw [hRsq]
    exact le_trans hS hAB
  nlinarith [hsq, hR, hS0]

end Parisi.SwapRemainder.Proofs
