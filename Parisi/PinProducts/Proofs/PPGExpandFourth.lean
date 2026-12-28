module
public import Parisi.PinProducts.Statements.Gaussian

open MeasureTheory

namespace Parisi.PinProducts.Proofs

private lemma ppg_isProb : IsProbabilityMeasure Parisi.standard := by
  unfold Parisi.standard
  infer_instance

private lemma ppg_int_const (c : ℝ) :
    (∫ _x : ℝ, c ∂Parisi.standard) = c := by
  have := ppg_isProb
  simp

public theorem PPGExpandFourth : Parisi.PPGExpandFourthStatement := by
  unfold Parisi.PPGExpandFourthStatement
  intro hmom A B
  have := ppg_isProb

  have i1 : Integrable (fun x : ℝ => x ^ 1) Parisi.standard := (hmom 0).1
  have i2 : Integrable (fun x : ℝ => x ^ 2) Parisi.standard := (hmom 1).1
  have i3 : Integrable (fun x : ℝ => x ^ 3) Parisi.standard := (hmom 2).1
  have i4 : Integrable (fun x : ℝ => x ^ 4) Parisi.standard := (hmom 3).1

  have m1 : (∫ x : ℝ, x ^ 1 ∂Parisi.standard) = 0 := by
    have h := (hmom 0).2
    simp only [Nat.zero_add, Nat.cast_zero, zero_mul] at h
    exact h
  have m2 : (∫ x : ℝ, x ^ 2 ∂Parisi.standard) = 1 := by
    have h := (hmom 1).2
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, one_mul, pow_zero,
      ppg_int_const] at h
    exact h
  have m3 : (∫ x : ℝ, x ^ 3 ∂Parisi.standard) = 0 := by
    have h := (hmom 2).2
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
    rw [m1, mul_zero] at h
    exact h
  have m4 : (∫ x : ℝ, x ^ 4 ∂Parisi.standard) = 3 := by
    have h := (hmom 3).2
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
    rw [m2, mul_one] at h
    exact h

  have j0 : Integrable (fun _x : ℝ => A ^ 4) Parisi.standard := integrable_const _
  have j1 : Integrable (fun x : ℝ => (4 * A ^ 3 * B) * x ^ 1) Parisi.standard :=
    i1.const_mul _
  have j2 : Integrable (fun x : ℝ => (6 * A ^ 2 * B ^ 2) * x ^ 2) Parisi.standard :=
    i2.const_mul _
  have j3 : Integrable (fun x : ℝ => (4 * A * B ^ 3) * x ^ 3) Parisi.standard :=
    i3.const_mul _
  have j4 : Integrable (fun x : ℝ => B ^ 4 * x ^ 4) Parisi.standard :=
    i4.const_mul _
  have k01 : Integrable (fun x : ℝ => A ^ 4 + (4 * A ^ 3 * B) * x ^ 1) Parisi.standard :=
    j0.add j1
  have k012 : Integrable
      (fun x : ℝ => A ^ 4 + (4 * A ^ 3 * B) * x ^ 1 + (6 * A ^ 2 * B ^ 2) * x ^ 2)
      Parisi.standard :=
    k01.add j2
  have k0123 : Integrable
      (fun x : ℝ => A ^ 4 + (4 * A ^ 3 * B) * x ^ 1 + (6 * A ^ 2 * B ^ 2) * x ^ 2
        + (4 * A * B ^ 3) * x ^ 3)
      Parisi.standard :=
    k012.add j3
  have hint : Integrable
      (fun x : ℝ => A ^ 4 + (4 * A ^ 3 * B) * x ^ 1 + (6 * A ^ 2 * B ^ 2) * x ^ 2
        + (4 * A * B ^ 3) * x ^ 3 + B ^ 4 * x ^ 4)
      Parisi.standard :=
    k0123.add j4

  have hfun : ∀ x : ℝ, (A + B * x) ^ 4 = A ^ 4 + (4 * A ^ 3 * B) * x ^ 1
      + (6 * A ^ 2 * B ^ 2) * x ^ 2 + (4 * A * B ^ 3) * x ^ 3 + B ^ 4 * x ^ 4 :=
    fun x => by ring
  simp only [hfun]
  refine ⟨hint, ?_⟩
  rw [integral_add k0123 j4, integral_add k012 j3, integral_add k01 j2,
    integral_add j0 j1]
  simp only [integral_const_mul, ppg_int_const, m1, m2, m3, m4]
  ring

end Parisi.PinProducts.Proofs
