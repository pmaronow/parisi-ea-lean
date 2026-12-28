module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

private lemma jet_cost_core {ι : Type*} (I : Finset ι) (c f : ι → ℝ) (a M X Q : ℝ)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hX : 0 ≤ X) (hQ : 0 ≤ Q)
    (hsum : ∑ z ∈ I, |c z| ≤ M / 8)
    (hf : ∀ z ∈ I, |f z| ≤ (2 * a) * (X ^ 4 * Q))
    (hpow : a * M ≤ X) :
    |∑ z ∈ I, c z * f z| ≤ X ^ 5 * Q := by
  have hX4Q : 0 ≤ X ^ 4 * Q := mul_nonneg (pow_nonneg hX 4) hQ
  have hK : 0 ≤ 2 * a * (X ^ 4 * Q) := mul_nonneg (mul_nonneg (by norm_num) ha) hX4Q
  have haM : 0 ≤ a * M := mul_nonneg ha hM
  have hq : a * M / 4 ≤ X := by linarith
  calc |∑ z ∈ I, c z * f z|
      ≤ ∑ z ∈ I, |c z * f z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ I, |c z| * |f z| := by simp only [abs_mul]
    _ ≤ ∑ z ∈ I, |c z| * (2 * a * (X ^ 4 * Q)) :=
        Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hf z hz) (abs_nonneg _)
    _ = (∑ z ∈ I, |c z|) * (2 * a * (X ^ 4 * Q)) := by rw [Finset.sum_mul]
    _ ≤ (M / 8) * (2 * a * (X ^ 4 * Q)) := mul_le_mul_of_nonneg_right hsum hK
    _ = (a * M / 4) * (X ^ 4 * Q) := by ring
    _ ≤ X * (X ^ 4 * Q) := mul_le_mul_of_nonneg_right hq hX4Q
    _ = X ^ 5 * Q := by ring

private lemma crM_one (p : Parisi.Parameters) (n m : ℕ) : (1:ℝ) ≤ Parisi.crM p n m := by
  unfold Parisi.crM
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have ht : (0:ℝ) < p.t := p.ht
  have hs : (1:ℝ) ≤ (n:ℝ) + 4 * m + 1 := by linarith
  have hX : (1:ℝ) ≤ ((n:ℝ) + 4 * m + 1) ^ 2 := by nlinarith
  have h32 : (1:ℝ) ≤ 32 * (1 + p.t) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h32) (sub_nonneg.2 hX)]

public theorem CRJetCost : Parisi.CRJetCostStatement := by
  intro p d L B c A K m n v R hc j f hj
  dsimp only
  intro hsum hf
  have hb : Parisi.CRBase p d L := hc.data.base
  have hsup : Parisi.Spatial.discrepancyFacts p B := (hb.sup B).1
  have hM1 : (1:ℝ) ≤ Parisi.crM p n m := crM_one p n m
  have hM0 : (0:ℝ) ≤ Parisi.crM p n m := by linarith
  have hX0 : (0:ℝ) ≤ Parisi.Spatial.budget d K m := by
    unfold Parisi.Spatial.budget
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha : (0:ℝ) ≤ Parisi.crM p n m ^ j := pow_nonneg hM0 j
  have hpow : Parisi.crM p n m ^ j * Parisi.crM p n m ≤ Parisi.Spatial.budget d K m := by
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hM1 hj).trans hc.num.word
  have hQ : 0 ≤ Parisi.crCharge p B (c+1) K 1 m n v R := by
    unfold Parisi.crCharge
    refine add_nonneg (add_nonneg ?_ ?_) (div_nonneg ?_ (Nat.cast_nonneg _))
    · rw [one_mul]
      unfold Parisi.Spatial.gSum
      exact add_nonneg (hb.grad _) (hb.grad _)
    · unfold Parisi.crH
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact (hsup _ _ _).2.1
  exact jet_cost_core (Parisi.crPairs (n+2*j+2)) (Parisi.crCoeff p (n+2*j)) f
    (Parisi.crM p n m ^ j) (Parisi.crM p n m) (Parisi.Spatial.budget d K m)
    (Parisi.crCharge p B (c+1) K 1 m n v R) hM0 ha hX0 hQ hsum hf hpow

end Parisi.ComparisonRecursion.Proofs
