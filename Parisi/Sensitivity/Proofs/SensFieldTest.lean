module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open Local Contracts

private theorem site_sq_le (ψ : ℝ → ℝ) (hψ : ∀ x y, |ψ x - ψ y| ≤ 2 * |x - y|)
    (γ : ℝ) (hγ : 0 < γ) (s t : ℝ) :
    (ψ (Real.sqrt γ * s) - ψ (Real.sqrt γ * t)) ^ 2 ≤ 4 * γ * (s - t) ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hψ (Real.sqrt γ * s) (Real.sqrt γ * t)) 2
  have h2 : (Real.sqrt γ * s - Real.sqrt γ * t) ^ 2 = γ * (s - t) ^ 2 := by
    rw [← mul_sub, mul_pow, Real.sq_sqrt hγ.le]
  rw [mul_pow, sq_abs, sq_abs, h2] at h1
  nlinarith [h1]

private theorem field_sq_le {V : Type} [Fintype V] [DecidableEq V] (p : Parameters)
    (ψ : ℝ → ℝ) (hψ : ∀ x y, |ψ x - ψ y| ≤ 2 * |x - y|) (x y : Noise V) :
    (sensFieldFun p ψ x - sensFieldFun p ψ y) ^ 2 ≤
      (2 * Real.sqrt (p.γ * Fintype.card V)) ^ 2 * sqNorm (x - y) := by
  have hγ : 0 < p.γ := p.hγ
  have hdiff : sensFieldFun p ψ x - sensFieldFun p ψ y
      = ∑ i : V, (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i))) := by
    unfold sensFieldFun
    rw [Finset.sum_sub_distrib]

  have hcs : (∑ i : V, (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i)))) ^ 2
      ≤ (Fintype.card V : ℝ) * ∑ i : V,
          (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i))) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ))
      (fun i => ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i)))
    simpa [Finset.sum_const, Finset.card_univ] using h

  have hsum_site : ∑ i : V,
      (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i))) ^ 2
      ≤ ∑ i : V, 4 * p.γ * (x (Sum.inl i) - y (Sum.inl i)) ^ 2 :=
    Finset.sum_le_sum (fun i _ => site_sq_le ψ hψ p.γ hγ _ _)

  have hsq_split : ∑ i : V, (x (Sum.inl i) - y (Sum.inl i)) ^ 2 ≤ sqNorm (x - y) := by
    unfold sqNorm
    rw [Fintype.sum_sum_type]
    simp only [Pi.sub_apply]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun e _ => sq_nonneg _))
  have hmain : ∑ i : V,
      (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i))) ^ 2
      ≤ 4 * p.γ * sqNorm (x - y) := by
    calc ∑ i : V, (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i))) ^ 2
        ≤ ∑ i : V, 4 * p.γ * (x (Sum.inl i) - y (Sum.inl i)) ^ 2 := hsum_site
      _ = 4 * p.γ * ∑ i : V, (x (Sum.inl i) - y (Sum.inl i)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 4 * p.γ * sqNorm (x - y) :=
          mul_le_mul_of_nonneg_left hsq_split (by linarith)
  have hfac : (2 * Real.sqrt (p.γ * Fintype.card V)) ^ 2 = 4 * p.γ * (Fintype.card V : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hγ.le (Nat.cast_nonneg _))]
    ring
  rw [hdiff, hfac]
  calc (∑ i : V, (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i)))) ^ 2
      ≤ (Fintype.card V : ℝ) * ∑ i : V,
          (ψ (Real.sqrt p.γ * x (Sum.inl i)) - ψ (Real.sqrt p.γ * y (Sum.inl i))) ^ 2 := hcs
    _ ≤ (Fintype.card V : ℝ) * (4 * p.γ * sqNorm (x - y)) :=
        mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    _ = 4 * p.γ * (Fintype.card V : ℝ) * sqNorm (x - y) := by ring

public theorem SensFieldTest : Parisi.SensFieldTestStatement := by
  intro hB p V _ _ ψ hψ
  obtain ⟨hc, h0, _⟩ := hB ψ hψ
  obtain ⟨_, hLip⟩ := hψ
  unfold SensTest
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · unfold sensFieldFun
    exact continuous_finsetSum _ (fun i _ =>
      hc.comp (continuous_const.mul (continuous_apply (Sum.inl i))))
  · unfold sensFieldFun
    simp [h0]
  · unfold lip
    intro x y
    exact field_sq_le p ψ hLip x y

end Parisi.Sensitivity.Proofs
