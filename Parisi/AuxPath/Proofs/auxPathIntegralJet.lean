module
public import Parisi.AuxPath.Statements.Tilt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Parisi.AuxPath.Proofs

open MeasureTheory Set Filter Topology

private theorem hasDerivAt_int_dom {A : Type} [MeasurableSpace A] (ν : Measure A)
    (F F' : ℝ → A → ℝ) (t K : ℝ) (D : A → ℝ) (hD : Integrable D ν)
    (hF : ∀ u, Measurable (F u)) (hF' : Measurable (F' t)) (hint : Integrable (F t) ν)
    (hdiff : ∀ a u, HasDerivAt (fun v => F v a) (F' u a) u)
    (hbd : ∀ u, |u - t| ≤ 1 → ∀ a, ‖F' u a‖ ≤ D a * K) :
    HasDerivAt (fun u => ∫ a, F u a ∂ν) (∫ a, F' t a ∂ν) t := by
  have hs : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
  have hmeas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) ν :=
    Filter.Eventually.of_forall fun x => (hF x).aestronglyMeasurable
  have hbound : ∀ᵐ a ∂ν, ∀ x ∈ Metric.ball t 1, ‖F' x a‖ ≤ (fun a => D a * K) a :=
    ae_of_all _ fun a x hx => by
      refine hbd x ?_ a
      rw [Metric.mem_ball, Real.dist_eq] at hx
      exact hx.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := F) (F' := F')
    (bound := fun a => D a * K) hs hmeas hint hF'.aestronglyMeasurable hbound
    (hD.mul_const K) (ae_of_all _ fun a x _ => hdiff a x)).2

private theorem integrable_of_le_mul {A : Type} [MeasurableSpace A] (ν : Measure A)
    (φ D : A → ℝ) (K : ℝ) (hD : Integrable D ν) (hφ : Measurable φ)
    (hle : ∀ a, |φ a| ≤ D a * K) : Integrable φ ν :=
  Integrable.mono' (hD.mul_const K) hφ.aestronglyMeasurable
    (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs]
      exact hle a)

public theorem auxPathIntegralJet : Parisi.auxPathIntegralJetStatement := by
  intro hdom A _ μ m b c f g h hfam
  have hdomt := hdom A μ m b c f g h hfam
  obtain ⟨hm0, -, -, -, -, hmeas, hjet⟩ := hfam
  have hfm : ∀ u, Measurable (f u) := fun u => (hmeas u).1
  have hgm : ∀ u, Measurable (g u) := fun u => (hmeas u).2.1
  have hhm : ∀ u, Measurable (h u) := fun u => (hmeas u).2.2
  have hjet' : ∀ a u, HasDerivAt (fun v => f v a) (g u a) u ∧
      HasDerivAt (fun v => g v a) (h u a) u ∧ |g u a| ≤ b ∧ |h u a| ≤ c :=
    fun a => hjet a
  have hfd : ∀ a u, HasDerivAt (fun v => f v a) (g u a) u := fun a u => (hjet' a u).1
  have hgd : ∀ a u, HasDerivAt (fun v => g v a) (h u a) u := fun a u => (hjet' a u).2.1
  have hgb : ∀ u a, |g u a| ≤ b := fun u a => (hjet' a u).2.2.1
  have hhc : ∀ u a, |h u a| ≤ c := fun u a => (hjet' a u).2.2.2
  have hsq : ∀ u a, g u a ^ 2 ≤ b ^ 2 := fun u a => by
    have := pow_le_pow_left₀ (abs_nonneg (g u a)) (hgb u a) 2
    rwa [sq_abs] at this
  have hFm : ∀ u, Measurable (fun y => Real.exp (m * f u y)) :=
    fun u => ((hfm u).const_mul m).exp
  have hFG : ∀ u, Measurable (fun y => Real.exp (m * f u y) * g u y) :=
    fun u => (hFm u).mul (hgm u)

  have hreg : ∀ t, Measurable (f t) ∧ Integrable (fun y => Real.exp (m * f t y)) μ.toMeasure := by
    intro t
    obtain ⟨D, hD, hdD⟩ := hdomt t
    refine ⟨hfm t, integrable_of_le_mul μ.toMeasure _ D 1 hD (hFm t) fun a => ?_⟩
    show |Real.exp (m * f t a)| ≤ D a * 1
    rw [mul_one, abs_of_nonneg (Real.exp_nonneg _)]
    exact hdD t (by simp) a
  refine ⟨fun t => hreg t, ?_⟩
  unfold Parisi.AuxPath.derivatives
  intro t
  obtain ⟨D, hD, hdD⟩ := hdomt t
  have hEu : ∀ u, |u - t| ≤ 1 → ∀ a, 0 ≤ Real.exp (m * f u a) ∧ Real.exp (m * f u a) ≤ D a :=
    fun u hu a => ⟨Real.exp_nonneg _, hdD u hu a⟩
  have hEt : ∀ a, 0 ≤ Real.exp (m * f t a) ∧ Real.exp (m * f t a) ≤ D a :=
    fun a => hEu t (by simp) a
  have hD0 : ∀ a, 0 ≤ D a := fun a => le_trans (Real.exp_nonneg _) (hEt a).2

  have hdiffA : ∀ a u, HasDerivAt (fun v => Real.exp (m * f v a))
      (m * (Real.exp (m * f u a) * g u a)) u :=
    fun a u => (((hfd a u).const_mul m).exp).congr_deriv (by ring)
  have hdiffB : ∀ a u, HasDerivAt (fun v => Real.exp (m * f v a) * g v a)
      (Real.exp (m * f u a) * h u a + m * (Real.exp (m * f u a) * g u a ^ 2)) u :=
    fun a u => ((hdiffA a u).mul (hgd a u)).congr_deriv (by ring)

  have hbdA : ∀ u, |u - t| ≤ 1 → ∀ a, ‖m * (Real.exp (m * f u a) * g u a)‖ ≤ D a * (m * b) := by
    intro u hu a
    obtain ⟨hE0, hED⟩ := hEu u hu a
    have h1 := mul_le_mul hED (hgb u a) (abs_nonneg _) (hD0 a)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm0, abs_mul, abs_of_nonneg hE0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hm0.le]
  have hbdB : ∀ u, |u - t| ≤ 1 → ∀ a,
      ‖Real.exp (m * f u a) * h u a + m * (Real.exp (m * f u a) * g u a ^ 2)‖
        ≤ D a * (c + m * b ^ 2) := by
    intro u hu a
    obtain ⟨hE0, hED⟩ := hEu u hu a
    have e1 : |Real.exp (m * f u a) * h u a| = Real.exp (m * f u a) * |h u a| := by
      rw [abs_mul, abs_of_nonneg hE0]
    have e2 : |m * (Real.exp (m * f u a) * g u a ^ 2)| = m * (Real.exp (m * f u a) * g u a ^ 2) :=
      abs_of_nonneg (mul_nonneg hm0.le (mul_nonneg hE0 (sq_nonneg _)))
    rw [Real.norm_eq_abs]
    calc |Real.exp (m * f u a) * h u a + m * (Real.exp (m * f u a) * g u a ^ 2)|
        ≤ |Real.exp (m * f u a) * h u a| + |m * (Real.exp (m * f u a) * g u a ^ 2)| :=
          abs_add_le _ _
      _ = Real.exp (m * f u a) * |h u a| + m * (Real.exp (m * f u a) * g u a ^ 2) := by
          rw [e1, e2]
      _ ≤ D a * c + m * (D a * b ^ 2) :=
          add_le_add (mul_le_mul hED (hhc u a) (abs_nonneg _) (hD0 a))
            (mul_le_mul_of_nonneg_left (mul_le_mul hED (hsq u a) (sq_nonneg _) (hD0 a)) hm0.le)
      _ = D a * (c + m * b ^ 2) := by ring

  have hI_h : Integrable (fun y => Real.exp (m * f t y) * h t y) μ.toMeasure := by
    refine integrable_of_le_mul μ.toMeasure _ D c hD ((hFm t).mul (hhm t)) fun a => ?_
    show |Real.exp (m * f t a) * h t a| ≤ D a * c
    rw [abs_mul, abs_of_nonneg (hEt a).1]
    exact mul_le_mul (hEt a).2 (hhc t a) (abs_nonneg _) (hD0 a)
  have hI_g : Integrable (fun y => Real.exp (m * f t y) * g t y) μ.toMeasure := by
    refine integrable_of_le_mul μ.toMeasure _ D b hD (hFG t) fun a => ?_
    show |Real.exp (m * f t a) * g t a| ≤ D a * b
    rw [abs_mul, abs_of_nonneg (hEt a).1]
    exact mul_le_mul (hEt a).2 (hgb t a) (abs_nonneg _) (hD0 a)
  have hI_g2 : Integrable (fun y => Real.exp (m * f t y) * g t y ^ 2) μ.toMeasure := by
    refine integrable_of_le_mul μ.toMeasure _ D (b ^ 2) hD
      ((hFm t).mul ((hgm t).pow_const 2)) fun a => ?_
    show |Real.exp (m * f t a) * g t a ^ 2| ≤ D a * b ^ 2
    rw [abs_of_nonneg (mul_nonneg (hEt a).1 (sq_nonneg _))]
    exact mul_le_mul (hEt a).2 (hsq t a) (sq_nonneg _) (hD0 a)

  have h1 : HasDerivAt (fun u => ∫ y, Real.exp (m * f u y) ∂μ.toMeasure)
      (∫ y, m * (Real.exp (m * f t y) * g t y) ∂μ.toMeasure) t :=
    hasDerivAt_int_dom μ.toMeasure (fun u y => Real.exp (m * f u y))
      (fun u y => m * (Real.exp (m * f u y) * g u y)) t (m * b) D hD hFm
      (((hFG t).const_mul m)) (hreg t).2 hdiffA hbdA
  rw [integral_const_mul] at h1

  have h2 : HasDerivAt (fun u => ∫ y, Real.exp (m * f u y) * g u y ∂μ.toMeasure)
      (∫ y, (Real.exp (m * f t y) * h t y + m * (Real.exp (m * f t y) * g t y ^ 2))
        ∂μ.toMeasure) t :=
    hasDerivAt_int_dom μ.toMeasure (fun u y => Real.exp (m * f u y) * g u y)
      (fun u y => Real.exp (m * f u y) * h u y + m * (Real.exp (m * f u y) * g u y ^ 2)) t
      (c + m * b ^ 2) D hD hFG
      (((hFm t).mul (hhm t)).add (((hFm t).mul ((hgm t).pow_const 2)).const_mul m))
      hI_g hdiffB hbdB
  have hsplit : ∫ y, (Real.exp (m * f t y) * h t y + m * (Real.exp (m * f t y) * g t y ^ 2))
        ∂μ.toMeasure
      = (∫ y, Real.exp (m * f t y) * h t y ∂μ.toMeasure)
        + m * ∫ y, Real.exp (m * f t y) * g t y ^ 2 ∂μ.toMeasure := by
    rw [integral_add hI_h (hI_g2.const_mul m), integral_const_mul]
  rw [hsplit] at h2
  exact ⟨h1, h2⟩

end Parisi.AuxPath.Proofs
