-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK057

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
open SpinGlass.BP.GRID0 (coordinatePartial fieldHessian fieldLaplacian)

noncomputable section

theorem abs_integral_le_of_bound_prob {β : Type} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (g : β → ℝ) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    |∫ y, g y ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := C)
    (ae_of_all _ fun y ↦ by simpa using hC y)
  simpa using h

theorem integral_bind_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : α → Measure β) (hK : Measurable K)
    (hP : ∀ a, IsProbabilityMeasure (K a)) (g : β → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ y, |g y| ≤ C) :
    ∫ y, g y ∂(μ.bind K) = ∫ a, (∫ y, g y ∂K a) ∂μ := by
  let κ : Kernel α β := ⟨K, hK⟩
  have : IsMarkovKernel κ := ⟨hP⟩
  have hbind : (κ ∘ₖ Kernel.const Unit μ) () = μ.bind K := by
    simp [κ]
  have hint : Integrable g ((κ ∘ₖ Kernel.const Unit μ) ()) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun y ↦ by simpa using hC y)
  have key := Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ()) hint
  rw [hbind] at key
  simpa [κ] using key

theorem measurable_integral_kernel {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (K : α → Measure β) (hK : Measurable K) (g : β → ℝ) (hg : Measurable g) :
    Measurable (fun a ↦ ∫ y, g y ∂K a) :=
  (StronglyMeasurable.integral_kernel (κ := (⟨K, hK⟩ : Kernel α β))
    hg.stronglyMeasurable).measurable

theorem cumulative_mem_Icc' (η : OrderParameter) (q : ℝ) :
    cumulative η q ∈ Icc (0 : ℝ) 1 := by
  unfold cumulative
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem abs_sum_mul_le_card {V : Type} [Fintype V] (w g : V → ℝ) (C : ℝ)
    (hw : ∀ i, |w i| ≤ 1) (hg : ∀ i, |g i| ≤ C) :
    |∑ i, w i * g i| ≤ (Fintype.card V : ℝ) * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |w i * g i| ≤ ∑ _i : V, C := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        simpa using mul_le_mul (hw i) (hg i) (abs_nonneg _) zero_le_one
    _ = (Fintype.card V : ℝ) * C := by simp [mul_comm]

theorem abs_sum_le_card {V : Type} [Fintype V] (g : V → ℝ) (C : ℝ) (hg : ∀ i, |g i| ≤ C) :
    |∑ i, g i| ≤ (Fintype.card V : ℝ) * C := by
  simpa using abs_sum_mul_le_card (fun _ ↦ (1 : ℝ)) g C (fun i ↦ by simp) hg

theorem main : SpinGlass.BP.GK.TransitionDerivative := by
  unfold SpinGlass.BP.GK.TransitionDerivative
  intro V _ p hp hA0 hB hMag hMagC hFwd l u hcell q hq r hr f dt hf b x
  obtain ⟨hlo, hlu, hu1⟩ : 0 ≤ l ∧ l < u ∧ u ≤ 1 := ⟨hcell.1, hcell.2.1, hcell.2.2.1⟩
  have hc : 0 ≤ p.variances.2.1 := hp.2.1.2.1

  have hA : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Icc s 1),
      Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transitionLaw bx.1 s t bx.2) ∧
      ∀ bx : (Bond V → ℝ) × (V → ℝ), IsProbabilityMeasure (p.transitionLaw bx.1 s t bx.2) ∧
        ∀ g : (V → ℝ) → ℝ, Measurable g → (∃ C : ℝ, ∀ y, |g y| ≤ C) →
          Integrable g (p.transitionLaw bx.1 s t bx.2) ∧
          p.transition bx.1 s t bx.2 g = ∫ y, g y ∂p.transitionLaw bx.1 s t bx.2 :=
    fun s hs t ht ↦ hA0 s hs t ht
  have hmeasK : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Icc s 1) (b' : Bond V → ℝ),
      Measurable (fun y : V → ℝ ↦ p.transitionLaw b' s t y) := fun s hs t ht b' ↦
    (hA s hs t ht).1.comp (measurable_const.prodMk measurable_id)
  have hprob : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Icc s 1) (b' : Bond V → ℝ) (y : V → ℝ),
      IsProbabilityMeasure (p.transitionLaw b' s t y) := fun s hs t ht b' y ↦
    ((hA s hs t ht).2 (b', y)).1
  have htr : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Icc s 1) (b' : Bond V → ℝ) (y : V → ℝ)
      (g : (V → ℝ) → ℝ), Measurable g → (∃ C : ℝ, ∀ z, |g z| ≤ C) →
      p.transition b' s t y g = ∫ z, g z ∂p.transitionLaw b' s t y := fun s hs t ht b' y g hg hC ↦
    ((hA s hs t ht).2 (b', y)).2 g hg hC |>.2
  have htrMeas : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Icc s 1) (b' : Bond V → ℝ)
      (g : (V → ℝ) → ℝ), Measurable g → (∃ C : ℝ, ∀ z, |g z| ≤ C) →
      Measurable (fun y ↦ p.transition b' s t y g) := by
    intro s hs t ht b' g hg hC
    have hfun : (fun y ↦ p.transition b' s t y g) =
        fun y ↦ ∫ z, g z ∂p.transitionLaw b' s t y :=
      funext fun y ↦ htr s hs t ht b' y g hg hC
    rw [hfun]
    exact measurable_integral_kernel _ (hmeasK s hs t ht b') g hg

  have hcomp : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) m (hm : m ∈ Icc s 1) t (ht : t ∈ Icc m 1)
      (b' : Bond V → ℝ) (y : V → ℝ) (g : (V → ℝ) → ℝ), Measurable g →
      (∃ C : ℝ, ∀ z, |g z| ≤ C) →
      p.transition b' s t y g = ∫ z, p.transition b' m t z g ∂(p.transitionLaw b' s m y) := by
    intro s hs m hm t ht b' y g hg hC
    have hts : t ∈ Icc s 1 := ⟨hm.1.trans ht.1, ht.2⟩
    have hms : m ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hm.1, hm.2⟩
    obtain ⟨C, hC'⟩ := hC
    have := hprob s hs m hm b' y
    rw [htr s hs t hts b' y g hg ⟨C, hC'⟩, ← hB s hs m hm t ht b' y,
      integral_bind_eq (p.transitionLaw b' s m y) (p.transitionLaw b' m t)
        (hmeasK m hms t ht b') (fun z ↦ hprob m hms t ht b' z) g hg C hC']
    exact integral_congr_ae (ae_of_all _ fun z ↦
      (htr m hms t ht b' z g hg ⟨C, hC'⟩).symm)
  rcases le_total l q with hlq | hql
  ·
    rw [max_eq_left hlq] at hr ⊢
    exact hFwd l u hcell q ⟨hlq, hq.2⟩ r hr f dt hf b x
  ·
    rw [max_eq_right hql] at hr ⊢
    have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, by linarith [hq.2]⟩
    have hlI : l ∈ Icc (0 : ℝ) 1 := ⟨hlo, by linarith⟩
    have hvI : ∀ v ∈ Icc l u, v ∈ Icc (0 : ℝ) 1 := fun v hv ↦ ⟨hlo.trans hv.1, hv.2.trans hu1⟩
    have hlI' : l ∈ Icc q 1 := ⟨hql, hlI.2⟩
    have hfs := hf
    obtain ⟨hTd, hTc, C, hCb⟩ := hfs
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCb l ⟨le_rfl, hlu.le⟩ 0).1
    have hcontY : ∀ v ∈ Icc l u, Continuous (fun y : V → ℝ ↦ dt v y) ∧
        Continuous (fun y : V → ℝ ↦ coordinatePartial (f v) y) ∧
        Continuous (fun y : V → ℝ ↦ fieldHessian (f v) y) := by
      intro v hv
      have hT : Continuous (fun y : V → ℝ ↦
          (f v y, dt v y, coordinatePartial (f v) y, fieldHessian (f v) y)) :=
        hTc.comp_continuous (f := fun y : V → ℝ ↦ (v, y)) (by fun_prop)
          (fun y ↦ ⟨hv, mem_univ _⟩)
      exact ⟨hT.snd.fst, hT.snd.snd.fst, hT.snd.snd.snd⟩
    have hGdef : ∀ w y, p.generator b (cumulative p.law l) f dt w y =
        dt w y + p.variances.2.1 / 2 * fieldLaplacian (f w) y +
          p.variances.2.1 * cumulative p.law l *
            ∑ i, p.magnetization b w y i * coordinatePartial (f w) y i :=
      fun _ _ ↦ rfl
    have ha1 : |cumulative p.law l| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(cumulative_mem_Icc' p.law l).1, (cumulative_mem_Icc' p.law l).2],
        (cumulative_mem_Icc' p.law l).2⟩
    have hGcont : ∀ w ∈ Icc l u, Continuous (p.generator b (cumulative p.law l) f dt w) := by
      intro w hw
      obtain ⟨h1, h2, h3⟩ := hcontY w hw
      have hm : Continuous (p.magnetization b w) := hMagC w (hvI w hw) b
      have hS : Continuous fun y : V → ℝ ↦
          ∑ i, p.magnetization b w y i * coordinatePartial (f w) y i := by
        have hi : ∀ i : V, Continuous fun y : V → ℝ ↦
            p.magnetization b w y i * coordinatePartial (f w) y i := fun i ↦
          ((continuous_apply i).comp hm).mul ((continuous_apply i).comp h2)
        fun_prop
      have hfun : p.generator b (cumulative p.law l) f dt w = fun y ↦
          dt w y + p.variances.2.1 / 2 * fieldLaplacian (f w) y +
            p.variances.2.1 * cumulative p.law l *
              ∑ i, p.magnetization b w y i * coordinatePartial (f w) y i := rfl
      rw [hfun]
      exact (h1.add (continuous_const.mul h3.matrix_trace)).add (continuous_const.mul hS)
    have hGbd : ∀ w ∈ Icc l u, ∀ y : V → ℝ,
        |p.generator b (cumulative p.law l) f dt w y| ≤
          C + p.variances.2.1 / 2 * ((Fintype.card V : ℝ) * C) +
            p.variances.2.1 * ((Fintype.card V : ℝ) * C) := by
      intro w hw y
      obtain ⟨hf0, hdt, hcp, hH⟩ := hCb w hw y
      have hL : |fieldLaplacian (f w) y| ≤ (Fintype.card V : ℝ) * C := by
        unfold fieldLaplacian
        rw [Matrix.trace]
        exact abs_sum_le_card (fun i ↦ fieldHessian (f w) y i i) C (fun i ↦ hH i i)
      have hS : |∑ i, p.magnetization b w y i * coordinatePartial (f w) y i| ≤
          (Fintype.card V : ℝ) * C :=
        abs_sum_mul_le_card _ _ C (fun i ↦ hMag w (hvI w hw) b y i) (fun i ↦ hcp i)
      have e1 : |p.variances.2.1 / 2 * fieldLaplacian (f w) y| ≤
          p.variances.2.1 / 2 * ((Fintype.card V : ℝ) * C) := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.variances.2.1 / 2)]
        exact mul_le_mul_of_nonneg_left hL (by linarith)
      have e2 : |p.variances.2.1 * cumulative p.law l *
          ∑ i, p.magnetization b w y i * coordinatePartial (f w) y i| ≤
          p.variances.2.1 * ((Fintype.card V : ℝ) * C) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc]
        calc p.variances.2.1 * |cumulative p.law l| *
              |∑ i, p.magnetization b w y i * coordinatePartial (f w) y i|
            ≤ p.variances.2.1 * 1 * ((Fintype.card V : ℝ) * C) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha1 hc) hS (abs_nonneg _) (by linarith)
          _ = p.variances.2.1 * ((Fintype.card V : ℝ) * C) := by ring
      rw [hGdef]
      calc _ ≤ |dt w y| + |p.variances.2.1 / 2 * fieldLaplacian (f w) y| +
            |p.variances.2.1 * cumulative p.law l *
              ∑ i, p.magnetization b w y i * coordinatePartial (f w) y i| := abs_add_three _ _ _
        _ ≤ C + p.variances.2.1 / 2 * ((Fintype.card V : ℝ) * C) +
            p.variances.2.1 * ((Fintype.card V : ℝ) * C) := add_le_add (add_le_add hdt e1) e2
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ w ∈ Icc l u, ∀ y : V → ℝ,
        |p.generator b (cumulative p.law l) f dt w y| ≤ K := ⟨_, hGbd⟩

    have hFbd : ∀ v ∈ Icc l u, ∀ y : V → ℝ, |f v y| ≤ C := fun v hv y ↦ (hCb v hv y).1
    have hvl : ∀ v ∈ Icc l u, v ∈ Icc l 1 := fun v hv ↦ ⟨hv.1, hv.2.trans hu1⟩
    have hprobQ := hprob q hq01 l hlI' b x
    have : IsProbabilityMeasure (p.transitionLaw b q l x) := hprobQ
    have hFint : ∀ v ∈ Icc l u, Integrable (fun z ↦ p.transition b l v z (f v))
        (p.transitionLaw b q l x) := by
      intro v hv
      have hmeas : Measurable (fun z ↦ p.transition b l v z (f v)) :=
        htrMeas l hlI v (hvl v hv) b (f v) (hTd v hv).1.continuous.measurable ⟨C, hFbd v hv⟩
      refine Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun z ↦ ?_)
      have := hprob l hlI v (hvl v hv) b z
      rw [Real.norm_eq_abs, htr l hlI v (hvl v hv) b z (f v) (hTd v hv).1.continuous.measurable
        ⟨C, hFbd v hv⟩]
      exact abs_integral_le_of_bound_prob _ _ C (hFbd v hv)

    have hD : ∀ v ∈ Icc l u, ∀ z : V → ℝ, HasDerivWithinAt (fun w ↦ p.transition b l w z (f w))
        (p.transition b l v z (p.generator b (cumulative p.law l) f dt v)) (Icc l u) v :=
      fun v hv z ↦ hFwd l u hcell l ⟨le_rfl, hlu⟩ v hv f dt hf b z
    have hbd : ∀ v ∈ Icc l u, ∀ z : V → ℝ,
        ‖p.transition b l v z (p.generator b (cumulative p.law l) f dt v)‖ ≤ K := by
      intro v hv z
      have hmeasG := (hGcont v hv).measurable
      rw [Real.norm_eq_abs, htr l hlI v (hvl v hv) b z _ hmeasG ⟨K, hK v hv⟩]
      have := hprob l hlI v (hvl v hv) b z
      exact abs_integral_le_of_bound_prob _ _ K (hK v hv)

    have hDer := hasDerivWithinAt_integral_of_boundedDerivatives (μ := p.transitionLaw b q l x)
      (F := fun w z ↦ p.transition b l w z (f w))
      (F' := fun w z ↦ p.transition b l w z (p.generator b (cumulative p.law l) f dt w))
      (C := K) (x := r) (s := Icc l u) (convex_Icc l u) hr hFint hD hbd

    have hEq : ∀ v ∈ Icc l u, (∫ z, p.transition b l v z (f v) ∂(p.transitionLaw b q l x)) =
        p.transition b q v x (f v) := fun v hv ↦
      (hcomp q hq01 l hlI' v (hvl v hv) b x (f v) (hTd v hv).1.continuous.measurable
        ⟨C, hFbd v hv⟩).symm
    have hvalR : (∫ z, p.transition b l r z (p.generator b (cumulative p.law l) f dt r)
        ∂(p.transitionLaw b q l x)) = p.transition b q r x (p.generator b (cumulative p.law l) f dt r) :=
      (hcomp q hq01 l hlI' r (hvl r hr) b x _ (hGcont r hr).measurable ⟨K, hK r hr⟩).symm
    have hconv : HasDerivWithinAt (fun v ↦ p.transition b q v x (f v))
        (∫ z, p.transition b l r z (p.generator b (cumulative p.law l) f dt r)
          ∂(p.transitionLaw b q l x)) (Icc l u) r :=
      hDer.congr (fun v hv ↦ (hEq v hv).symm) (hEq r hr).symm
    rw [← hvalR]
    exact hconv

end

end SpinGlass.W.GK057

end
