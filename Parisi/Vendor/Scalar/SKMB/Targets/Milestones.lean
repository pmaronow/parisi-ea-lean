-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SKMB.ParisiFormula.GaussianCosh
public import Parisi.Vendor.Scalar.SKMB.ParisiFormula.ParisiOperator
public import Parisi.Vendor.Scalar.SKMB.ParisiFormula.GaussianConcentration1D
public import Parisi.Vendor.Scalar.SKMB.ParisiFormula.GaussianExpCompare
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators NNReal ProbabilityTheory

namespace SKMB.SpinGlass
namespace Targets

structure RSBScheme (k : ℕ) where

  m : ℕ → ℝ

  q : ℕ → ℝ
  m_zero : m 0 = 0
  m_top : m (k + 1) = 1
  m_mono : ∀ p, p ≤ k → m p ≤ m (p + 1)
  q_zero : q 0 = 0
  q_top : q (k + 2) = 1
  q_mono : ∀ p, p ≤ k + 1 → q p ≤ q (p + 1)

noncomputable def parisiStep (m v : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  if m = 0 then
    ∫ z, A (x + Real.sqrt v * z) ∂(gaussianReal 0 1)
  else
    (1 / m) * Real.log (∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))

@[simp] theorem parisiStep_zero_var (m : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    parisiStep m 0 A x = A x := by
  by_cases hm : m = 0
  · simp only [parisiStep, ite_eq_left hm, Real.sqrt_zero, zero_mul, add_zero]
    rw [integral_const, probReal_univ, one_smul]
  · simp only [parisiStep, ite_eq_right hm, Real.sqrt_zero, zero_mul, add_zero]
    rw [integral_const, probReal_univ, one_smul, Real.log_exp]
    field_simp

theorem parisiStep_eq_T {m : ℝ} (hm : m ≠ 0) (v : ℝ≥0) {A : ℝ → ℝ} (hA : Measurable A)
    (x : ℝ) :
    parisiStep m (v : ℝ) A x = Parisi.T m v A x := by
  have hf : Measurable (fun y : ℝ => Real.exp (m * A y)) :=
    Real.continuous_exp.measurable.comp (hA.const_mul m)
  rw [parisiStep, ite_eq_right hm, Parisi.T,
      integral_comp_sqrt_mul_gaussianReal v hf x]

theorem parisiStep_dist_le {m v ε x : ℝ} {A A' : ℝ → ℝ}
    (hε : ∀ y, |A y - A' y| ≤ ε)
    (hA : Integrable (fun z => A (x + Real.sqrt v * z)) (gaussianReal 0 1))
    (hA' : Integrable (fun z => A' (x + Real.sqrt v * z)) (gaussianReal 0 1))
    (hEA : Integrable (fun z => Real.exp (m * A (x + Real.sqrt v * z))) (gaussianReal 0 1))
    (hEA' : Integrable (fun z => Real.exp (m * A' (x + Real.sqrt v * z))) (gaussianReal 0 1)) :
    |parisiStep m v A x - parisiStep m v A' x| ≤ ε := by
  classical
  by_cases hm : m = 0
  · simp only [parisiStep, ite_eq_left hm]
    rw [← integral_sub hA hA']
    calc |∫ z, (A (x + Real.sqrt v * z) - A' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1)|
        ≤ ∫ z, |A (x + Real.sqrt v * z) - A' (x + Real.sqrt v * z)| ∂(gaussianReal 0 1) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (μ := (gaussianReal 0 1))
              (f := fun z => A (x + Real.sqrt v * z) - A' (x + Real.sqrt v * z))
      _ ≤ ∫ _z : ℝ, ε ∂(gaussianReal 0 1) :=
          integral_mono (hA.sub hA').abs (integrable_const ε)
            (fun z => hε (x + Real.sqrt v * z))
      _ = ε := by simp
  · have hmabs : (0 : ℝ) < |m| := abs_pos.2 hm
    have hIpos : 0 < ∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1) :=
      integral_exp_pos hEA
    have hI'pos : 0 < ∫ z, Real.exp (m * A' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1) :=
      integral_exp_pos hEA'
    have key : ∀ B B' : ℝ → ℝ,
        (∀ y, |B y - B' y| ≤ ε) →
        Integrable (fun z => Real.exp (m * B (x + Real.sqrt v * z))) (gaussianReal 0 1) →
        Integrable (fun z => Real.exp (m * B' (x + Real.sqrt v * z))) (gaussianReal 0 1) →
        (∫ z, Real.exp (m * B (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          ≤ Real.exp (|m| * ε)
            * ∫ z, Real.exp (m * B' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1) := by
      intro B B' hBB hEB hEB'
      have hpt : ∀ z : ℝ,
          Real.exp (m * B (x + Real.sqrt v * z))
            ≤ Real.exp (|m| * ε) * Real.exp (m * B' (x + Real.sqrt v * z)) := by
        intro z
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : m * (B (x + Real.sqrt v * z) - B' (x + Real.sqrt v * z)) ≤ |m| * ε := by
          calc m * (B (x + Real.sqrt v * z) - B' (x + Real.sqrt v * z))
              ≤ |m * (B (x + Real.sqrt v * z) - B' (x + Real.sqrt v * z))| := le_abs_self _
            _ = |m| * |B (x + Real.sqrt v * z) - B' (x + Real.sqrt v * z)| := abs_mul _ _
            _ ≤ |m| * ε :=
                mul_le_mul_of_nonneg_left (hBB (x + Real.sqrt v * z)) (abs_nonneg m)
        linarith
      calc (∫ z, Real.exp (m * B (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          ≤ ∫ z, Real.exp (|m| * ε) * Real.exp (m * B' (x + Real.sqrt v * z))
              ∂(gaussianReal 0 1) :=
            integral_mono hEB (hEB'.const_mul _) hpt
        _ = Real.exp (|m| * ε)
              * ∫ z, Real.exp (m * B' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1) :=
            integral_const_mul _ _
    have hεsymm : ∀ y, |A' y - A y| ≤ ε := by
      intro y
      rw [abs_sub_comm]
      exact hε y
    have h1 := key A A' hε hEA hEA'
    have h2 := key A' A hεsymm hEA' hEA
    have hlog1 :
        Real.log (∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          - Real.log (∫ z, Real.exp (m * A' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          ≤ |m| * ε := by
      have h := Real.log_le_log hIpos h1
      rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hI'pos), Real.log_exp] at h
      linarith
    have hlog2 :
        Real.log (∫ z, Real.exp (m * A' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          - Real.log (∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          ≤ |m| * ε := by
      have h := Real.log_le_log hI'pos h2
      rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hIpos), Real.log_exp] at h
      linarith
    have habs :
        |Real.log (∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
          - Real.log (∫ z, Real.exp (m * A' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))|
          ≤ |m| * ε := abs_le.2 ⟨by linarith, hlog1⟩
    simp only [parisiStep, ite_eq_right hm]
    rw [← mul_sub, abs_mul, abs_one_div]
    calc 1 / |m|
          * |Real.log (∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))
              - Real.log (∫ z, Real.exp (m * A' (x + Real.sqrt v * z)) ∂(gaussianReal 0 1))|
        ≤ 1 / |m| * (|m| * ε) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ε := by field_simp

theorem hasLinearGrowth_parisiStep {A : ℝ → ℝ}
    (hA : HasLinearGrowth A) (hmeas : Measurable A) (m v : ℝ) :
    HasLinearGrowth (parisiStep m v A) := by
  classical
  obtain ⟨C, D, hC, hD, hb⟩ := hA
  have hshift : ∀ x z : ℝ,
      |A (x + Real.sqrt v * z)| ≤ (C + D * |x|) + (D * |Real.sqrt v|) * |z| := by
    intro x z
    refine (hb _).trans ?_
    have habs : |x + Real.sqrt v * z| ≤ |x| + |Real.sqrt v| * |z| := by
      calc |x + Real.sqrt v * z| ≤ |x| + |Real.sqrt v * z| := abs_add_le _ _
        _ = |x| + |Real.sqrt v| * |z| := by rw [abs_mul]
    nlinarith [abs_nonneg z, abs_nonneg (Real.sqrt v)]
  by_cases hm : m = 0
  ·
    set M : ℝ := ∫ z, |z| ∂(gaussianReal 0 1) with hMdef
    have hM0 : 0 ≤ M := integral_nonneg (fun z => abs_nonneg z)
    refine ⟨C + (D * |Real.sqrt v|) * M, D, by positivity, hD, fun x => ?_⟩
    simp only [parisiStep, ite_eq_left hm]
    have hint : Integrable (fun z => A (x + Real.sqrt v * z)) (gaussianReal 0 1) :=
      integrable_of_hasLinearGrowth ⟨C, D, hC, hD, hb⟩ hmeas x v
    have hdom : Integrable
        (fun z : ℝ => (C + D * |x|) + (D * |Real.sqrt v|) * |z|) (gaussianReal 0 1) :=
      (integrable_const _).add ((integrable_id_stdGaussian.abs).const_mul _)
    calc |∫ z, A (x + Real.sqrt v * z) ∂(gaussianReal 0 1)|
        ≤ ∫ z, |A (x + Real.sqrt v * z)| ∂(gaussianReal 0 1) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := (gaussianReal 0 1))
              (f := fun z => A (x + Real.sqrt v * z))
      _ ≤ ∫ z, ((C + D * |x|) + (D * |Real.sqrt v|) * |z|) ∂(gaussianReal 0 1) :=
          integral_mono hint.abs hdom (fun z => hshift x z)
      _ = (C + D * |x|) + (D * |Real.sqrt v|) * M := by
          rw [integral_add (integrable_const _)
                ((integrable_id_stdGaussian.abs).const_mul _),
            integral_const_mul]
          simp [hMdef, probReal_univ]
      _ = (C + (D * |Real.sqrt v|) * M) + D * |x| := by ring
  ·
    have hmabs : (0 : ℝ) < |m| := abs_pos.2 hm
    set a : ℝ := |m| * (D * |Real.sqrt v|) with hadef
    set K : ℝ := ∫ z, Real.exp (a * |z|) ∂(gaussianReal 0 1) with hKdef
    set K' : ℝ := ∫ z, Real.exp (-a * |z|) ∂(gaussianReal 0 1) with hK'def
    have hKpos : 0 < K := integral_exp_pos (integrable_exp_abs_mul_stdGaussian a)
    have hK'pos : 0 < K' := integral_exp_pos (integrable_exp_abs_mul_stdGaussian (-a))
    set E : ℝ := |Real.log K| + |Real.log K'| with hEdef
    refine ⟨C + E / |m|, D, by positivity, hD, fun x => ?_⟩
    simp only [parisiStep, ite_eq_right hm]
    set I : ℝ := ∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1) with hIdef
    have hIint : Integrable
        (fun z => Real.exp (m * A (x + Real.sqrt v * z))) (gaussianReal 0 1) :=
      integrable_exp_mul_of_hasLinearGrowth ⟨C, D, hC, hD, hb⟩ hmeas m x v
    have hIpos : 0 < I := integral_exp_pos hIint
    set B : ℝ := |m| * (C + D * |x|) with hBdef
    have hB0 : 0 ≤ B := by positivity
    have hkey : ∀ z : ℝ, |m| * |A (x + Real.sqrt v * z)| ≤ B + a * |z| := by
      intro z
      have h := mul_le_mul_of_nonneg_left (hshift x z) (abs_nonneg m)
      calc |m| * |A (x + Real.sqrt v * z)|
          ≤ |m| * ((C + D * |x|) + (D * |Real.sqrt v|) * |z|) := h
        _ = B + a * |z| := by rw [hBdef, hadef]; ring
    have hup : I ≤ Real.exp B * K := by
      have hpt : ∀ z : ℝ,
          Real.exp (m * A (x + Real.sqrt v * z))
            ≤ Real.exp B * Real.exp (a * |z|) := by
        intro z
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : m * A (x + Real.sqrt v * z) ≤ |m| * |A (x + Real.sqrt v * z)| := by
          calc m * A (x + Real.sqrt v * z) ≤ |m * A (x + Real.sqrt v * z)| := le_abs_self _
            _ = |m| * |A (x + Real.sqrt v * z)| := abs_mul _ _
        linarith [hkey z]
      calc I ≤ ∫ z, Real.exp B * Real.exp (a * |z|) ∂(gaussianReal 0 1) :=
            integral_mono hIint ((integrable_exp_abs_mul_stdGaussian a).const_mul _) hpt
        _ = Real.exp B * K := integral_const_mul _ _
    have hlow : Real.exp (-B) * K' ≤ I := by
      have hpt : ∀ z : ℝ,
          Real.exp (-B) * Real.exp (-a * |z|)
            ≤ Real.exp (m * A (x + Real.sqrt v * z)) := by
        intro z
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : -(|m| * |A (x + Real.sqrt v * z)|) ≤ m * A (x + Real.sqrt v * z) := by
          calc -(|m| * |A (x + Real.sqrt v * z)|)
              = -|m * A (x + Real.sqrt v * z)| := by rw [abs_mul]
            _ ≤ m * A (x + Real.sqrt v * z) := neg_abs_le _
        linarith [hkey z]
      calc Real.exp (-B) * K'
          = ∫ z, Real.exp (-B) * Real.exp (-a * |z|) ∂(gaussianReal 0 1) :=
            (integral_const_mul _ _).symm
        _ ≤ I :=
            integral_mono ((integrable_exp_abs_mul_stdGaussian (-a)).const_mul _) hIint hpt
    have hlogup : Real.log I ≤ B + Real.log K := by
      have h := Real.log_le_log hIpos hup
      rwa [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hKpos), Real.log_exp] at h
    have hloglow : -B + Real.log K' ≤ Real.log I := by
      have h := Real.log_le_log (by positivity) hlow
      rwa [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hK'pos), Real.log_exp] at h
    have habsI : |Real.log I| ≤ B + E := by
      refine abs_le.2 ⟨?_, ?_⟩
      · have h1 : -Real.log K' ≤ |Real.log K'| := neg_le_abs _
        have h2 : (0 : ℝ) ≤ |Real.log K| := abs_nonneg _
        rw [hEdef]
        linarith
      · have h1 : Real.log K ≤ |Real.log K| := le_abs_self _
        have h2 : (0 : ℝ) ≤ |Real.log K'| := abs_nonneg _
        rw [hEdef]
        linarith
    rw [abs_mul, abs_one_div]
    calc 1 / |m| * |Real.log I|
        ≤ 1 / |m| * (B + E) := mul_le_mul_of_nonneg_left habsI (by positivity)
      _ = (C + E / |m|) + D * |x| := by
          rw [hBdef]
          field_simp
          ring

theorem parisiStep_lipschitz {m v L : ℝ} {A : ℝ → ℝ}
    (hL : ∀ y y', |A y - A y'| ≤ L * |y - y'|)
    (hA : HasLinearGrowth A) (hmeas : Measurable A) (x x' : ℝ) :
    |parisiStep m v A x - parisiStep m v A x'| ≤ L * |x - x'| := by
  classical
  set c : ℝ := x' - x with hc
  set A' : ℝ → ℝ := fun y => A (y + c) with hA'def

  have hmeas' : Measurable A' := hmeas.comp (measurable_id.add_const c)
  have hgrow' : HasLinearGrowth A' := by
    obtain ⟨C, D, hC, hD, hb⟩ := hA
    refine ⟨C + D * |c|, D, by positivity, hD, fun y => ?_⟩
    refine (hb (y + c)).trans ?_
    have htri : |y + c| ≤ |y| + |c| := abs_add_le _ _
    nlinarith [abs_nonneg y, abs_nonneg c]

  have hshift : ∀ z : ℝ, A' (x + Real.sqrt v * z) = A (x' + Real.sqrt v * z) := by
    intro z
    show A (x + Real.sqrt v * z + c) = A (x' + Real.sqrt v * z)
    congr 1
    rw [hc]; ring
  have heq : parisiStep m v A' x = parisiStep m v A x' := by
    simp only [parisiStep]
    by_cases hm : m = 0
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact integral_congr_ae (Filter.Eventually.of_forall hshift)
    · rw [ite_eq_right hm, ite_eq_right hm]
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
      show Real.exp (m * A' (x + Real.sqrt v * z))
          = Real.exp (m * A (x' + Real.sqrt v * z))
      rw [hshift z]
  have hunif : ∀ y, |A y - A' y| ≤ L * |x - x'| := by
    intro y
    have h := hL y (y + c)
    have hrw : |y - (y + c)| = |x - x'| := by
      rw [show y - (y + c) = -c by ring, abs_neg, hc, abs_sub_comm]
    rwa [hrw] at h
  rw [← heq]
  exact parisiStep_dist_le hunif
    (integrable_of_hasLinearGrowth hA hmeas x v)
    (integrable_of_hasLinearGrowth hgrow' hmeas' x v)
    (integrable_exp_mul_of_hasLinearGrowth hA hmeas m x v)
    (integrable_exp_mul_of_hasLinearGrowth hgrow' hmeas' m x v)

theorem abs_inv_mul_sub_le_of_bounds {X c mm B : ℝ} (hmm : mm ≠ 0) (_hB : 0 ≤ B)
    (h1 : mm * c ≤ X) (h2 : X ≤ mm * c + B * mm ^ 2 / 2) :
    |1 / mm * X - c| ≤ |mm| * B / 2 := by
  have hmpos : 0 < |mm| := abs_pos.2 hmm
  have hid : mm * (1 / mm * X - c) = X - mm * c := by field_simp
  have habs : |mm| * |1 / mm * X - c| = |X - mm * c| := by
    rw [← abs_mul, hid]
  have hb : |X - mm * c| ≤ B * mm ^ 2 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hsq : |mm| * |mm| = mm ^ 2 := by
    rw [abs_mul_abs_self]; ring
  refine le_of_mul_le_mul_left ?_ hmpos
  calc |mm| * |1 / mm * X - c| = |X - mm * c| := habs
    _ ≤ B * mm ^ 2 / 2 := hb
    _ = |mm| * (|mm| * B / 2) := by
        rw [show |mm| * (|mm| * B / 2) = |mm| * |mm| * B / 2 by ring, hsq]
        ring

theorem abs_parisiStep_sub_self_le {A : ℝ → ℝ} {L m w : ℝ}
    (hL : 0 < L) (hw : 0 < w) (hm : m ≠ 0)
    (hLip : ∀ y y', |A y - A y'| ≤ L * |y - y'|)
    (hA : HasLinearGrowth A) (hmeas : Measurable A) (x : ℝ) :
    |parisiStep m w A x - A x|
      ≤ L * Real.sqrt w * (∫ z, |z| ∂(gaussianReal 0 1)) + |m| * (L ^ 2 * w) / 2 := by
  classical
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  have hLw : 0 < L * Real.sqrt w := mul_pos hL hsw
  have hfmeas : Measurable (fun z : ℝ => A (x + Real.sqrt w * z)) :=
    hmeas.comp (by fun_prop)
  have hfint : Integrable (fun z : ℝ => A (x + Real.sqrt w * z)) (gaussianReal 0 1) :=
    integrable_of_hasLinearGrowth hA hmeas x w
  have hexpint : Integrable
      (fun z : ℝ => Real.exp (m * A (x + Real.sqrt w * z))) (gaussianReal 0 1) :=
    integrable_exp_mul_of_hasLinearGrowth hA hmeas m x w
  have hIpos : 0 < ∫ z, Real.exp (m * A (x + Real.sqrt w * z)) ∂(gaussianReal 0 1) :=
    integral_exp_pos hexpint

  have hfLip : LipschitzWith (L * Real.sqrt w).toNNReal
      (fun z : ℝ => A (x + Real.sqrt w * z)) := by
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hLw.le]
    have h := hLip (x + Real.sqrt w * z) (x + Real.sqrt w * z')
    have hrw : |x + Real.sqrt w * z - (x + Real.sqrt w * z')| = Real.sqrt w * |z - z'| := by
      rw [show x + Real.sqrt w * z - (x + Real.sqrt w * z') = Real.sqrt w * (z - z') by ring,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg w)]
    rw [hrw] at h
    calc |A (x + Real.sqrt w * z) - A (x + Real.sqrt w * z')|
        ≤ L * (Real.sqrt w * |z - z'|) := h
      _ = L * Real.sqrt w * |z - z'| := by ring

  have hherbst := gaussianReal_mgf_le_of_lipschitz
    (fun z : ℝ => A (x + Real.sqrt w * z)) (L * Real.sqrt w) hLw hfLip hfmeas m
  have hmgf_eq : mgf (fun z : ℝ => A (x + Real.sqrt w * z)
        - ∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)) (gaussianReal 0 1) m
      = Real.exp (-(m * ∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)))
        * ∫ z, Real.exp (m * A (x + Real.sqrt w * z)) ∂(gaussianReal 0 1) := by
    simp only [mgf]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    show Real.exp (m * (A (x + Real.sqrt w * z)
        - ∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)))
      = Real.exp (-(m * ∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)))
        * Real.exp (m * A (x + Real.sqrt w * z))
    rw [← Real.exp_add]
    congr 1
    ring
  have hupper : Real.log (∫ z, Real.exp (m * A (x + Real.sqrt w * z)) ∂(gaussianReal 0 1))
      ≤ m * (∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1))
        + (L ^ 2 * w) * m ^ 2 / 2 := by
    rw [hmgf_eq] at hherbst
    have h := Real.log_le_log (by positivity) hherbst
    rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hIpos), Real.log_exp, Real.log_exp] at h
    have hsq : (L * Real.sqrt w) ^ 2 = L ^ 2 * w := by
      rw [mul_pow, Real.sq_sqrt hw.le]
    rw [hsq] at h
    linarith

  have hlower : m * (∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1))
      ≤ Real.log (∫ z, Real.exp (m * A (x + Real.sqrt w * z)) ∂(gaussianReal 0 1)) := by
    have hlogint : Integrable
        (fun z : ℝ => Real.log (Real.exp (m * A (x + Real.sqrt w * z))))
        (gaussianReal 0 1) := by
      simpa [Real.log_exp] using hfint.const_mul m
    have h := integral_log_le_log_integral (μ := gaussianReal 0 1)
      (W := fun z : ℝ => Real.exp (m * A (x + Real.sqrt w * z)))
      (fun z => Real.exp_pos _) hexpint hlogint
    simpa [Real.log_exp, integral_const_mul] using h

  have hTc : |parisiStep m w A x
      - ∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)| ≤ |m| * (L ^ 2 * w) / 2 := by
    rw [parisiStep, ite_eq_right hm]
    exact abs_inv_mul_sub_le_of_bounds hm (by positivity) hlower hupper
  have hcA : |(∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)) - A x|
      ≤ L * Real.sqrt w * ∫ z, |z| ∂(gaussianReal 0 1) :=
    abs_integral_shift_sub_le hL.le hLip hA hmeas x w
  calc |parisiStep m w A x - A x|
      ≤ |parisiStep m w A x - ∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)|
          + |(∫ y, A (x + Real.sqrt w * y) ∂(gaussianReal 0 1)) - A x| :=
        abs_sub_le _ _ _
    _ ≤ |m| * (L ^ 2 * w) / 2 + L * Real.sqrt w * ∫ z, |z| ∂(gaussianReal 0 1) := by
        linarith [hTc, hcA]
    _ = L * Real.sqrt w * (∫ z, |z| ∂(gaussianReal 0 1)) + |m| * (L ^ 2 * w) / 2 := by ring

theorem hasParisiC2_parisiStep {A A' A'' : ℝ → ℝ} {m v : ℝ}
    (hm : m ≠ 0) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hA : HasParisiC2 A A' A'')
    (hgrow : HasLinearGrowth A) (hmeas : Measurable A) (hmeas' : Measurable A')
    (hmeas'' : Measurable A'') :
    HasParisiC2 (parisiStep m v A) (stepD1 A A' m v) (stepD2 A A' A'' m v) := by
  have hA'bd : ∀ y, |A' y| ≤ 1 := fun y => hA.abs_first_le_one y
  have hA''bd : ∀ y, |A'' y| ≤ 1 := fun y => hA.abs_second_le_one y
  obtain ⟨hd1, hd2, hnn, hle⟩ := hA
  have hstep : parisiStep m v A
      = fun t : ℝ => (1 / m)
        * Real.log (∫ z, Real.exp (m * A (t + Real.sqrt v * z))
            ∂(gaussianReal 0 1)) := by
    funext t
    rw [parisiStep, ite_eq_right hm]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hstep]
    exact hasDerivAt_stepD1 hm hd1 hA'bd hgrow hmeas hmeas' x
  · exact hasDerivAt_stepD2 hm hd1 hd2 hA'bd hA''bd hgrow hmeas hmeas' hmeas'' x
  · exact smoothing_second_deriv_nonneg hm0 hA'bd hA''bd hnn hgrow hmeas hmeas' hmeas'' x
  · exact smoothing_second_deriv_le hm0 hm1 hA'bd hA''bd hle hgrow hmeas hmeas' hmeas'' x

noncomputable def parisiF {k : ℕ} (s : RSBScheme k) (β : ℝ) : ℕ → (ℝ → ℝ)
  | 0 => fun x => Real.log (Real.cosh x)
  | j + 1 =>
      parisiStep (s.m (k + 1 - j)) (β ^ 2 * (s.q (k + 2 - j) - s.q (k + 1 - j)))
        (parisiF s β j)

theorem parisiF_props {k : ℕ} (s : RSBScheme k) (β : ℝ) : ∀ j : ℕ,
    Measurable (parisiF s β j)
      ∧ HasLinearGrowth (parisiF s β j)
      ∧ ∀ x x' : ℝ, |parisiF s β j x - parisiF s β j x'| ≤ |x - x'| := by
  intro j
  induction j with
  | zero =>
      refine ⟨?_, hasLinearGrowth_log_cosh, fun x x' => log_cosh_dist_le x x'⟩
      exact (Real.continuous_cosh.log (fun y => ne_of_gt (Real.cosh_pos y))).measurable
  | succ j ih =>
      obtain ⟨hmeas, hgrow, hlip⟩ := ih
      have hlip' : ∀ y y' : ℝ,
          |parisiF s β j y - parisiF s β j y'| ≤ 1 * |y - y'| := by
        intro y y'
        simpa using hlip y y'
      have hstep : ∀ x x' : ℝ,
          |parisiF s β (j + 1) x - parisiF s β (j + 1) x'| ≤ |x - x'| := by
        intro x x'
        have h := parisiStep_lipschitz (m := s.m (k + 1 - j))
          (v := β ^ 2 * (s.q (k + 2 - j) - s.q (k + 1 - j))) (L := 1)
          hlip' hgrow hmeas x x'
        rw [one_mul] at h

        exact h
      have hgrow' : HasLinearGrowth (parisiF s β (j + 1)) :=
        hasLinearGrowth_parisiStep hgrow hmeas _ _
      have hmeas' : Measurable (parisiF s β (j + 1)) := by
        have hL : LipschitzWith 1 (parisiF s β (j + 1)) := by
          refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
          rw [Real.dist_eq, Real.dist_eq]
          simpa using hstep a b
        exact hL.continuous.measurable
      exact ⟨hmeas', hgrow', hstep⟩

theorem parisiF_measurable {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    Measurable (parisiF s β j) := (parisiF_props s β j).1

theorem parisiF_hasLinearGrowth {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    HasLinearGrowth (parisiF s β j) := (parisiF_props s β j).2.1

theorem parisiF_lipschitz {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) (x x' : ℝ) :
    |parisiF s β j x - parisiF s β j x'| ≤ |x - x'| := (parisiF_props s β j).2.2 x x'

noncomputable def parisiFunctional {k : ℕ} (s : RSBScheme k) (β h : ℝ) : ℝ :=
  Real.log 2 + parisiF s β (k + 2) h
    - (β ^ 2 / 4) * ∑ p ∈ Finset.range (k + 1), s.m (p + 1) * (s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2)

namespace RSBScheme

variable {k : ℕ} (s : RSBScheme k)

lemma m_mono' : ∀ b, b ≤ k + 1 → ∀ a, a ≤ b → s.m a ≤ s.m b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      exact le_of_eq (congrArg s.m (Nat.le_zero.mp ha))
  | succ b ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · have h1 : s.m a ≤ s.m b := ih (by omega) a (Nat.lt_succ_iff.mp h)
        have h2 : s.m b ≤ s.m (b + 1) := s.m_mono b (by omega)
        linarith
      · exact le_of_eq (congrArg s.m (le_antisymm ha h))

lemma q_mono' : ∀ b, b ≤ k + 2 → ∀ a, a ≤ b → s.q a ≤ s.q b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      exact le_of_eq (congrArg s.q (Nat.le_zero.mp ha))
  | succ b ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · have h1 : s.q a ≤ s.q b := ih (by omega) a (Nat.lt_succ_iff.mp h)
        have h2 : s.q b ≤ s.q (b + 1) := s.q_mono b (by omega)
        linarith
      · exact le_of_eq (congrArg s.q (le_antisymm ha h))

lemma m_le_one {p : ℕ} (hp : p ≤ k + 1) : s.m p ≤ 1 := by
  have h := s.m_mono' (k + 1) le_rfl p hp
  rwa [s.m_top] at h

lemma q_nonneg {p : ℕ} (hp : p ≤ k + 2) : 0 ≤ s.q p := by
  have h := s.q_mono' p hp 0 (Nat.zero_le p)
  rwa [s.q_zero] at h

end RSBScheme

lemma parisiStep_nonneg {m v : ℝ} {A : ℝ → ℝ} (hA : ∀ y, 0 ≤ A y) (x : ℝ) :
    0 ≤ parisiStep m v A x := by
  rw [parisiStep]
  split_ifs with hm
  · exact integral_nonneg (fun z => hA _)
  · set I : ℝ := ∫ z, Real.exp (m * A (x + Real.sqrt v * z)) ∂(gaussianReal 0 1) with hIdef
    have hI0 : 0 ≤ I := integral_nonneg (fun z => (Real.exp_pos _).le)
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hIle : I ≤ 1 := by
        by_cases hint : Integrable
            (fun z : ℝ => Real.exp (m * A (x + Real.sqrt v * z))) (gaussianReal 0 1)
        · have hmono : I ≤ ∫ _z : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) := by
            refine integral_mono hint (integrable_const 1) (fun z => ?_)
            have hle : m * A (x + Real.sqrt v * z) ≤ 0 := by
              nlinarith [hA (x + Real.sqrt v * z)]
            calc Real.exp (m * A (x + Real.sqrt v * z)) ≤ Real.exp 0 :=
                  Real.exp_le_exp.2 hle
              _ = 1 := Real.exp_zero
          simpa using hmono
        · rw [hIdef, integral_undef hint]; norm_num
      have hlog : Real.log I ≤ 0 := Real.log_nonpos hI0 hIle
      have hminv : 1 / m < 0 := div_neg_of_pos_of_neg one_pos hneg
      nlinarith
    · have hcase : (1 : ℝ) ≤ I ∨ I = 0 := by
        by_cases hint : Integrable
            (fun z : ℝ => Real.exp (m * A (x + Real.sqrt v * z))) (gaussianReal 0 1)
        · left
          have hmono : (∫ _z : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) ≤ I := by
            refine integral_mono (integrable_const 1) hint (fun z => ?_)
            have hle : (0 : ℝ) ≤ m * A (x + Real.sqrt v * z) :=
              mul_nonneg hpos.le (hA _)
            calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
              _ ≤ Real.exp (m * A (x + Real.sqrt v * z)) := Real.exp_le_exp.2 hle
          simpa using hmono
        · right; rw [hIdef, integral_undef hint]
      have hminv : 0 < 1 / m := div_pos one_pos hpos
      rcases hcase with h1 | h1
      · exact mul_nonneg hminv.le (Real.log_nonneg h1)
      · rw [h1, Real.log_zero, mul_zero]

lemma parisiF_nonneg {k : ℕ} (s : RSBScheme k) (β : ℝ) :
    ∀ (j : ℕ) (x : ℝ), 0 ≤ parisiF s β j x := by
  intro j
  induction j with
  | zero => intro x; exact log_cosh_nonneg x
  | succ j ih => intro x; exact parisiStep_nonneg (fun y => ih y) x

lemma sum_correction_le_one {k : ℕ} (s : RSBScheme k) :
    (∑ p ∈ Finset.range (k + 1), s.m (p + 1) * (s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2)) ≤ 1 := by
  have hterm : ∀ p ∈ Finset.range (k + 1),
      s.m (p + 1) * (s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2)
        ≤ s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2 := by
    intro p hp
    have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hm1 : s.m (p + 1) ≤ 1 := s.m_le_one (by omega)
    have hq1 : 0 ≤ s.q (p + 1) := s.q_nonneg (by omega)
    have hqle : s.q (p + 1) ≤ s.q (p + 2) := s.q_mono (p + 1) (by omega)
    have hsq : s.q (p + 1) ^ 2 ≤ s.q (p + 2) ^ 2 := by nlinarith
    nlinarith
  calc
    (∑ p ∈ Finset.range (k + 1), s.m (p + 1) * (s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2))
        ≤ ∑ p ∈ Finset.range (k + 1), (s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = s.q (k + 2) ^ 2 - s.q 1 ^ 2 := by
          simpa using Finset.sum_range_sub (fun i => s.q (i + 1) ^ 2) (k + 1)
    _ ≤ 1 := by
          rw [s.q_top]
          nlinarith [sq_nonneg (s.q 1)]

theorem parisiFunctional_ge {k : ℕ} (s : RSBScheme k) (β h : ℝ) :
    Real.log 2 - β ^ 2 / 4 ≤ parisiFunctional s β h := by
  have hF : 0 ≤ parisiF s β (k + 2) h := parisiF_nonneg s β (k + 2) h
  have hS := sum_correction_le_one s
  have hb : (0 : ℝ) ≤ β ^ 2 / 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hS hb
  rw [parisiFunctional]
  linarith

noncomputable def rsScheme (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : RSBScheme 0 where
  m := fun p => if p = 0 then 0 else 1
  q := fun p => if p = 0 then 0 else if p = 1 then q else 1
  m_zero := by simp
  m_top := by simp
  m_mono := by
    intro p hp
    have : p = 0 := Nat.le_zero.mp hp
    subst this
    norm_num
  q_zero := by simp
  q_top := by simp
  q_mono := by
    intro p hp
    have hp' : p ≤ 1 := by simpa using hp
    interval_cases p <;> simp [hq0, hq1]

theorem parisiFunctional_rsScheme (β h q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    parisiFunctional (rsScheme q hq0 hq1) β h
      = Real.log 2
        + (∫ z, Real.log (Real.cosh (β * Real.sqrt q * z + h)) ∂(gaussianReal 0 1))
        + (β ^ 2 / 4) * (1 - q) ^ 2 := by
  classical
  set s := rsScheme q hq0 hq1 with hs
  have hm0 : s.m 0 = 0 := by simp [hs, rsScheme]
  have hm1 : s.m 1 = 1 := by simp [hs, rsScheme]
  have hqq0 : s.q 0 = 0 := by simp [hs, rsScheme]
  have hqq1 : s.q 1 = q := by simp [hs, rsScheme]
  have hqq2 : s.q 2 = 1 := by simp [hs, rsScheme]
  have hv1 : (0:ℝ) ≤ β ^ 2 * (1 - q) := mul_nonneg (sq_nonneg β) (by linarith)
  have hlogcosh_cont : Continuous (fun y : ℝ => Real.log (Real.cosh y)) :=
    Real.continuous_cosh.log (fun y => ne_of_gt (Real.cosh_pos y))

  have hF1 : parisiF s β 1
      = fun x => Real.log (Real.cosh x) + β ^ 2 * (1 - q) / 2 := by
    funext x
    show parisiStep (s.m 1) (β ^ 2 * (s.q 2 - s.q 1)) (parisiF s β 0) x = _
    rw [hm1, hqq2, hqq1, parisiStep, ite_eq_right (one_ne_zero)]
    have hpt : ∀ z : ℝ,
        Real.exp (1 * parisiF s β 0 (x + Real.sqrt (β ^ 2 * (1 - q)) * z))
          = Real.cosh (x + Real.sqrt (β ^ 2 * (1 - q)) * z) := by
      intro z
      show Real.exp (1 * Real.log (Real.cosh _)) = _
      rw [one_mul, Real.exp_log (Real.cosh_pos _)]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_cosh_add_mul_stdGaussian x (Real.sqrt (β ^ 2 * (1 - q))),
        Real.sq_sqrt hv1,
        Real.log_mul (ne_of_gt (Real.cosh_pos x)) (Real.exp_ne_zero _),
        Real.log_exp]
    ring

  have hsq : Real.sqrt (β ^ 2 * q) = |β| * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  have hF0 : parisiF s β 2 h
      = (∫ z, Real.log (Real.cosh (h + |β| * Real.sqrt q * z)) ∂(gaussianReal 0 1))
          + β ^ 2 * (1 - q) / 2 := by
    show parisiStep (s.m 0) (β ^ 2 * (s.q 1 - s.q 0)) (parisiF s β 1) h = _
    rw [hm0, hqq1, hqq0, sub_zero, parisiStep, ite_eq_left rfl, hF1, hsq]
    rw [integral_add (integrable_log_cosh_stdGaussian (|β| * Real.sqrt q) h)
        (integrable_const _)]
    simp

  have hsum : (∑ p ∈ Finset.range (0 + 1),
      s.m (p + 1) * (s.q (p + 2) ^ 2 - s.q (p + 1) ^ 2)) = 1 * (1 - q ^ 2) := by
    simp [hm1, hqq1, hqq2]

  have hrefl :
      (∫ z, Real.log (Real.cosh (h + |β| * Real.sqrt q * z)) ∂(gaussianReal 0 1))
        = ∫ z, Real.log (Real.cosh (β * Real.sqrt q * z + h)) ∂(gaussianReal 0 1) := by
    rcases le_or_gt 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
      show Real.log (Real.cosh (h + β * Real.sqrt q * z))
          = Real.log (Real.cosh (β * Real.sqrt q * z + h))
      rw [add_comm]
    · rw [abs_of_neg hβ]
      have hre := integral_reflect_stdGaussian
        (f := fun y : ℝ => Real.log (Real.cosh y)) hlogcosh_cont (β * Real.sqrt q) h
      rw [show -β * Real.sqrt q = -(β * Real.sqrt q) by ring, ← hre]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
      show Real.log (Real.cosh (h + β * Real.sqrt q * z))
          = Real.log (Real.cosh (β * Real.sqrt q * z + h))
      rw [add_comm]
  rw [parisiFunctional, hF0, hsum, hrefl]
  ring

theorem parisiStep_zero_sandwich {A : ℝ → ℝ} {m v : ℝ}
    (hm : 0 < m) (hv : 0 ≤ v)
    (hLip : ∀ y y', |A y - A y'| ≤ |y - y'|)
    (hA : HasLinearGrowth A) (hmeas : Measurable A) (x : ℝ) :
    parisiStep 0 v A x ≤ parisiStep m v A x
      ∧ parisiStep m v A x ≤ parisiStep 0 v A x + m * v / 2 := by
  classical

  set f : ℝ → ℝ := fun z => A (x + Real.sqrt v * z) with hf
  have hfmeas : Measurable f := hmeas.comp ((measurable_id.const_mul (Real.sqrt v)).const_add x)
  have hfint : Integrable f (gaussianReal 0 1) := integrable_of_hasLinearGrowth hA hmeas x v
  have hfexp : Integrable (fun z => Real.exp (m * f z)) (gaussianReal 0 1) :=
    integrable_exp_mul_of_hasLinearGrowth hA hmeas m x v
  have hzero : parisiStep 0 v A x = ∫ z, f z ∂(gaussianReal 0 1) := by
    rw [parisiStep, ite_eq_left rfl]
  have hpos : parisiStep m v A x
      = (1 / m) * Real.log (∫ z, Real.exp (m * f z) ∂(gaussianReal 0 1)) := by
    rw [parisiStep, ite_eq_right hm.ne']
  rcases eq_or_lt_of_le hv with hv0 | hvpos
  ·
    have hfconst : ∀ z : ℝ, f z = A x := by
      intro z
      rw [hf]
      simp [← hv0]
    have h0 : parisiStep 0 v A x = A x := by
      rw [hzero]
      rw [show (∫ z, f z ∂(gaussianReal 0 1)) = ∫ _z : ℝ, A x ∂(gaussianReal 0 1) from
        integral_congr_ae (Filter.Eventually.of_forall hfconst)]
      simp
    have hm' : parisiStep m v A x = A x := by
      rw [hpos]
      rw [show (∫ z, Real.exp (m * f z) ∂(gaussianReal 0 1))
            = ∫ _z : ℝ, Real.exp (m * A x) ∂(gaussianReal 0 1) from
        integral_congr_ae (Filter.Eventually.of_forall (fun z => by
          show Real.exp (m * f z) = Real.exp (m * A x)
          rw [hfconst z]))]
      rw [integral_const, probReal_univ, one_smul, Real.log_exp]
      field_simp
    rw [h0, hm', ← hv0]
    constructor
    · exact le_rfl
    · simp
  ·
    have hsq : Real.sqrt v > 0 := Real.sqrt_pos.2 hvpos
    have hLipf : LipschitzWith (Real.sqrt v).toNNReal f := by
      refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg v)]
      have h := hLip (x + Real.sqrt v * z) (x + Real.sqrt v * z')
      rwa [show (x + Real.sqrt v * z) - (x + Real.sqrt v * z')
            = Real.sqrt v * (z - z') by ring,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h
    have hlow := SKMB.SpinGlass.integral_le_inv_mul_log_integral_exp (f := f) hm hfint hfexp
    have hhigh := SKMB.SpinGlass.inv_mul_log_integral_exp_le (f := f) (L := Real.sqrt v)
      hm hsq hLipf hfmeas hfexp
    rw [Real.sq_sqrt hv] at hhigh
    refine ⟨?_, ?_⟩
    · rw [hzero, hpos]; exact hlow
    · rw [hzero, hpos]
      calc (1 / m) * Real.log (∫ z, Real.exp (m * f z) ∂(gaussianReal 0 1))
          ≤ (∫ z, f z ∂(gaussianReal 0 1)) + m * v / 2 := hhigh

namespace RSBScheme

variable {k : ℕ} (s : RSBScheme k)

lemma m_nonneg {p : ℕ} (hp : p ≤ k + 1) : 0 ≤ s.m p := by
  have h := s.m_mono' p hp 0 (Nat.zero_le p)
  rwa [s.m_zero] at h

lemma q_le_one {p : ℕ} (hp : p ≤ k + 2) : s.q p ≤ 1 := by
  have h := s.q_mono' (k + 2) le_rfl p hp
  rwa [s.q_top] at h

end RSBScheme

noncomputable def parisiFRaw (k : ℕ) (m q : ℕ → ℝ) (β : ℝ) : ℕ → (ℝ → ℝ)
  | 0 => fun x => Real.log (Real.cosh x)
  | j + 1 =>
      parisiStep (m (k + 1 - j)) (β ^ 2 * (q (k + 2 - j) - q (k + 1 - j)))
        (parisiFRaw k m q β j)

noncomputable def parisiFunctionalRaw (k : ℕ) (m q : ℕ → ℝ) (β h : ℝ) : ℝ :=
  Real.log 2 + parisiFRaw k m q β (k + 2) h
    - (β ^ 2 / 4) * ∑ p ∈ Finset.range (k + 1), m (p + 1) * (q (p + 2) ^ 2 - q (p + 1) ^ 2)

theorem parisiF_eq_raw {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    parisiF s β j = parisiFRaw k s.m s.q β j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      show parisiStep (s.m (k + 1 - j)) (β ^ 2 * (s.q (k + 2 - j) - s.q (k + 1 - j)))
            (parisiF s β j)
          = parisiStep (s.m (k + 1 - j)) (β ^ 2 * (s.q (k + 2 - j) - s.q (k + 1 - j)))
            (parisiFRaw k s.m s.q β j)
      rw [ih]

theorem parisiFunctional_eq_raw {k : ℕ} (s : RSBScheme k) (β h : ℝ) :
    parisiFunctional s β h = parisiFunctionalRaw k s.m s.q β h := by
  rw [parisiFunctional, parisiFunctionalRaw, parisiF_eq_raw]

theorem parisiFRaw_congr {k : ℕ} {m m' q q' : ℕ → ℝ} (β : ℝ)
    (hm : ∀ p, p ≤ k + 1 → m p = m' p) (hq : ∀ p, p ≤ k + 2 → q p = q' p) (j : ℕ) :
    parisiFRaw k m q β j = parisiFRaw k m' q' β j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      show parisiStep (m (k + 1 - j)) (β ^ 2 * (q (k + 2 - j) - q (k + 1 - j)))
            (parisiFRaw k m q β j)
          = parisiStep (m' (k + 1 - j)) (β ^ 2 * (q' (k + 2 - j) - q' (k + 1 - j)))
            (parisiFRaw k m' q' β j)
      rw [ih, hm _ (by omega), hq _ (by omega), hq _ (by omega)]

theorem parisiFunctionalRaw_congr {k : ℕ} {m m' q q' : ℕ → ℝ} (β h : ℝ)
    (hm : ∀ p, p ≤ k + 1 → m p = m' p) (hq : ∀ p, p ≤ k + 2 → q p = q' p) :
    parisiFunctionalRaw k m q β h = parisiFunctionalRaw k m' q' β h := by
  have hsum : (∑ p ∈ Finset.range (k + 1), m (p + 1) * (q (p + 2) ^ 2 - q (p + 1) ^ 2))
      = ∑ p ∈ Finset.range (k + 1), m' (p + 1) * (q' (p + 2) ^ 2 - q' (p + 1) ^ 2) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    rw [hm (p + 1) (by omega), hq (p + 2) (by omega), hq (p + 1) (by omega)]
  rw [parisiFunctionalRaw, parisiFunctionalRaw, parisiFRaw_congr β hm hq (k + 2), hsum]

def admissible (k : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {p | (∀ n : ℕ, 0 ≤ p.1 n) ∧ (∀ n : ℕ, p.1 n ≤ 1)
     ∧ (∀ n : ℕ, 0 ≤ p.2 n) ∧ (∀ n : ℕ, p.2 n ≤ 1)
     ∧ p.1 0 = 0 ∧ p.1 (k + 1) = 1
     ∧ (∀ j : Fin (k + 1), p.1 (j : ℕ) ≤ p.1 ((j : ℕ) + 1))
     ∧ p.2 0 = 0 ∧ p.2 (k + 2) = 1
     ∧ (∀ j : Fin (k + 2), p.2 (j : ℕ) ≤ p.2 ((j : ℕ) + 1))}

theorem isClosed_admissible (k : ℕ) : IsClosed (admissible k) := by
  have hc1 : ∀ n : ℕ, Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 n :=
    fun n => (continuous_apply n).comp continuous_fst
  have hc2 : ∀ n : ℕ, Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.2 n :=
    fun n => (continuous_apply n).comp continuous_snd
  have key : admissible k =
      ((((((((((⋂ n : ℕ, {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 ≤ p.1 n}) ∩
      (⋂ n : ℕ, {p : (ℕ → ℝ) × (ℕ → ℝ) | p.1 n ≤ 1})) ∩
      (⋂ n : ℕ, {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 ≤ p.2 n})) ∩
      (⋂ n : ℕ, {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 n ≤ 1})) ∩
      {p : (ℕ → ℝ) × (ℕ → ℝ) | p.1 0 = 0}) ∩
      {p : (ℕ → ℝ) × (ℕ → ℝ) | p.1 (k + 1) = 1}) ∩
      (⋂ j : Fin (k + 1), {p : (ℕ → ℝ) × (ℕ → ℝ) | p.1 (j : ℕ) ≤ p.1 ((j : ℕ) + 1)})) ∩
      {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 0 = 0}) ∩
      {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 (k + 2) = 1}) ∩
      (⋂ j : Fin (k + 2), {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 (j : ℕ) ≤ p.2 ((j : ℕ) + 1)})) := by
    ext p
    simp only [admissible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [key]
  repeat' apply IsClosed.inter
  · exact isClosed_iInter fun n => isClosed_le continuous_const (hc1 n)
  · exact isClosed_iInter fun n => isClosed_le (hc1 n) continuous_const
  · exact isClosed_iInter fun n => isClosed_le continuous_const (hc2 n)
  · exact isClosed_iInter fun n => isClosed_le (hc2 n) continuous_const
  · exact isClosed_eq (hc1 0) continuous_const
  · exact isClosed_eq (hc1 (k + 1)) continuous_const
  · exact isClosed_iInter fun j => isClosed_le (hc1 _) (hc1 _)
  · exact isClosed_eq (hc2 0) continuous_const
  · exact isClosed_eq (hc2 (k + 2)) continuous_const
  · exact isClosed_iInter fun j => isClosed_le (hc2 _) (hc2 _)

theorem isCompact_admissible (k : ℕ) : IsCompact (admissible k) := by
  have hbox : IsCompact
      ((Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1)
        ×ˢ (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_admissible k) ?_
  rintro p ⟨h1, h2, h3, h4, -⟩
  exact ⟨fun n _ => ⟨h1 n, h2 n⟩, fun n _ => ⟨h3 n, h4 n⟩⟩

noncomputable def RSBScheme.toPair {k : ℕ} (s : RSBScheme k) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun n => s.m (min n (k + 1)), fun n => s.q (min n (k + 2)))

theorem RSBScheme.toPair_mem {k : ℕ} (s : RSBScheme k) : s.toPair ∈ admissible k := by
  refine ⟨fun n => s.m_nonneg (min_le_right _ _), fun n => s.m_le_one (min_le_right _ _),
    fun n => s.q_nonneg (min_le_right _ _), fun n => s.q_le_one (min_le_right _ _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s.m (min 0 (k + 1)) = 0
    rw [Nat.min_eq_left (Nat.zero_le _)]; exact s.m_zero
  · show s.m (min (k + 1) (k + 1)) = 1
    rw [min_self]; exact s.m_top
  · intro j
    show s.m (min (j : ℕ) (k + 1)) ≤ s.m (min ((j : ℕ) + 1) (k + 1))
    rw [Nat.min_eq_left (by omega : (j : ℕ) ≤ k + 1),
      Nat.min_eq_left (by omega : (j : ℕ) + 1 ≤ k + 1)]
    exact s.m_mono _ (by omega)
  · show s.q (min 0 (k + 2)) = 0
    rw [Nat.min_eq_left (Nat.zero_le _)]; exact s.q_zero
  · show s.q (min (k + 2) (k + 2)) = 1
    rw [min_self]; exact s.q_top
  · intro j
    show s.q (min (j : ℕ) (k + 2)) ≤ s.q (min ((j : ℕ) + 1) (k + 2))
    rw [Nat.min_eq_left (by omega : (j : ℕ) ≤ k + 2),
      Nat.min_eq_left (by omega : (j : ℕ) + 1 ≤ k + 2)]
    exact s.q_mono _ (by omega)

theorem parisiFunctional_eq_raw_toPair {k : ℕ} (s : RSBScheme k) (β h : ℝ) :
    parisiFunctional s β h = parisiFunctionalRaw k s.toPair.1 s.toPair.2 β h := by
  rw [parisiFunctional_eq_raw]
  refine parisiFunctionalRaw_congr β h (fun p hp => ?_) (fun p hp => ?_)
  · show s.m p = s.m (min p (k + 1))
    rw [Nat.min_eq_left hp]
  · show s.q p = s.q (min p (k + 2))
    rw [Nat.min_eq_left hp]

noncomputable def schemeOfPair {k : ℕ} (p : (ℕ → ℝ) × (ℕ → ℝ)) (hp : p ∈ admissible k) :
    RSBScheme k where
  m := p.1
  q := p.2
  m_zero := hp.2.2.2.2.1
  m_top := hp.2.2.2.2.2.1
  m_mono := fun j hj => hp.2.2.2.2.2.2.1 ⟨j, by omega⟩
  q_zero := hp.2.2.2.2.2.2.2.1
  q_top := hp.2.2.2.2.2.2.2.2.1
  q_mono := fun j hj => hp.2.2.2.2.2.2.2.2.2 ⟨j, by omega⟩

@[simp] theorem schemeOfPair_m {k : ℕ} (p : (ℕ → ℝ) × (ℕ → ℝ)) (hp : p ∈ admissible k) :
    (schemeOfPair p hp).m = p.1 := rfl

@[simp] theorem schemeOfPair_q {k : ℕ} (p : (ℕ → ℝ) × (ℕ → ℝ)) (hp : p ∈ admissible k) :
    (schemeOfPair p hp).q = p.2 := rfl

noncomputable def trivialScheme (k : ℕ) : RSBScheme k where
  m := fun p => if p = 0 then 0 else 1
  q := fun p => if p = 0 then 0 else 1
  m_zero := by simp
  m_top := by simp
  m_mono := by
    intro p _
    simp only [Nat.succ_ne_zero, ite_false]
    split <;> norm_num
  q_zero := by simp
  q_top := by simp
  q_mono := by
    intro p _
    simp only [Nat.succ_ne_zero, ite_false]
    split <;> norm_num

theorem admissible_nonempty (k : ℕ) : (admissible k).Nonempty :=
  ⟨(trivialScheme k).toPair, (trivialScheme k).toPair_mem⟩

theorem parisiStep_zero_apply_le {A : ℝ → ℝ} {v : ℝ} (_hv : 0 ≤ v)
    (hLip : ∀ y y', |A y - A y'| ≤ |y - y'|) (hA : HasLinearGrowth A) (hmeas : Measurable A)
    (x : ℝ) :
    parisiStep 0 v A x ≤ A x + Real.sqrt v * gAbsMoment := by
  rw [parisiStep, ite_eq_left rfl]
  have hint : Integrable (fun z => A (x + Real.sqrt v * z)) (gaussianReal 0 1) :=
    integrable_of_hasLinearGrowth hA hmeas x v
  have hbd : Integrable (fun z : ℝ => A x + Real.sqrt v * |z|) (gaussianReal 0 1) :=
    (integrable_const (A x)).add (integrable_abs_stdGaussian.const_mul _)
  have hmono : ∀ z : ℝ, A (x + Real.sqrt v * z) ≤ A x + Real.sqrt v * |z| := by
    intro z
    have h := hLip (x + Real.sqrt v * z) x
    rw [show (x + Real.sqrt v * z) - x = Real.sqrt v * z by ring, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg v)] at h
    have h2 := (abs_le.1 h).2
    linarith
  calc (∫ z, A (x + Real.sqrt v * z) ∂(gaussianReal 0 1))
      ≤ ∫ z, (A x + Real.sqrt v * |z|) ∂(gaussianReal 0 1) := integral_mono hint hbd hmono
    _ = A x + Real.sqrt v * gAbsMoment := by
        rw [integral_add (integrable_const _) (integrable_abs_stdGaussian.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, gAbsMoment]

theorem parisiStep_apply_le {A : ℝ → ℝ} {m v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hLip : ∀ y y', |A y - A y'| ≤ |y - y'|) (hA : HasLinearGrowth A) (hmeas : Measurable A)
    (x : ℝ) :
    parisiStep m v A x ≤ A x + Real.sqrt v * gAbsMoment + m * v / 2 := by
  have h0 := parisiStep_zero_apply_le hv hLip hA hmeas x
  rcases eq_or_lt_of_le hm with hm0 | hmpos
  · have hmz : m = 0 := hm0.symm
    subst hmz
    nlinarith
  · have hs := (parisiStep_zero_sandwich hmpos hv hLip hA hmeas x).2
    linarith

theorem parisiFRaw_props_of_admissible {k : ℕ} (β : ℝ) {p : (ℕ → ℝ) × (ℕ → ℝ)}
    (hp : p ∈ admissible k) (j : ℕ) :
    Measurable (parisiFRaw k p.1 p.2 β j)
      ∧ HasLinearGrowth (parisiFRaw k p.1 p.2 β j)
      ∧ ∀ x x', |parisiFRaw k p.1 p.2 β j x - parisiFRaw k p.1 p.2 β j x'| ≤ |x - x'| := by
  have h := parisiF_props (schemeOfPair p hp) β j
  rwa [parisiF_eq_raw] at h

theorem admissible_m_mem {k : ℕ} {p : (ℕ → ℝ) × (ℕ → ℝ)} (hp : p ∈ admissible k) (i : ℕ) :
    0 ≤ p.1 i ∧ p.1 i ≤ 1 := ⟨hp.1 i, hp.2.1 i⟩

theorem admissible_var_mem {k : ℕ} {β : ℝ} {p : (ℕ → ℝ) × (ℕ → ℝ)} (hp : p ∈ admissible k)
    {j : ℕ} (hj : j ≤ k + 1) :
    0 ≤ β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))
      ∧ β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)) ≤ β ^ 2 := by
  have hidx : k + 2 - j = (k + 1 - j) + 1 := by omega
  have hmono : p.2 (k + 1 - j) ≤ p.2 ((k + 1 - j) + 1) :=
    hp.2.2.2.2.2.2.2.2.2 ⟨k + 1 - j, by omega⟩
  rw [hidx]
  have hle : p.2 ((k + 1 - j) + 1) ≤ 1 := hp.2.2.2.1 _
  have hge : 0 ≤ p.2 (k + 1 - j) := hp.2.2.1 _
  have hsq : (0 : ℝ) ≤ β ^ 2 := sq_nonneg β
  constructor
  · exact mul_nonneg hsq (by linarith)
  · nlinarith

theorem parisiFRaw_zero_le {k : ℕ} {β : ℝ} {p : (ℕ → ℝ) × (ℕ → ℝ)} (hp : p ∈ admissible k) :
    ∀ j, j ≤ k + 2 → parisiFRaw k p.1 p.2 β j 0 ≤ j * (|β| * gAbsMoment + β ^ 2 / 2) := by
  intro j
  induction j with
  | zero =>
      intro _
      show Real.log (Real.cosh 0) ≤ _
      rw [Real.cosh_zero, Real.log_one]
      norm_num
  | succ j ih =>
      intro hj
      have hj' : j ≤ k + 1 := by omega
      have hj'' : j ≤ k + 2 := by omega
      obtain ⟨hmeas, hgrow, hlip⟩ := parisiFRaw_props_of_admissible β hp j
      obtain ⟨hm0, hm1⟩ := admissible_m_mem hp (k + 1 - j)
      obtain ⟨hv0, hv1⟩ := admissible_var_mem (β := β) hp hj'
      have hstep := parisiStep_apply_le (A := parisiFRaw k p.1 p.2 β j)
        (m := p.1 (k + 1 - j)) (v := β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
        hm0 hv0 hlip hgrow hmeas 0
      have hsqrt : Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) ≤ |β| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hv1
      have hgm : 0 ≤ gAbsMoment := gAbsMoment_nonneg
      have hih := ih hj''
      have hmv : p.1 (k + 1 - j) * (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) / 2
          ≤ β ^ 2 / 2 := by nlinarith
      show parisiStep (p.1 (k + 1 - j)) (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
          (parisiFRaw k p.1 p.2 β j) 0 ≤ _
      have hcast : ((j : ℝ) + 1) * (|β| * gAbsMoment + β ^ 2 / 2)
          = (j : ℝ) * (|β| * gAbsMoment + β ^ 2 / 2) + (|β| * gAbsMoment + β ^ 2 / 2) := by
        ring
      push_cast
      rw [hcast]
      nlinarith [mul_le_mul_of_nonneg_right hsqrt hgm]

theorem parisiFRaw_abs_le {k : ℕ} {β : ℝ} {p : (ℕ → ℝ) × (ℕ → ℝ)} (hp : p ∈ admissible k)
    {j : ℕ} (hj : j ≤ k + 2) (y : ℝ) :
    |parisiFRaw k p.1 p.2 β j y| ≤ (k + 2) * (|β| * gAbsMoment + β ^ 2 / 2) + |y| := by
  obtain ⟨-, -, hlip⟩ := parisiFRaw_props_of_admissible β hp j
  have hnn : 0 ≤ parisiFRaw k p.1 p.2 β j 0 := by
    have h := parisiF_nonneg (schemeOfPair p hp) β j 0
    rwa [parisiF_eq_raw] at h
  have hle := parisiFRaw_zero_le (β := β) hp j hj
  have hstep := hlip y 0
  rw [sub_zero] at hstep
  have hmono : (j : ℝ) * (|β| * gAbsMoment + β ^ 2 / 2)
      ≤ (k + 2) * (|β| * gAbsMoment + β ^ 2 / 2) := by
    have hc : (0 : ℝ) ≤ |β| * gAbsMoment + β ^ 2 / 2 := by
      have := gAbsMoment_nonneg
      positivity
    have hjr : (j : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hj
    nlinarith
  have habs : |parisiFRaw k p.1 p.2 β j y|
      ≤ |parisiFRaw k p.1 p.2 β j 0| + |y| := by
    have := abs_sub_abs_le_abs_sub (parisiFRaw k p.1 p.2 β j y) (parisiFRaw k p.1 p.2 β j 0)
    linarith [hstep]
  rw [abs_of_nonneg hnn] at habs
  linarith

theorem continuousWithinAt_parisiFRaw {k : ℕ} (β : ℝ) {p₀ : (ℕ → ℝ) × (ℕ → ℝ)}
    (hp₀ : p₀ ∈ admissible k) :
    ∀ j, j ≤ k + 2 → ∀ y : ℝ,
      ContinuousWithinAt (fun p => parisiFRaw k p.1 p.2 β j y) (admissible k) p₀ := by
  classical
  set Bk : ℝ := (k + 2 : ℝ) * (|β| * gAbsMoment + β ^ 2 / 2) with hBk
  have hcoord1 : ∀ i : ℕ,
      ContinuousWithinAt (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i) (admissible k) p₀ :=
    fun i => (((continuous_apply i).comp continuous_fst).continuousAt).continuousWithinAt
  have hcoord2 : ∀ i : ℕ,
      ContinuousWithinAt (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.2 i) (admissible k) p₀ :=
    fun i => (((continuous_apply i).comp continuous_snd).continuousAt).continuousWithinAt
  intro j
  induction j with
  | zero => intro _ y; exact continuousWithinAt_const
  | succ j ih =>
      intro hj y
      have hj' : j ≤ k + 1 := by omega
      have hj'' : j ≤ k + 2 := by omega
      have ihj := ih hj''

      have hm : ContinuousWithinAt (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 (k + 1 - j))
          (admissible k) p₀ := hcoord1 _
      have hv : ContinuousWithinAt
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) => β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
          (admissible k) p₀ :=
        continuousWithinAt_const.mul ((hcoord2 _).sub (hcoord2 _))
      have hsq : ContinuousWithinAt
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
            Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))) (admissible k) p₀ :=
        (Real.continuous_sqrt.continuousAt).comp_continuousWithinAt hv

      have hsqle : ∀ p ∈ admissible k,
          Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) ≤ |β| := by
        intro p hp
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (admissible_var_mem (β := β) hp hj').2

      have hptw : ∀ z : ℝ, Filter.Tendsto
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) => parisiFRaw k p.1 p.2 β j
            (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z))
          (𝓝[admissible k] p₀)
          (𝓝 (parisiFRaw k p₀.1 p₀.2 β j
            (y + Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) * z))) := by
        intro z
        set w₀ : ℝ := y + Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) * z with hw₀
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero' (g := fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
            |Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
              - Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))| * |z|
            + |parisiFRaw k p.1 p.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀|)
          (Filter.Eventually.of_forall fun p => dist_nonneg) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with p hp
          obtain ⟨-, -, hlip⟩ := parisiFRaw_props_of_admissible β hp j
          have hstep := hlip
            (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z) w₀
          have harg : (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z) - w₀
              = (Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                  - Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))) * z := by
            rw [hw₀]; ring
          rw [harg, abs_mul] at hstep
          rw [Real.dist_eq]
          calc |parisiFRaw k p.1 p.2 β j
                  (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                - parisiFRaw k p₀.1 p₀.2 β j w₀|
              ≤ |parisiFRaw k p.1 p.2 β j
                    (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                  - parisiFRaw k p.1 p.2 β j w₀|
                + |parisiFRaw k p.1 p.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀| := by
                have := abs_sub_abs_le_abs_sub
                  (parisiFRaw k p.1 p.2 β j
                    (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                    - parisiFRaw k p.1 p.2 β j w₀)
                  (parisiFRaw k p₀.1 p₀.2 β j w₀ - parisiFRaw k p.1 p.2 β j w₀)
                have h2 := abs_sub (parisiFRaw k p.1 p.2 β j
                    (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                    - parisiFRaw k p.1 p.2 β j w₀)
                  (parisiFRaw k p.1 p.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀)
                calc |parisiFRaw k p.1 p.2 β j
                        (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                      - parisiFRaw k p₀.1 p₀.2 β j w₀|
                    = |(parisiFRaw k p.1 p.2 β j
                        (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                        - parisiFRaw k p.1 p.2 β j w₀)
                      + (parisiFRaw k p.1 p.2 β j w₀
                        - parisiFRaw k p₀.1 p₀.2 β j w₀)| := by ring_nf
                  _ ≤ _ := abs_add_le _ _
            _ ≤ |Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                  - Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))| * |z|
                + |parisiFRaw k p.1 p.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀| := by
                linarith [hstep]
        · have h1 : Filter.Tendsto
              (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
                |Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                  - Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))| * |z|)
              (𝓝[admissible k] p₀) (𝓝 0) := by
            have hs : Filter.Tendsto
                (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
                  |Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                    - Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))|)
                (𝓝[admissible k] p₀)
                (𝓝 |Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))
                    - Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))|) :=
              ((hsq.sub continuousWithinAt_const).abs).tendsto
            rw [sub_self, abs_zero] at hs
            simpa using hs.mul_const |z|
          have h2 : Filter.Tendsto
              (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
                |parisiFRaw k p.1 p.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀|)
              (𝓝[admissible k] p₀) (𝓝 0) := by
            have hs : Filter.Tendsto
                (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
                  |parisiFRaw k p.1 p.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀|)
                (𝓝[admissible k] p₀)
                (𝓝 |parisiFRaw k p₀.1 p₀.2 β j w₀ - parisiFRaw k p₀.1 p₀.2 β j w₀|) :=
              (((ihj w₀).sub continuousWithinAt_const).abs).tendsto
            rwa [sub_self, abs_zero] at hs
          simpa using h1.add h2

      have hbnd : ∀ p ∈ admissible k, ∀ z : ℝ,
          |parisiFRaw k p.1 p.2 β j
            (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)|
            ≤ (Bk + |y|) + |β| * |z| := by
        intro p hp z
        have habs := parisiFRaw_abs_le (β := β) hp hj''
          (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
        have hsplit : |y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z|
            ≤ |y| + |β| * |z| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have := hsqle p hp
          nlinarith [abs_nonneg z]
        calc |parisiFRaw k p.1 p.2 β j
              (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)|
            ≤ Bk + |y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z| := habs
          _ ≤ (Bk + |y|) + |β| * |z| := by linarith
      have hbound_lin : Integrable (fun z : ℝ => (Bk + |y|) + |β| * |z|) (gaussianReal 0 1) :=
        (integrable_const _).add (integrable_abs_stdGaussian.const_mul _)
      have hbound_exp :
          Integrable (fun z : ℝ => Real.exp ((Bk + |y|) + |β| * |z|)) (gaussianReal 0 1) := by
        refine ((integrable_exp_abs_mul_stdGaussian |β|).const_mul
          (Real.exp (Bk + |y|))).congr ?_
        filter_upwards with z
        show Real.exp (Bk + |y|) * Real.exp (|β| * |z|) = Real.exp ((Bk + |y|) + |β| * |z|)
        rw [← Real.exp_add]

      have h0branch : Filter.Tendsto
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) => ∫ z, parisiFRaw k p.1 p.2 β j
            (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
            ∂(gaussianReal 0 1))
          (𝓝[admissible k] p₀)
          (𝓝 (∫ z, parisiFRaw k p₀.1 p₀.2 β j
            (y + Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) * z)
            ∂(gaussianReal 0 1))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun z => (Bk + |y|) + |β| * |z|) ?_ ?_ hbound_lin
          (Filter.Eventually.of_forall hptw)
        · filter_upwards [self_mem_nhdsWithin] with p hp
          obtain ⟨hmeas, -, -⟩ := parisiFRaw_props_of_admissible β hp j
          exact (hmeas.comp ((measurable_id.const_mul _).const_add y)).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with p hp
          filter_upwards with z
          rw [Real.norm_eq_abs]
          exact hbnd p hp z
      show ContinuousWithinAt
        (fun p => parisiStep (p.1 (k + 1 - j))
          (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
          (parisiFRaw k p.1 p.2 β j) y) (admissible k) p₀
      by_cases hm0 : p₀.1 (k + 1 - j) = 0
      ·
        have hzero : parisiStep (p₀.1 (k + 1 - j))
            (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j)))
            (parisiFRaw k p₀.1 p₀.2 β j) y
            = ∫ z, parisiFRaw k p₀.1 p₀.2 β j
              (y + Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) * z)
              ∂(gaussianReal 0 1) := by
          rw [parisiStep, ite_eq_left hm0]

        have hgap : ∀ᶠ p in 𝓝[admissible k] p₀,
            |parisiStep (p.1 (k + 1 - j)) (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                (parisiFRaw k p.1 p.2 β j) y
              - ∫ z, parisiFRaw k p.1 p.2 β j
                  (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                  ∂(gaussianReal 0 1)|
              ≤ p.1 (k + 1 - j) * (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) / 2 := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          obtain ⟨hmeas, hgrow, hlip⟩ := parisiFRaw_props_of_admissible β hp j
          obtain ⟨hmA, hmB⟩ := admissible_m_mem hp (k + 1 - j)
          obtain ⟨hvA, -⟩ := admissible_var_mem (β := β) hp hj'
          have hrw : (∫ z, parisiFRaw k p.1 p.2 β j
              (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
              ∂(gaussianReal 0 1))
              = parisiStep 0 (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                (parisiFRaw k p.1 p.2 β j) y := by
            rw [parisiStep, ite_eq_left rfl]
          rw [hrw]
          rcases eq_or_lt_of_le hmA with hz | hpos
          · rw [← hz]
            simp
          · have hs := parisiStep_zero_sandwich hpos hvA hlip hgrow hmeas y
            rw [abs_le]
            constructor
            · nlinarith [hs.1, mul_nonneg hmA hvA]
            · linarith [hs.2]
        have hgapzero : Filter.Tendsto
            (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
              p.1 (k + 1 - j) * (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) / 2)
            (𝓝[admissible k] p₀) (𝓝 0) := by
          have h2 : Filter.Tendsto
              (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
                p.1 (k + 1 - j) * (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) / 2)
              (𝓝[admissible k] p₀)
              (𝓝 (p₀.1 (k + 1 - j) * (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) / 2)) :=
            (hm.tendsto.mul hv.tendsto).div_const 2
          rwa [hm0, zero_mul, zero_div] at h2
        have hdiff : Filter.Tendsto
            (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
              parisiStep (p.1 (k + 1 - j)) (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j)))
                (parisiFRaw k p.1 p.2 β j) y
              - ∫ z, parisiFRaw k p.1 p.2 β j
                  (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)
                  ∂(gaussianReal 0 1))
            (𝓝[admissible k] p₀) (𝓝 0) := by
          rw [tendsto_zero_iff_abs_tendsto_zero]
          exact squeeze_zero' (Filter.Eventually.of_forall fun p => abs_nonneg _) hgap hgapzero
        have := hdiff.add h0branch
        rw [zero_add] at this
        rw [ContinuousWithinAt, hzero]
        simpa using this
      ·
        have hmpos : 0 < p₀.1 (k + 1 - j) := lt_of_le_of_ne (hp₀.1 _) (Ne.symm hm0)
        have hposev : ∀ᶠ p in 𝓝[admissible k] p₀, 0 < p.1 (k + 1 - j) :=
          Filter.Tendsto.eventually_const_lt hmpos hm

        have hexpint : Filter.Tendsto
            (fun p : (ℕ → ℝ) × (ℕ → ℝ) => ∫ z, Real.exp (p.1 (k + 1 - j) *
              parisiFRaw k p.1 p.2 β j
                (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z))
              ∂(gaussianReal 0 1))
            (𝓝[admissible k] p₀)
            (𝓝 (∫ z, Real.exp (p₀.1 (k + 1 - j) *
              parisiFRaw k p₀.1 p₀.2 β j
                (y + Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) * z))
              ∂(gaussianReal 0 1))) := by
          refine tendsto_integral_filter_of_dominated_convergence
            (fun z => Real.exp ((Bk + |y|) + |β| * |z|)) ?_ ?_ hbound_exp ?_
          · filter_upwards [self_mem_nhdsWithin] with p hp
            obtain ⟨hmeas, -, -⟩ := parisiFRaw_props_of_admissible β hp j
            exact (Real.continuous_exp.measurable.comp
              (((hmeas.comp ((measurable_id.const_mul _).const_add y))).const_mul
                (p.1 (k + 1 - j)))).aestronglyMeasurable
          · filter_upwards [self_mem_nhdsWithin] with p hp
            filter_upwards with z
            obtain ⟨hmA, hmB⟩ := admissible_m_mem hp (k + 1 - j)
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.2 ?_
            have hb := hbnd p hp z
            have habs := (abs_le.1 hb).2
            nlinarith [abs_nonneg (parisiFRaw k p.1 p.2 β j
              (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z)),
              le_abs_self (parisiFRaw k p.1 p.2 β j
                (y + Real.sqrt (β ^ 2 * (p.2 (k + 2 - j) - p.2 (k + 1 - j))) * z))]
          · filter_upwards with z
            exact (Real.continuous_exp.tendsto _).comp (hm.tendsto.mul (hptw z))
        have hIpos : 0 < ∫ z, Real.exp (p₀.1 (k + 1 - j) *
            parisiFRaw k p₀.1 p₀.2 β j
              (y + Real.sqrt (β ^ 2 * (p₀.2 (k + 2 - j) - p₀.2 (k + 1 - j))) * z))
            ∂(gaussianReal 0 1) := by
          obtain ⟨hmeas, hgrow, -⟩ := parisiFRaw_props_of_admissible β hp₀ j
          exact integral_exp_pos
            (integrable_exp_mul_of_hasLinearGrowth hgrow hmeas _ y _)
        have hlog := (Real.continuousAt_log hIpos.ne').tendsto.comp hexpint
        have hinv : Filter.Tendsto (fun p : (ℕ → ℝ) × (ℕ → ℝ) => 1 / p.1 (k + 1 - j))
            (𝓝[admissible k] p₀) (𝓝 (1 / p₀.1 (k + 1 - j))) :=
          tendsto_const_nhds.div hm.tendsto hmpos.ne'
        have hfinal := hinv.mul hlog
        rw [ContinuousWithinAt]
        rw [parisiStep, ite_eq_right hm0]
        refine hfinal.congr' ?_
        filter_upwards [hposev] with p hp
        rw [parisiStep, ite_eq_right hp.ne']
        rfl

theorem continuousOn_parisiFunctionalRaw (k : ℕ) (β h : ℝ) :
    ContinuousOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) => parisiFunctionalRaw k p.1 p.2 β h)
      (admissible k) := by
  intro p₀ hp₀
  have hF := continuousWithinAt_parisiFRaw β hp₀ (k + 2) le_rfl h
  have hsumc : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      ∑ i ∈ Finset.range (k + 1), p.1 (i + 1) * (p.2 (i + 2) ^ 2 - p.2 (i + 1) ^ 2)) := by
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact ((continuous_apply (i + 1)).comp continuous_fst).mul
      ((((continuous_apply (i + 2)).comp continuous_snd).pow 2).sub
        (((continuous_apply (i + 1)).comp continuous_snd).pow 2))
  show ContinuousWithinAt (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      Real.log 2 + parisiFRaw k p.1 p.2 β (k + 2) h
        - β ^ 2 / 4 * ∑ i ∈ Finset.range (k + 1),
            p.1 (i + 1) * (p.2 (i + 2) ^ 2 - p.2 (i + 1) ^ 2)) (admissible k) p₀
  exact (continuousWithinAt_const.add hF).sub
    (continuousWithinAt_const.mul hsumc.continuousWithinAt)

theorem exists_minimizer_parisiFunctional (k : ℕ) (β h : ℝ) :
    ∃ s : RSBScheme k, ∀ s' : RSBScheme k,
      parisiFunctional s β h ≤ parisiFunctional s' β h := by
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_admissible k).exists_isMinOn
    (admissible_nonempty k) (continuousOn_parisiFunctionalRaw k β h)
  refine ⟨schemeOfPair p₀ hp₀, fun s' => ?_⟩
  rw [parisiFunctional_eq_raw (schemeOfPair p₀ hp₀), parisiFunctional_eq_raw_toPair s',
    schemeOfPair_m, schemeOfPair_q]
  exact hmin s'.toPair_mem

noncomputable def parisiValue (β h : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (k : ℕ) (s : RSBScheme k), x = parisiFunctional s β h}

theorem parisiSet_nonempty (β h : ℝ) :
    {x : ℝ | ∃ (k : ℕ) (s : RSBScheme k), x = parisiFunctional s β h}.Nonempty :=
  ⟨parisiFunctional (rsScheme 0 le_rfl zero_le_one) β h,
    ⟨0, rsScheme 0 le_rfl zero_le_one, rfl⟩⟩

theorem bddBelow_parisiSet (β h : ℝ) :
    BddBelow {x : ℝ | ∃ (k : ℕ) (s : RSBScheme k), x = parisiFunctional s β h} := by
  refine ⟨Real.log 2 - β ^ 2 / 4, ?_⟩
  rintro x ⟨k, s, rfl⟩
  exact parisiFunctional_ge s β h

theorem parisiValue_le {k : ℕ} (s : RSBScheme k) (β h : ℝ) :
    parisiValue β h ≤ parisiFunctional s β h :=
  csInf_le (bddBelow_parisiSet β h) ⟨k, s, rfl⟩

theorem parisiValue_ge (β h : ℝ) : Real.log 2 - β ^ 2 / 4 ≤ parisiValue β h := by
  refine le_csInf (parisiSet_nonempty β h) ?_
  rintro x ⟨k, s, rfl⟩
  exact parisiFunctional_ge s β h

end Targets
end SKMB.SpinGlass
