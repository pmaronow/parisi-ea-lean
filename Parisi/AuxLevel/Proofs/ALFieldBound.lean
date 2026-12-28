module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma sign_abs_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma centered_abs_sum_nonneg {d : Dim} {L : Side} (x : Torus d L) :
    0 ≤ ∑ y, |centered d L x y| :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma alF_abs_le {d : Dim} {L : Side} (p : Parameters) (j : ℕ) (σ : Spin (Torus d L))
    (x : Torus d L) (z : Inputs d L → ℝ) (hg : ∀ y, |levelGradient p z j y| ≤ 1) :
    |alF p j σ x z| ≤ ∑ y, |centered d L x y| := by
  simp only [alF, psiLevel, act, signedVec, abs_mul, sign_abs_one, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  simp only [abs_mul, sign_abs_one, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg y)

private lemma alRowH_abs_le {d : Dim} {L : Side} (p : Parameters) (j : ℕ) (σ : Spin (Torus d L))
    (x : Torus d L) (z : Inputs d L → ℝ)
    (hh : ∀ y, |levelHessian p z j y x| ≤ 2 * (levels d : ℝ)) :
    |alRowH p j σ x z| ≤ (2 * (levels d : ℝ)) * ∑ y, |centered d L x y| := by
  unfold alRowH
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  simp only [abs_mul, sign_abs_one, mul_one]
  exact (mul_le_mul_of_nonneg_left (hh y) (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma alF_measurable {d : Dim} {L : Side} (p : Parameters) (j : ℕ) (σ : Spin (Torus d L))
    (x : Torus d L) (hmeasG : ∀ y, Measurable (fun z : Inputs d L → ℝ => levelGradient p z j y)) :
    Measurable (alF p j σ x) := by
  show Measurable (fun z : Inputs d L → ℝ => Parisi.sign (σ x) *
    ∑ y, centered d L x y * (Parisi.sign (σ y) * levelGradient p z j y))
  exact ((Finset.measurable_fun_sum Finset.univ fun y _ =>
    ((hmeasG y).const_mul (Parisi.sign (σ y))).const_mul (centered d L x y))).const_mul _

private lemma alFDer_measurable {d : Dim} {L : Side} (p : Parameters) (j b : ℕ)
    (σ : Spin (Torus d L)) (x : Torus d L)
    (hmeasH : ∀ y, Measurable (fun z : Inputs d L → ℝ => levelHessian p z j y x)) :
    Measurable (alFDer p j b σ x) := by
  by_cases hb : b ≤ j
  · have key : alFDer p j b σ x = fun z => Real.sqrt (delta d) * alRowH p j σ x z :=
      funext fun z => by simp [alFDer, hb]
    rw [key]
    refine Measurable.const_mul ?_ _
    show Measurable (fun z : Inputs d L → ℝ => ∑ y,
      centered d L x y * Parisi.sign (σ y) * levelHessian p z j y x * Parisi.sign (σ x))
    exact Finset.measurable_fun_sum Finset.univ fun y _ =>
      (((hmeasH y).const_mul (centered d L x y * Parisi.sign (σ y))).mul_const
        (Parisi.sign (σ x)))
  · have key : alFDer p j b σ x = fun _ => 0 :=
      funext fun z => by simp [alFDer, hb]
    rw [key]
    exact measurable_const

public theorem ALFieldBound : Parisi.ALFieldBoundStatement := by
  intro p d L hp hr j hj b σ x
  have hgrad : ∀ z : Inputs d L → ℝ, ∀ y, |levelGradient p z j y| ≤ 1 :=
    fun z y => ((hp.2.1 j hj z).2.1 y)
  have hmeasG : ∀ y, Measurable (fun z : Inputs d L → ℝ => levelGradient p z j y) :=
    fun y => hr.2.1 j hj y
  have hmeasH : ∀ y, Measurable (fun z : Inputs d L → ℝ => levelHessian p z j y x) :=
    fun y => hr.2.2.1 j hj y x
  have hhess : ∀ z : Inputs d L → ℝ, ∀ y, |levelHessian p z j y x| ≤ 2 * (levels d : ℝ) :=
    fun z y => hr.2.2.2.2 j hj z y x
  have hS : 0 ≤ ∑ y, |centered d L x y| := centered_abs_sum_nonneg x
  have hC1 : 0 < 1 + ∑ y, |centered d L x y| := by linarith
  have hK : 0 ≤ |Real.sqrt (delta d)| * (2 * (levels d : ℝ)) * ∑ y, |centered d L x y| := by
    have h0 : 0 ≤ |Real.sqrt (delta d)| * (2 * (levels d : ℝ)) := by positivity
    exact mul_nonneg h0 hS
  have hC2 : 0 < 1 + |Real.sqrt (delta d)| * (2 * (levels d : ℝ)) * ∑ y, |centered d L x y| := by
    linarith
  unfold alBounded
  refine ⟨⟨alF_measurable p j σ x hmeasG, 1 + ∑ y, |centered d L x y|, hC1, fun z => ?_⟩,
    ⟨alFDer_measurable p j b σ x hmeasH, 1 + |Real.sqrt (delta d)| * (2 * (levels d : ℝ)) *
      ∑ y, |centered d L x y|, hC2, fun z => ?_⟩⟩
  · have h := alF_abs_le p j σ x z (hgrad z)
    linarith
  · by_cases hb : b ≤ j
    · have h1 := alRowH_abs_le p j σ x z (hhess z)
      have h2 : |alFDer p j b σ x z| =
          |Real.sqrt (delta d)| * |alRowH p j σ x z| := by
        simp only [alFDer, hb, ↓reduceIte, abs_mul]
      have h3 : |Real.sqrt (delta d)| * |alRowH p j σ x z| ≤
          |Real.sqrt (delta d)| * (2 * (levels d : ℝ)) * ∑ y, |centered d L x y| := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith
    · have h2 : alFDer p j b σ x z = 0 := by simp [alFDer, hb]
      rw [h2, abs_zero]
      linarith

end Parisi.AuxLevel.Proofs
