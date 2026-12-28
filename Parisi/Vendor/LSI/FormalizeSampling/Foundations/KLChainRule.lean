-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-
The integrated chain rule (`measurable_klDiv_kernel`, `klDiv_compProd_right_eq_lintegral`,
`klDiv_compProd_eq_add_lintegral`, `klDiv_comp_le_compProd`) is ported from Lean Machine Learning
(LML), module `LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.ChainRule`,
Copyright (c) 2026 Rémy Degenne, released under the Apache 2.0 license
(https://github.com/LeanMachineLearning/LML). The kernel helper lemmas it needs are already in
Mathlib v4.35, so only the statements above were ported.
-/

public section

open MeasureTheory ProbabilityTheory Finset InformationTheory
open scoped ENNReal NNReal

namespace FormalizeSampling
namespace KL

section ChainRule

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

theorem klDiv_comp_le_compProd (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  rw [← Measure.snd_compProd μ κ, ← Measure.snd_compProd ν η, Measure.snd, Measure.snd]
  exact klDiv_map_le _ _ measurable_snd

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

theorem measurable_klDiv_kernel (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a ↦ klDiv (κ a) (η a) := by
  classical
  have h_meas : Measurable fun a ↦
      ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) :=
    Measurable.lintegral_kernel_prod_right
      ((measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal)
  have h_eq : ∀ a, klDiv (κ a) (η a) = if κ a ≪ η a then
      ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) else ∞ := by
    intro a
    split_ifs with hac
    · rw [klDiv_eq_lintegral_klFun_of_ac hac]
      refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      rw [hb]
    · exact klDiv_of_not_ac hac
  simp_rw [h_eq]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η) h_meas measurable_const

theorem klDiv_compProd_right_eq_lintegral (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
    have h_ae := Measure.absolutelyContinuous_compProd_right_iff.mp h_ac
    calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
          rw [hp]
      _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) ∂μ :=
          Measure.lintegral_compProd
            ((measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal)
      _ = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_ae] with a ha
          rw [klDiv_eq_lintegral_klFun_of_ac ha]
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
          rw [hb]
  · rw [klDiv_of_not_ac h_ac, Measure.absolutelyContinuous_compProd_right_iff, ae_iff] at *
    symm
    rw [eq_top_iff]
    calc (∞ : ℝ≥0∞) = ∫⁻ _ in {a | ¬ κ a ≪ η a}, ∞ ∂μ := by
          rw [setLIntegral_const, ENNReal.top_mul h_ac]
      _ ≤ ∫⁻ a in {a | ¬ κ a ≪ η a}, klDiv (κ a) (η a) ∂μ :=
          setLIntegral_mono' (Kernel.measurableSet_absolutelyContinuous κ η).compl
            fun a ha ↦ by rw [klDiv_of_not_ac ha]
      _ ≤ ∫⁻ a, klDiv (κ a) (η a) ∂μ := setLIntegral_le_lintegral _ _

theorem klDiv_compProd_eq_add_lintegral (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right_eq_lintegral]

theorem klDiv_comp_comp_le (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (Q P : Kernel α β) [IsMarkovKernel Q] [IsMarkovKernel P] :
    klDiv (Q ∘ₘ ν) (P ∘ₘ μ) ≤ klDiv ν μ + ∫⁻ x, klDiv (Q x) (P x) ∂ν :=
  (klDiv_comp_le_compProd ν μ Q P).trans_eq (klDiv_compProd_eq_add_lintegral ν μ Q P)

end ChainRule

section Chain

variable {α : Type*} {mα : MeasurableSpace α} [MeasurableSpace.CountableOrCountablyGenerated α α]

theorem klDiv_chain_le_sum (P Q : ℕ → Kernel α α) [∀ k, IsMarkovKernel (P k)]
    [∀ k, IsMarkovKernel (Q k)] (μ ν : ℕ → Measure α) [∀ k, IsFiniteMeasure (μ k)]
    [∀ k, IsFiniteMeasure (ν k)] (hμ : ∀ k, μ (k + 1) = P k ∘ₘ μ k)
    (hν : ∀ k, ν (k + 1) = Q k ∘ₘ ν k) (n : ℕ) :
    klDiv (ν n) (μ n) ≤
      klDiv (ν 0) (μ 0) + ∑ k ∈ range n, ∫⁻ x, klDiv (Q k x) (P k x) ∂(ν k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hμ, hν, sum_range_succ, ← add_assoc]
    exact (klDiv_comp_comp_le (ν n) (μ n) (Q n) (P n)).trans (by gcongr)

end Chain

end KL
end FormalizeSampling
