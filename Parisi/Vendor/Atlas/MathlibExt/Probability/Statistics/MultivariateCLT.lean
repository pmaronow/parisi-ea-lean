-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.CovarianceBilin

public section

open MeasureTheory Filter Finset RealInnerProductSpace
open scoped Real

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P] in

private lemma inner_inv_sqrt_smul_sum_sub (X : ℕ → Ω → E) (hX : Integrable (X 0) P) (t : E)
    (n : ℕ) (ω : Ω) :
    ⟪(√n)⁻¹ • (∑ k ∈ range n, X k ω - n • ∫ ω, X 0 ω ∂P), t⟫ =
      (√n)⁻¹ * (∑ k ∈ range n, ⟪X k ω, t⟫ - n * ∫ ω, ⟪X 0 ω, t⟫ ∂P) := by
  have hμ : ∫ ω, ⟪X 0 ω, t⟫ ∂P = ⟪∫ ω, X 0 ω ∂P, t⟫ := by
    simp_rw [real_inner_comm t]
    exact integral_inner hX t
  rw [real_inner_smul_left, inner_sub_left, sum_inner, ← Nat.cast_smul_eq_nsmul ℝ,
    real_inner_smul_left, hμ]

theorem tendstoInDistribution_inv_sqrt_smul_sum_sub {X : ℕ → Ω → E} {Y : Ω' → E}
    (hY : AEMeasurable Y P')
    (hYlaw : ∀ t : E,
      HasLaw (fun ω ↦ ⟪Y ω, t⟫) (gaussianReal 0 (Var[fun ω ↦ ⟪X 0 ω, t⟫; P]).toNNReal) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ • (∑ k ∈ range n, X k ω - n • ∫ ω, X 0 ω ∂P))
      atTop Y (fun _ ↦ P) P' := by
  have hmeas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  refine TendstoInDistribution.of_inner hY
    (fun n ↦ ((Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas k).sub aemeasurable_const).const_smul
      _) fun t ↦ ?_
  have hinner : Measurable fun x : E ↦ ⟪x, t⟫ := (continuous_id.inner continuous_const).measurable
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k ω ↦ ⟪X k ω, t⟫)
    (hYlaw t) (hX.inner_const t) (hindep.comp (fun _ x ↦ ⟪x, t⟫) fun _ ↦ hinner)
    (fun i ↦ (hident i).comp hinner)
  have hfun : (fun (n : ℕ) ω ↦ ⟪(√n)⁻¹ • (∑ k ∈ range n, X k ω - n • ∫ ω, X 0 ω ∂P), t⟫) =
      fun (n : ℕ) ω ↦ (√n)⁻¹ * (∑ k ∈ range n, ⟪X k ω, t⟫ - n * ∫ ω, ⟪X 0 ω, t⟫ ∂P) := by
    ext n ω
    exact inner_inv_sqrt_smul_sum_sub X (hX.integrable one_le_two) t n ω
  rw [hfun]
  exact hclt

section Existence

open Matrix
open scoped MatrixOrder

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private lemma dotProduct_mulVec_bilin {ι : Type*} [Fintype ι] (C : E →L[ℝ] E →L[ℝ] ℝ)
    (b : ι → E) (x : ι → ℝ) :
    x ⬝ᵥ (Matrix.of fun i j ↦ C (b i) (b j)) *ᵥ x = C (∑ i, x i • b i) (∑ i, x i • b i) := by
  simp only [dotProduct, mulVec, of_apply, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [FiniteDimensional ℝ E] in

private lemma posSemidef_covarianceBilin_matrix {ι : Type*} [Finite ι] (ν : Measure E)
    (b : ι → E) : (Matrix.of fun i j ↦ covarianceBilin ν (b i) (b j)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [covarianceBilin_comm]
  · rw [star_trivial, dotProduct_mulVec_bilin]
    exact covarianceBilin_self_nonneg _

private lemma covarianceBilin_map_self {X : Ω → E} (hX : MemLp X 2 P) (t : E) :
    covarianceBilin (P.map X) t t = Var[fun ω ↦ ⟪X ω, t⟫; P] := by
  have hmap : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 hX
  have hinner : Measurable fun u : E ↦ ⟪t, u⟫ := (continuous_const.inner continuous_id).measurable
  rw [covarianceBilin_self hmap, variance_map hinner.aemeasurable hX.aemeasurable]
  simp_rw [Function.comp_def, real_inner_comm t]

theorem exists_hasLaw_inner_gaussianReal {X₀ : Ω → E} (hX : MemLp X₀ 2 P) :
    ∃ A : E →L[ℝ] E, ∀ t : E, HasLaw (fun z ↦ ⟪A z, t⟫)
      (gaussianReal 0 (Var[fun ω ↦ ⟪X₀ ω, t⟫; P]).toNNReal) (stdGaussian E) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let ν : Measure E := P.map X₀
  let S : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j ↦ covarianceBilin ν (b i) (b j)
  have hS : S.PosSemidef := posSemidef_covarianceBilin_matrix ν b
  let R := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let e := b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let e' := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨e' ∘L R ∘L e, fun t ↦ ⟨by fun_prop, ?_⟩⟩
  set s := b.repr t
  have hproj : (fun z ↦ ⟪(e' ∘L R ∘L e) z, t⟫) =
      (innerSL ℝ s) ∘ (fun w ↦ 0 + R w) ∘ b.repr := by
    ext z
    simp [e, e', LinearIsometryEquiv.inner_map_eq_flip, real_inner_comm, s]
  have hmv : (stdGaussian E).map ((fun w ↦ 0 + R w) ∘ b.repr) = multivariateGaussian 0 S := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map b.repr]
    rfl
  rw [hproj, ← Measure.map_map (by fun_prop) (by fun_prop), hmv,
    IsGaussian.map_eq_gaussianReal,
    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]
  congr 2
  have hvar : Var[⇑(innerSL ℝ s); multivariateGaussian 0 S] = s ⬝ᵥ S *ᵥ s := by
    rw [← covarianceBilin_multivariateGaussian hS, covarianceBilin_self IsGaussian.memLp_two_id]
    rfl
  rw [hvar, dotProduct_mulVec_bilin]
  simp only [s, b.sum_repr]
  exact covarianceBilin_map_self hX t

theorem exists_tendstoInDistribution_inv_sqrt_smul_sum_sub {X : ℕ → Ω → E}
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∃ A : E →L[ℝ] E, HasGaussianLaw A (stdGaussian E) ∧
      (∀ t : E, HasLaw (fun z ↦ ⟪A z, t⟫)
        (gaussianReal 0 (Var[fun ω ↦ ⟪X 0 ω, t⟫; P]).toNNReal) (stdGaussian E)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√n)⁻¹ • (∑ k ∈ range n, X k ω - n • ∫ ω, X 0 ω ∂P))
        atTop A (fun _ ↦ P) (stdGaussian E) := by
  obtain ⟨A, hA⟩ := exists_hasLaw_inner_gaussianReal hX
  exact ⟨A, IsGaussian.hasGaussianLaw_id.map A, hA,
    tendstoInDistribution_inv_sqrt_smul_sum_sub A.continuous.aemeasurable hA hX hindep hident⟩

end Existence

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in

private lemma sqrt_smul_mean_sub (X : ℕ → Ω → E) (m : E) (B : ℕ) (ω : Ω) :
    √(B : ℝ) • ((B : ℝ)⁻¹ • ∑ b ∈ range B, X b ω - m) =
      (√(B : ℝ))⁻¹ • (∑ b ∈ range B, X b ω - B • m) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have h1 : √(B : ℝ) * (B : ℝ)⁻¹ = (√(B : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, Real.sqrt_div_self]
    have h2 : (√(B : ℝ))⁻¹ * (B : ℝ) = √(B : ℝ) := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [smul_sub, smul_sub, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, h1, h2]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private lemma bilin_eq_of_diag (C D : E →L[ℝ] E →L[ℝ] ℝ) (hC : ∀ x y, C x y = C y x)
    (hD : ∀ x y, D x y = D y x) (h : ∀ t, C t t = D t t) : C = D := by
  ext x y
  have key : ∀ (K : E →L[ℝ] E →L[ℝ] ℝ), (∀ x y, K x y = K y x) →
      K x y = (K (x + y) (x + y) - K x x - K y y) / 2 := by
    intro K hK
    simp only [map_add, add_apply]
    rw [hK y x]
    ring
  rw [key C hC, key D hD, h, h, h]

theorem exists_tendstoInDistribution_sqrt_smul_mean_sub {X : ℕ → Ω → E}
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ b, IdentDistrib (X b) (X 0) P P) :
    ∃ A : E →L[ℝ] E, HasGaussianLaw A (stdGaussian E) ∧
      ∫ z, A z ∂stdGaussian E = 0 ∧
      covarianceBilin ((stdGaussian E).map A) = covarianceBilin (P.map (X 0)) ∧
      TendstoInDistribution
        (fun (B : ℕ) ω ↦ √(B : ℝ) • ((B : ℝ)⁻¹ • ∑ b ∈ range B, X b ω - ∫ ω, X 0 ω ∂P))
        atTop A (fun _ ↦ P) (stdGaussian E) := by
  obtain ⟨A, hG, hlaw, hT⟩ := exists_tendstoInDistribution_inv_sqrt_smul_sum_sub hX hindep hident
  refine ⟨A, hG, ?_, ?_, ?_⟩
  · rw [A.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  · refine bilin_eq_of_diag _ _ covarianceBilin_comm covarianceBilin_comm fun t => ?_
    rw [covarianceBilin_map_self hG.memLp_two, covarianceBilin_map_self hX]
    have h1 := (hlaw t).variance_eq
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)] at h1
    exact h1
  · have hfun : (fun (B : ℕ) ω ↦ √(B : ℝ) • ((B : ℝ)⁻¹ • ∑ b ∈ range B, X b ω -
        ∫ ω, X 0 ω ∂P)) = fun (B : ℕ) ω ↦
        (√(B : ℝ))⁻¹ • (∑ b ∈ range B, X b ω - B • ∫ ω, X 0 ω ∂P) := by
      funext B ω
      exact sqrt_smul_mean_sub X _ B ω
    rw [hfun]
    exact hT

end ProbabilityTheory
