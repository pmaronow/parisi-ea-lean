-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.External
public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

noncomputable section

variable {n : ℕ} {Ω : Type} [Fintype Ω]

def finiteLinearScore (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) (σ : Ω) : ℝ :=
  ∑ i, x i * A i σ

def finiteLinearWeightedSum (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ σ, Real.exp (finiteLinearScore A x σ) * f σ

def finiteLinearPartition (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) : ℝ :=
  finiteLinearWeightedSum A x (fun _ ↦ 1)

def finiteLinearLogPartition (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (finiteLinearPartition A x)

def finiteLinearWeight (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) (σ : Ω) : ℝ :=
  Real.exp (finiteLinearScore A x σ) / finiteLinearPartition A x

def finiteLinearMean (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) (f : Ω → ℝ) : ℝ :=
  finiteLinearWeightedSum A x f / finiteLinearPartition A x

def finiteLinearCovariance (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ finiteLinearMean A x (fun σ ↦ A i σ * A j σ) -
    finiteLinearMean A x (A i) * finiteLinearMean A x (A j)

omit [Fintype Ω] in

theorem hasDerivAt_finiteLinearScore_coordinate (A : Fin n → Ω → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (σ : Ω) (a : ℝ) :
    HasDerivAt (fun b ↦ finiteLinearScore A (Function.update x i b) σ) (A i σ) a := by
  let c := ∑ j ∈ Finset.univ.erase i, x j * A j σ
  have h (b : ℝ) : finiteLinearScore A (Function.update x i b) σ = c + b * A i σ := by
    unfold finiteLinearScore
    let f (j : Fin n) := Function.update x i b j * A j σ
    change (∑ j, f j) = _
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ i)]
    simp only [f, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [h]
  simpa only [id_eq, one_mul] using ((hasDerivAt_id a).mul_const (A i σ)).const_add c

private theorem hasDerivAt_finiteLinearWeightedSum_coordinate (A : Fin n → Ω → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (f : Ω → ℝ) (a : ℝ) :
    HasDerivAt (fun b ↦ finiteLinearWeightedSum A (Function.update x i b) f)
      (finiteLinearWeightedSum A (Function.update x i a) (fun σ ↦ A i σ * f σ)) a := by
  unfold finiteLinearWeightedSum
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset Ω)) (fun σ _ ↦
    ((hasDerivAt_finiteLinearScore_coordinate A x i σ a).exp).mul_const (f σ))
  simpa only [mul_assoc] using h

variable [Nonempty Ω]

theorem finiteLinearPartition_pos (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    0 < finiteLinearPartition A x := by
  simp only [finiteLinearPartition, finiteLinearWeightedSum, mul_one]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

omit [Nonempty Ω] in
private theorem hasDerivAt_finiteLinearPartition_coordinate (A : Fin n → Ω → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    HasDerivAt (fun b ↦ finiteLinearPartition A (Function.update x i b))
      (finiteLinearWeightedSum A (Function.update x i a) (A i)) a := by
  simpa only [finiteLinearPartition, mul_one] using
    hasDerivAt_finiteLinearWeightedSum_coordinate A x i (fun _ ↦ 1) a

theorem contDiff_finiteLinearLogPartition (A : Fin n → Ω → ℝ) :
    ContDiff ℝ 2 (finiteLinearLogPartition A) := by
  have hZ : ContDiff ℝ 2 (finiteLinearPartition A) := by
    unfold finiteLinearPartition finiteLinearWeightedSum finiteLinearScore
    fun_prop
  exact hZ.log (fun x ↦ (finiteLinearPartition_pos A x).ne')

theorem hasDerivAt_finiteLinearMean_coordinate (A : Fin n → Ω → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (f : Ω → ℝ) (a : ℝ) :
    HasDerivAt (fun b ↦ finiteLinearMean A (Function.update x i b) f)
      (finiteLinearMean A (Function.update x i a) (fun σ ↦ A i σ * f σ) -
        finiteLinearMean A (Function.update x i a) f * finiteLinearMean A (Function.update x i a) (A i)) a := by
  have hnz := (finiteLinearPartition_pos A (Function.update x i a)).ne'
  have h := (hasDerivAt_finiteLinearWeightedSum_coordinate A x i f a).div
    (hasDerivAt_finiteLinearPartition_coordinate A x i a) hnz
  apply h.congr_deriv
  unfold finiteLinearMean
  field_simp [hnz]

theorem coordinateDerivative_finiteLinearLogPartition (A : Fin n → Ω → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    Internal.coordinateDerivative (finiteLinearLogPartition A) x i = finiteLinearMean A x (A i) := by
  have h := (hasDerivAt_finiteLinearPartition_coordinate A x i (x i)).log
    (finiteLinearPartition_pos A (Function.update x i (x i))).ne'
  have hd := h.deriv
  simpa only [Internal.coordinateDerivative, finiteLinearLogPartition, finiteLinearMean,
    Function.update_eq_self] using hd

theorem coordinateHessian_finiteLinearLogPartition (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    Internal.coordinateHessian (finiteLinearLogPartition A) x = finiteLinearCovariance A x := by
  ext i j
  change Internal.coordinateDerivative (fun y ↦ Internal.coordinateDerivative (finiteLinearLogPartition A) y i)
    x j = _
  simp only [coordinateDerivative_finiteLinearLogPartition]
  have h := (hasDerivAt_finiteLinearMean_coordinate A x j (A i) (x j)).deriv
  simpa only [Internal.coordinateDerivative, finiteLinearCovariance, Function.update_eq_self,
    mul_comm (A j _)] using h

private theorem finiteLinearWeight_nonneg (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) (σ : Ω) :
    0 ≤ finiteLinearWeight A x σ :=
  div_nonneg (Real.exp_pos _).le (finiteLinearPartition_pos A x).le

private theorem sum_finiteLinearWeight (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    ∑ σ, finiteLinearWeight A x σ = 1 := by
  unfold finiteLinearWeight
  rw [← Finset.sum_div]
  have h : ∑ σ, Real.exp (finiteLinearScore A x σ) = finiteLinearPartition A x := by
    simp only [finiteLinearPartition, finiteLinearWeightedSum, mul_one]
  rw [h, div_self (finiteLinearPartition_pos A x).ne']

omit [Nonempty Ω] in
private theorem finiteLinearMean_eq_sum (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) (f : Ω → ℝ) :
    finiteLinearMean A x f = ∑ σ, finiteLinearWeight A x σ * f σ := by
  simp only [finiteLinearMean, finiteLinearWeightedSum, finiteLinearWeight, Finset.sum_div, div_mul_eq_mul_div]

private theorem finiteLinearCovariance_eq_centeredOuter (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    finiteLinearCovariance A x = ∑ σ, finiteLinearWeight A x σ • Matrix.vecMulVec
      (fun i ↦ A i σ - finiteLinearMean A x (A i))
      (fun i ↦ A i σ - finiteLinearMean A x (A i)) := by
  ext i j
  let w := finiteLinearWeight A x
  let m (i : Fin n) := finiteLinearMean A x (A i)
  change finiteLinearMean A x (fun σ ↦ A i σ * A j σ) - m i * m j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  change _ = ∑ σ, w σ * ((A i σ - m i) * (A j σ - m j))
  have hTerm (σ : Ω) : w σ * ((A i σ - m i) * (A j σ - m j)) =
      w σ * (A i σ * A j σ) - m i * (w σ * A j σ) - m j * (w σ * A i σ) +
      (m i * m j) * w σ := by ring
  simp only [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← finiteLinearMean_eq_sum A x (fun σ ↦ A i σ * A j σ),
    ← finiteLinearMean_eq_sum A x (A j), ← finiteLinearMean_eq_sum A x (A i), sum_finiteLinearWeight]
  change _ = _ - m i * m j - m j * m i + (m i * m j) * 1
  ring

theorem finiteLinearCovariance_posSemidef (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    (finiteLinearCovariance A x).PosSemidef := by
  rw [finiteLinearCovariance_eq_centeredOuter]
  apply Matrix.posSemidef_sum
  intro σ _
  let a (i : Fin n) := A i σ - finiteLinearMean A x (A i)
  have h : (Matrix.vecMulVec a a).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star a
  exact h.smul (finiteLinearWeight_nonneg A x σ)

theorem coordinateHessian_finiteLinearLogPartition_posSemidef (A : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    (Internal.coordinateHessian (finiteLinearLogPartition A) x).PosSemidef := by
  rw [coordinateHessian_finiteLinearLogPartition]
  exact finiteLinearCovariance_posSemidef A x

omit [Fintype Ω] [Nonempty Ω] in

theorem monomialLogPartition_eq_finiteLinearLogPartition {S : Type} [Fintype S]
    (sites : Fin n → Finset S) (v : Fin n → ℝ) :
    (fun x ↦ Real.log (monomialPartition sites v x)) =
      finiteLinearLogPartition (fun i σ ↦ Real.sqrt (v i) * spinMonomial sites i σ) := by
  funext x
  unfold monomialPartition finiteLinearLogPartition finiteLinearPartition finiteLinearWeightedSum
  simp only [mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  unfold monomialExponent finiteLinearScore
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype Ω] [Nonempty Ω] in

theorem contDiff_monomialLogPartition {S : Type} [Fintype S]
    (sites : Fin n → Finset S) (v : Fin n → ℝ) :
    ContDiff ℝ 2 (fun x ↦ Real.log (monomialPartition sites v x)) := by
  rw [monomialLogPartition_eq_finiteLinearLogPartition]
  exact contDiff_finiteLinearLogPartition _

omit [Fintype Ω] [Nonempty Ω] in

theorem coordinateHessian_monomialLogPartition_posSemidef {S : Type} [Fintype S]
    (sites : Fin n → Finset S) (v x : Fin n → ℝ) :
    (Internal.coordinateHessian (fun y ↦ Real.log (monomialPartition sites v y)) x).PosSemidef := by
  rw [monomialLogPartition_eq_finiteLinearLogPartition]
  exact coordinateHessian_finiteLinearLogPartition_posSemidef _ x

end

end SpinGlass
