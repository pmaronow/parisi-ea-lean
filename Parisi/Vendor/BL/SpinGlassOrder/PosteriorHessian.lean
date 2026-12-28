-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.FiniteLogPartitionHessian
public import Parisi.Vendor.BL.SpinGlassOrder.PosteriorGaussian
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace SpinGlass

open SpinGlass.Internal
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {S : Type} [Fintype S]

private theorem differentiable_updateCoordinate (x : Fin n → ℝ) (i : Fin n) :
    Differentiable ℝ (fun a : ℝ ↦ Function.update x i a) := by
  apply differentiable_pi.2
  intro j
  by_cases h : j = i
  · subst j; simp only [Function.update_self]; exact differentiable_id
  · simp only [Function.update_of_ne h]; exact differentiable_const (x j)

theorem hasDerivAt_gaussianQuadratic_coordinate (x : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    HasDerivAt (fun u ↦ gaussianQuadratic (Function.update x i u)) a a := by
  let c := Real.log (Real.sqrt (2 * Real.pi))
  let b := ∑ j ∈ Finset.univ.erase i, (x j ^ 2 / 2 + c)
  have h (u : ℝ) : gaussianQuadratic (Function.update x i u) = b + (u ^ 2 / 2 + c) := by
    unfold gaussianQuadratic
    let f (j : Fin n) := (Function.update x i u j) ^ 2 / 2 + c
    change (∑ j, f j) = _
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ i)]
    simp only [f, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [h]
  apply (((hasDerivAt_pow 2 a).div_const (2 : ℝ)).add_const c).const_add b |>.congr_deriv
  norm_num

omit [Fintype S] in
theorem hasDerivAt_monomialExponent_coordinate (sites : Fin n → Finset S)
    (v x : Fin n → ℝ) (i : Fin n) (σ : Config S) (a : ℝ) :
    HasDerivAt (fun u ↦ monomialExponent sites v (Function.update x i u) σ)
      (Real.sqrt (v i) * spinMonomial sites i σ) a := by
  let A (j : Fin n) (σ : Config S) := Real.sqrt (v j) * spinMonomial sites j σ
  have h (u : ℝ) : monomialExponent sites v (Function.update x i u) σ =
      finiteLinearScore A (Function.update x i u) σ := by
    unfold monomialExponent finiteLinearScore
    exact Finset.sum_congr rfl (fun j _ ↦ by dsimp [A]; ring)
  simp only [h]
  exact hasDerivAt_finiteLinearScore_coordinate A x i σ a

theorem hasDerivAt_updateCoordinate_eval (x : Fin n → ℝ) (i j : Fin n) (a : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Function.update x j u i) (if i = j then 1 else 0) a := by
  by_cases hij : i = j
  · subst j
    simpa only [Function.update_self, ite_true] using (hasDerivAt_id' a)
  · simp only [Function.update_of_ne hij, ite_eq_right hij]
    exact hasDerivAt_const a (x i)

theorem hasDerivAt_monomialLogPartition_coordinate (sites : Fin n → Finset S)
    (v x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun u ↦ Real.log (monomialPartition sites v (Function.update x i u)))
      (coordinateDerivative (fun y ↦ Real.log (monomialPartition sites v y)) x i) (x i) := by
  have h := (contDiff_monomialLogPartition sites v).differentiable (by decide)
  have hD := h.comp (differentiable_updateCoordinate x i)
  exact hD.differentiableAt.hasDerivAt

theorem hasDerivAt_monomialLogPartition_gradient_coordinate (sites : Fin n → Finset S)
    (v x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun u ↦ coordinateDerivative (fun y ↦ Real.log (monomialPartition sites v y))
      (Function.update x j u) i)
      (coordinateHessian (fun y ↦ Real.log (monomialPartition sites v y)) x i j) (x j) := by
  let A (k : Fin n) (σ : Config S) := Real.sqrt (v k) * spinMonomial sites k σ
  have hEq : (fun u ↦ coordinateDerivative (fun y ↦ Real.log (monomialPartition sites v y))
      (Function.update x j u) i) = (fun u ↦ finiteLinearMean A (Function.update x j u) (A i)) := by
    funext u
    rw [monomialLogPartition_eq_finiteLinearLogPartition]
    exact coordinateDerivative_finiteLinearLogPartition A (Function.update x j u) i
  change HasDerivAt _ (deriv (fun u ↦ coordinateDerivative
    (fun y ↦ Real.log (monomialPartition sites v y)) (Function.update x j u) i) (x j)) (x j)
  rw [hEq]
  exact (hasDerivAt_finiteLinearMean_coordinate A x j (A i) (x j)).differentiableAt.hasDerivAt

theorem coordinateDerivative_twoReplicaPosteriorPotential (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) (x : Fin n → ℝ) (i : Fin n) :
    coordinateDerivative (twoReplicaPosteriorPotential sites v η) x i =
      x i - Real.sqrt (v i) * spinMonomial sites i (fun _ ↦ true) -
        Real.sqrt (v i) * spinMonomial sites i η +
        2 * coordinateDerivative (fun y ↦ Real.log (monomialPartition sites v y)) x i := by
  have h₀ := hasDerivAt_gaussianQuadratic_coordinate x i (x i)
  have h₁ := hasDerivAt_monomialExponent_coordinate sites v x i (fun _ ↦ true) (x i)
  have h₂ := hasDerivAt_monomialExponent_coordinate sites v x i η (x i)
  have h₃ := hasDerivAt_monomialLogPartition_coordinate sites v x i
  exact (((h₀.sub h₁).sub h₂).add (h₃.const_mul 2)).deriv

theorem coordinateHessian_twoReplicaPosteriorPotential (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) (x : Fin n → ℝ) :
    coordinateHessian (twoReplicaPosteriorPotential sites v η) x =
      (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) •
        coordinateHessian (fun y ↦ Real.log (monomialPartition sites v y)) x := by
  ext i j
  change deriv (fun a ↦ coordinateDerivative (twoReplicaPosteriorPotential sites v η)
    (Function.update x j a) i) (x j) = _
  simp only [coordinateDerivative_twoReplicaPosteriorPotential, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hEval := hasDerivAt_updateCoordinate_eval x i j (x j)
  have hLog := hasDerivAt_monomialLogPartition_gradient_coordinate sites v x i j
  have h := ((hEval.sub_const (Real.sqrt (v i) * spinMonomial sites i (fun _ ↦ true))).sub_const
    (Real.sqrt (v i) * spinMonomial sites i η)).add (hLog.const_mul 2)
  exact h.deriv

private theorem continuous_finiteLinearMean {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A : Fin n → Ω → ℝ) (f : Ω → ℝ) : Continuous (fun x ↦ finiteLinearMean A x f) := by
  unfold finiteLinearMean
  refine Continuous.div ?_ ?_ (fun x ↦ (finiteLinearPartition_pos A x).ne')
  · unfold finiteLinearWeightedSum finiteLinearScore
    fun_prop
  · unfold finiteLinearPartition finiteLinearWeightedSum finiteLinearScore
    fun_prop

theorem continuous_coordinateHessian_twoReplicaPosteriorPotential (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) :
    Continuous (fun x ↦ coordinateHessian (twoReplicaPosteriorPotential sites v η) x) := by
  simp_rw [coordinateHessian_twoReplicaPosteriorPotential, monomialLogPartition_eq_finiteLinearLogPartition,
    coordinateHessian_finiteLinearLogPartition]
  apply continuous_matrix
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, finiteLinearCovariance]
  exact continuous_const.add (continuous_const.mul ((continuous_finiteLinearMean _ _).sub
    ((continuous_finiteLinearMean _ _).mul (continuous_finiteLinearMean _ _))))

theorem coordinateHessian_twoReplicaPosteriorPotential_posDef (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) (x : Fin n → ℝ) :
    (coordinateHessian (twoReplicaPosteriorPotential sites v η) x).PosDef := by
  rw [coordinateHessian_twoReplicaPosteriorPotential]
  exact Matrix.PosDef.one.add_posSemidef
    ((coordinateHessian_monomialLogPartition_posSemidef sites v x).smul (by norm_num : (0 : ℝ) ≤ 2))

theorem coordinateHessian_twoReplicaPosteriorPotential_isHermitian (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) (x : Fin n → ℝ) :
    (coordinateHessian (twoReplicaPosteriorPotential sites v η) x).IsHermitian :=
  (coordinateHessian_twoReplicaPosteriorPotential_posDef sites v η x).isHermitian

theorem dotProduct_le_posteriorHessian_mulVec (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) (x u : Fin n → ℝ) :
    dotProduct u u ≤ dotProduct u (Matrix.mulVec (coordinateHessian
      (twoReplicaPosteriorPotential sites v η) x) u) := by
  have hp := (coordinateHessian_monomialLogPartition_posSemidef sites v x).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hu := hp.dotProduct_mulVec_nonneg u
  simp only [star_trivial] at hu
  rw [coordinateHessian_twoReplicaPosteriorPotential, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  linarith

end

end SpinGlass
