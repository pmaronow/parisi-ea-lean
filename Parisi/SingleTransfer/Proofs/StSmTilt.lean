module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory
open scoped ContDiff

variable {I : Type} [Fintype I]

private lemma sqNorm_smul_eq (q : ℝ) (h : I → ℝ) :
    Parisi.Local.sqNorm (q • h) = ∑ i, (q * h i) * (q * h i) := by
  simp [Parisi.Local.sqNorm, sq]

private lemma lin_zero_left (y : I → ℝ) :
    Parisi.Local.lin (0 : I → ℝ) y = 0 := by
  simp [Parisi.Local.lin]

private lemma sqNorm_zero_fun :
    Parisi.Local.sqNorm (0 : I → ℝ) = 0 := by
  simp [Parisi.Local.sqNorm]

private lemma contDiff_sqNorm_smul (q : ℝ) :
    ContDiff ℝ ∞ (fun h : I → ℝ => Parisi.Local.sqNorm (q • h)) := by
  have e : (fun h : I → ℝ => Parisi.Local.sqNorm (q • h)) =
      fun h => ∑ i, (q * h i) * (q * h i) :=
    funext fun h => sqNorm_smul_eq q h
  rw [e]
  exact ContDiff.sum fun i _ => by fun_prop

private lemma hasFDerivAt_sq_sum (q : ℝ) :
    HasFDerivAt (fun h : I → ℝ => ∑ i, (q * h i) * (q * h i))
      (0 : (I → ℝ) →L[ℝ] ℝ) 0 := by
  have hc : ∀ i : I, HasFDerivAt (fun h : I → ℝ => q * h i)
      (q • ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) (0 : I → ℝ) :=
    fun i => (hasFDerivAt_apply i (0 : I → ℝ)).const_mul q
  have hsq : ∀ i : I, HasFDerivAt (fun h : I → ℝ => (q * h i) * (q * h i))
      (0 : (I → ℝ) →L[ℝ] ℝ) 0 := by
    intro i
    refine ((hc i).mul' (hc i)).congr_fderiv ?_
    simp
  have hs := HasFDerivAt.fun_sum (u := (Finset.univ : Finset I)) (fun i _ => hsq i)
  exact hs.congr_fderiv (by simp)

private lemma hasFDerivAt_sqNorm_smul (q : ℝ) :
    HasFDerivAt (fun h : I → ℝ => Parisi.Local.sqNorm (q • h))
      (0 : (I → ℝ) →L[ℝ] ℝ) 0 := by
  have e : (fun h : I → ℝ => Parisi.Local.sqNorm (q • h)) =
      fun h => ∑ i, (q * h i) * (q * h i) :=
    funext fun h => sqNorm_smul_eq q h
  rw [e]
  exact hasFDerivAt_sq_sum q

private lemma hasFDerivAt_expNeg (q : ℝ) :
    HasFDerivAt (fun h : I → ℝ => Real.exp (-(Parisi.Local.sqNorm (q • h)) / 2))
      (0 : (I → ℝ) →L[ℝ] ℝ) 0 := by
  have h1 := ((hasFDerivAt_sqNorm_smul (I := I) q).const_mul (-(1 / 2 : ℝ))).exp
  have e : (fun h : I → ℝ => Real.exp (-(Parisi.Local.sqNorm (q • h)) / 2)) =
      fun h => Real.exp (-(1 / 2 : ℝ) * Parisi.Local.sqNorm (q • h)) :=
    funext fun h => by congr 1; ring
  rw [e]
  exact h1.congr_fderiv (by simp)

private lemma hasFDerivAt_comp_smul (q : ℝ) (f : (I → ℝ) → ℝ) (hf : Differentiable ℝ f) :
    HasFDerivAt (fun h : I → ℝ => f (q • h))
      ((fderiv ℝ f (q • (0 : I → ℝ))).comp (q • ContinuousLinearMap.id ℝ (I → ℝ))) 0 := by
  have h1 : HasFDerivAt (fun h : I → ℝ => q • h) (q • ContinuousLinearMap.id ℝ (I → ℝ)) 0 :=
    (hasFDerivAt_id (0 : I → ℝ)).const_smul q
  exact (hf (q • (0 : I → ℝ))).hasFDerivAt.comp (0 : I → ℝ) h1

private lemma kernel_insert_zero (v : I → ℝ) (g : (I → ℝ) → ℝ) :
    Parisi.ST.Sm.kernel (Parisi.ST.Sm.insert v g) 0 = fun y => Parisi.Local.lin v y * g y := by
  funext y
  simp only [Parisi.ST.Sm.kernel, Parisi.ST.Sm.insert, lin_zero_left, Real.exp_zero, one_mul]

private lemma laplace_insert_zero (g : (I → ℝ) → ℝ) (hL : Parisi.ST.Sm.LaplaceFacts g)
    (v : I → ℝ) :
    Integrable (fun y => Parisi.Local.lin v y * g y) (Parisi.iid I).toMeasure ∧
      Parisi.ST.Sm.laplace (Parisi.ST.Sm.insert v g) 0 =
        ∫ y, Parisi.Local.lin v y * g y ∂(Parisi.iid I).toMeasure := by
  have hfun := kernel_insert_zero v g
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact (hL.2.2 0 v).1
  · simp only [Parisi.ST.Sm.laplace, hfun]

public theorem StSmTilt : Parisi.StSmTiltStatement := by
  unfold Parisi.StSmTiltStatement
  intro I _ q g hL hC
  have hdiff : Differentiable ℝ (Parisi.ST.Sm.laplace g) := hL.2.1

  have hT : HasFDerivAt (Parisi.ST.Sm.tilted q g)
      (Real.exp (-(Parisi.Local.sqNorm (q • (0 : I → ℝ))) / 2) •
        (fderiv ℝ (Parisi.ST.Sm.laplace g) (q • (0 : I → ℝ))).comp
          (q • ContinuousLinearMap.id ℝ (I → ℝ))) 0 := by
    have h := (hasFDerivAt_expNeg (I := I) q).mul'
      (hasFDerivAt_comp_smul q (Parisi.ST.Sm.laplace g) hdiff)
    unfold Parisi.ST.Sm.tilted
    refine h.congr_fderiv ?_
    simp
  have hval : ∀ v : I → ℝ,
      fderiv ℝ (Parisi.ST.Sm.tilted q g) 0 v = q * Parisi.ST.Sm.laplace (Parisi.ST.Sm.insert v g) 0 := by
    intro v
    rw [hT.fderiv]
    have h0 : Real.exp (-(Parisi.Local.sqNorm (0 : I → ℝ)) / 2) = 1 := by
      rw [sqNorm_zero_fun]; simp
    simp only [smul_zero, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [h0, one_mul, (hL.2.2 0 v).2]
  refine ⟨?_, ?_⟩
  ·
    unfold Parisi.ST.Sm.tilted
    have hE : ContDiff ℝ ∞ (fun h : I → ℝ => Real.exp (-(Parisi.Local.sqNorm (q • h)) / 2)) :=
      Real.contDiff_exp.comp ((contDiff_sqNorm_smul q).neg.div_const 2)
    have hLg : ContDiff ℝ ∞ (fun h : I → ℝ => Parisi.ST.Sm.laplace g (q • h)) :=
      hC.comp (contDiff_const_smul q)
    exact hE.mul hLg
  · intro v
    exact ⟨(laplace_insert_zero g hL v).1, by rw [hval v, (laplace_insert_zero g hL v).2]⟩

end Parisi.SingleTransfer.Proofs
