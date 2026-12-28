module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open MeasureTheory Set

private lemma tangent_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (hGc : ConvexOn ℝ univ G) (hGd : Differentiable ℝ G) (z : E) :
    fderiv ℝ G 0 z ≤ G z - G 0 := by
  have hline : HasDerivAt (⇑(LinearMap.toSpanSingleton ℝ E z)) z 0 := by
    have hfun : (⇑(LinearMap.toSpanSingleton ℝ E z) : ℝ → E) = fun t : ℝ => t • z := by
      funext t
      simp
    rw [hfun]
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const z
    rw [one_smul] at h
    exact h
  have hG0 : HasFDerivAt G (fderiv ℝ G 0) (⇑(LinearMap.toSpanSingleton ℝ E z) 0) := by
    simp only [LinearMap.toSpanSingleton_apply, zero_smul]
    exact (hGd 0).hasFDerivAt
  have hcomp : HasDerivAt (G ∘ ⇑(LinearMap.toSpanSingleton ℝ E z)) (fderiv ℝ G 0 z) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hG0 hline
  have hconv : ConvexOn ℝ univ (G ∘ ⇑(LinearMap.toSpanSingleton ℝ E z)) := by
    have h := hGc.comp_linearMap (LinearMap.toSpanSingleton ℝ E z)
    rwa [preimage_univ] at h
  have key := hconv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one hcomp
  simpa [slope_def_field] using key

private lemma integrable_exp_of_tangent {I : Type} [Fintype I] [DecidableEq I] (F : (I → ℝ) → ℝ)
    (L : (I → ℝ) →L[ℝ] ℝ) (hcont : Continuous F)
    (hbound : ∀ z, F z ≤ F 0 - L z)
    (hcplx : Integrable (fun z : I → ℝ => Complex.exp
      (∑ i, ((-(L (fun j => if i = j then 1 else 0)) : ℝ) : ℂ) * ((z i : ℝ) : ℂ)))
      (iid I).toMeasure) :
    Integrable (fun z => Real.exp (F z)) (iid I).toMeasure := by
  have hdec : ∀ z : I → ℝ, L z = ∑ i, z i * L (fun j => if i = j then 1 else 0) := by
    intro z
    have h := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) z
    simpa [smul_eq_mul] using h
  have hS : ∀ z : I → ℝ, -(L z) = ∑ i, -(L (fun j => if i = j then 1 else 0)) * z i := by
    intro z
    rw [hdec z, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcx : ∀ z : I → ℝ,
      (∑ i, ((-(L (fun j => if i = j then 1 else 0)) : ℝ) : ℂ) * ((z i : ℝ) : ℂ))
        = ((-(L z) : ℝ) : ℂ) := by
    intro z
    rw [hS z]
    simp [Complex.ofReal_sum]
  have hn : ∀ z : I → ℝ,
      ‖Complex.exp (∑ i, ((-(L (fun j => if i = j then 1 else 0)) : ℝ) : ℂ) * ((z i : ℝ) : ℂ))‖
        = Real.exp (-(L z)) := by
    intro z
    rw [hcx z, Complex.norm_exp_ofReal]
  have hb : ∀ z : I → ℝ,
      ‖Real.exp (F z)‖ ≤ Real.exp (F 0) *
        ‖Complex.exp (∑ i, ((-(L (fun j => if i = j then 1 else 0)) : ℝ) : ℂ) * ((z i : ℝ) : ℂ))‖ := by
    intro z
    rw [hn z, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hbound z])
  have hint : Integrable (fun z : I → ℝ => Real.exp (F 0) *
      ‖Complex.exp (∑ i, ((-(L (fun j => if i = j then 1 else 0)) : ℝ) : ℂ) * ((z i : ℝ) : ℂ))‖)
      (iid I).toMeasure :=
    hcplx.norm.const_mul (Real.exp (F 0))
  have hmeas : AEStronglyMeasurable (fun z : I → ℝ => Real.exp (F z)) (iid I).toMeasure :=
    (Real.continuous_exp.comp hcont).aestronglyMeasurable
  exact Integrable.mono' hint hmeas (ae_of_all _ hb)

public theorem auxPathSmTangent : Parisi.auxPathSmTangentStatement := by
  unfold Parisi.auxPathSmTangentStatement
  intro hG I _ F hC hcv
  classical
  rcases hG with ⟨-, -, hcplxAll, -, -⟩
  have hGd : Differentiable ℝ (fun z : I → ℝ => -F z) := hC.differentiable (by simp)
  have hcont : Continuous F := by
    have h : Continuous (fun z => -(-F z)) := hC.continuous.neg
    exact h.congr (fun z => neg_neg (F z))
  have hbound : ∀ z, F z ≤ F 0 - fderiv ℝ (fun z : I → ℝ => -F z) 0 z := by
    intro z
    have h : fderiv ℝ (fun z : I → ℝ => -F z) 0 z ≤ -F z - -F 0 := tangent_along _ hcv hGd z
    linarith
  exact integrable_exp_of_tangent F (fderiv ℝ (fun z : I → ℝ => -F z) 0) hcont hbound
    (hcplxAll I (fun i => ((-(fderiv ℝ (fun z : I → ℝ => -F z) 0
      (fun j => if i = j then 1 else 0)) : ℝ) : ℂ))).1

end Parisi.AuxPath.Proofs
