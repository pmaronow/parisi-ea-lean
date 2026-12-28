module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open Parisi

private theorem xsDir_gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (v : E) (hf : ContDiff ℝ 2 f)
    (hg : ∀ z : E, HasDerivAt (fun r : ℝ => f (z + r • v)) (g z) 0)
    (y : E) (c : ℝ) (hc : HasDerivAt (fun r : ℝ => g (y + r • v)) c 0) :
    fderiv ℝ f y v = g y ∧ c = fderiv ℝ (fderiv ℝ f) y v v := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hFd : Differentiable ℝ (fderiv ℝ f) := hF.differentiable (by norm_num)

  have hline : ∀ z : E, HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    intro z
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hpt : ∀ z : E, z + (0 : ℝ) • v = z := fun z => by simp

  have h1 : ∀ z : E, fderiv ℝ f z v = g z := by
    intro z
    have hFz : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
      rw [hpt z]
      exact (hd z).hasFDerivAt
    have hcomp : HasDerivAt (fun r : ℝ => f (z + r • v)) (fderiv ℝ f z v) 0 :=
      hFz.comp_hasDerivAt 0 (hline z)
    exact hcomp.unique (hg z)

  have hHg : (fun w : E => (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ f w)) = g :=
    funext fun w => h1 w

  have hG : HasFDerivAt (fun w : E => (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ f w))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) y)) (y + (0 : ℝ) • v) := by
    rw [hpt y]
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y (hFd y).hasFDerivAt
  have hD : HasDerivAt (fun r : ℝ => g (y + r • v))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) y) v) 0 := by
    rw [← hHg]
    exact hG.comp_hasDerivAt 0 (hline y)
  have hval : c = fderiv ℝ (fderiv ℝ f) y v v := by
    have hu := hc.unique hD
    rw [hu]
    simp
  exact ⟨h1 y, hval⟩

public theorem XsDirection : Parisi.XsDirectionStatement := by
  unfold Parisi.XsDirectionStatement
  intro d L f g j hf hg y c hc
  obtain ⟨h1, h2⟩ := xsDir_gen f g (Pi.single j (1 : ℝ)) hf
    (fun z => hg z) y c hc
  refine ⟨h1, ?_⟩
  unfold Parisi.Local.secondDir
  exact h2.symm

end Parisi.ExchangeScore.Proofs
