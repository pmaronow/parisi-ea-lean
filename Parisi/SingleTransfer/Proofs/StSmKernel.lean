module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

namespace Parisi.SingleTransfer.Proofs

private lemma eval_dual_measurable {I : Type} [Fintype I]
    (hc : Continuous (Parisi.ST.Sm.dual (I := I))) (x : I → ℝ) :
    Measurable fun y : I → ℝ => Parisi.ST.Sm.dual y x :=
  (hc.clm_apply continuous_const).measurable

private lemma kernel_measurable_of_dual {I : Type} [Fintype I]
    (hD : Parisi.ST.Sm.DualFacts I) (g : (I → ℝ) → ℝ) (hg : Measurable g) (x : I → ℝ) :
    Measurable (Parisi.ST.Sm.kernel g x) := by
  obtain ⟨hc, hl, -, -⟩ := hD
  have hev := eval_dual_measurable hc x
  have hk : Measurable fun y : I → ℝ => Real.exp (Parisi.ST.Sm.dual y x) * g y :=
    (Real.continuous_exp.measurable.comp hev).mul hg
  have heq : Parisi.ST.Sm.kernel g x = fun y : I → ℝ => Real.exp (Parisi.ST.Sm.dual y x) * g y := by
    funext y
    unfold Parisi.ST.Sm.kernel
    rw [hl y x]
  rw [heq]
  exact hk

private lemma diffKernel_measurable_of_dual {I : Type} [Fintype I]
    (hD : Parisi.ST.Sm.DualFacts I) (g : (I → ℝ) → ℝ) (hg : Measurable g) (x : I → ℝ) :
    Measurable (Parisi.ST.Sm.diffKernel g x) := by
  have hk := kernel_measurable_of_dual hD g hg x
  obtain ⟨hc, -, -, -⟩ := hD
  unfold Parisi.ST.Sm.diffKernel
  exact hk.smul hc.measurable

private lemma kernel_hasFDerivAt_of_dual {I : Type} [Fintype I]
    (hD : Parisi.ST.Sm.DualFacts I) (g : (I → ℝ) → ℝ) (y x : I → ℝ) :
    HasFDerivAt (fun u : I → ℝ => Parisi.ST.Sm.kernel g u y)
      (Parisi.ST.Sm.diffKernel g x y) x := by
  obtain ⟨-, hl, -, -⟩ := hD
  have hfun : (fun u : I → ℝ => Parisi.ST.Sm.kernel g u y)
      = fun u : I → ℝ => Real.exp (Parisi.ST.Sm.dual y u) * g y := by
    funext u
    unfold Parisi.ST.Sm.kernel
    rw [hl y u]
  rw [hfun]
  have hexp : HasFDerivAt (fun u : I → ℝ => Real.exp (Parisi.ST.Sm.dual y u))
      (Real.exp (Parisi.ST.Sm.dual y x) • Parisi.ST.Sm.dual y) x :=
    (ContinuousLinearMap.hasFDerivAt (Parisi.ST.Sm.dual y)).exp
  have h := hexp.mul_const (g y)
  convert h using 1
  ext v
  simp only [Parisi.ST.Sm.diffKernel, Parisi.ST.Sm.kernel, smul_apply, smul_eq_mul]
  rw [hl y x]
  ring

public theorem StSmKernel : Parisi.StSmKernelStatement := by
  unfold Parisi.StSmKernelStatement
  intro I _ hD g hg
  unfold Parisi.ST.Sm.Growth at hg
  obtain ⟨hgm, -⟩ := hg
  unfold Parisi.ST.Sm.KernelFacts
  refine ⟨kernel_measurable_of_dual hD g hgm, diffKernel_measurable_of_dual hD g hgm, ?_⟩
  intro y x
  exact kernel_hasFDerivAt_of_dual hD g y x

end Parisi.SingleTransfer.Proofs
