module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Filter Topology

private lemma diffKernel_apply_eq {I : Type} [Fintype I] (hd : Parisi.ST.Sm.DualFacts I)
    (g : (I → ℝ) → ℝ) (x v y : I → ℝ) :
    Parisi.ST.Sm.diffKernel g x y v = Parisi.ST.Sm.kernel (Parisi.ST.Sm.insert v g) x y := by
  obtain ⟨_, hlin, _, _⟩ := hd
  unfold Parisi.ST.Sm.diffKernel Parisi.ST.Sm.kernel Parisi.ST.Sm.insert
  rw [smul_apply, smul_eq_mul, hlin y v]
  ring

private lemma kernel_integrable' {I : Type} [Fintype I] (g : (I → ℝ) → ℝ)
    (hKm : ∀ x, Measurable (Parisi.ST.Sm.kernel g x))
    (hD : Parisi.ST.Sm.Dominated g) (x : I → ℝ) :
    Integrable (Parisi.ST.Sm.kernel g x) (Parisi.iid I).toMeasure := by
  obtain ⟨h, hh, hb, -⟩ := hD x
  exact hh.mono' (hKm x).aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hb y))

private lemma diffKernel_integrable' {I : Type} [Fintype I] (g : (I → ℝ) → ℝ)
    (hDm : ∀ x, Measurable (Parisi.ST.Sm.diffKernel g x))
    (hD : Parisi.ST.Sm.Dominated g) (x : I → ℝ) :
    Integrable (Parisi.ST.Sm.diffKernel g x) (Parisi.iid I).toMeasure := by
  obtain ⟨h, hh, -, hdb⟩ := hD x
  exact hh.mono' (hDm x).aestronglyMeasurable
    (ae_of_all _ fun y => hdb y x (Metric.mem_ball_self one_pos))

private lemma laplace_hasFDerivAt' {I : Type} [Fintype I] (g : (I → ℝ) → ℝ)
    (hKm : ∀ x, Measurable (Parisi.ST.Sm.kernel g x))
    (hDm : ∀ x, Measurable (Parisi.ST.Sm.diffKernel g x))
    (hder : ∀ y x, HasFDerivAt (fun u => Parisi.ST.Sm.kernel g u y)
      (Parisi.ST.Sm.diffKernel g x y) x)
    (hD : Parisi.ST.Sm.Dominated g) (x : I → ℝ) :
    HasFDerivAt (Parisi.ST.Sm.laplace g)
      (∫ y, Parisi.ST.Sm.diffKernel g x y ∂(Parisi.iid I).toMeasure) x := by
  obtain ⟨h, hh, -, hdb⟩ := hD x
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u y => Parisi.ST.Sm.kernel g u y)
    (F' := fun u y => Parisi.ST.Sm.diffKernel g u y)
    (bound := h) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun u => (hKm u).aestronglyMeasurable)
    (kernel_integrable' g hKm hD x)
    (hDm x).aestronglyMeasurable
    (ae_of_all _ fun y u hu => hdb y u hu)
    hh
    (ae_of_all _ fun y u _ => hder y u)

public theorem StSmUnder : Parisi.StSmUnderStatement := by
  unfold Parisi.StSmUnderStatement
  intro I _ hd g hK hD
  obtain ⟨hKm, hDm, hder⟩ := hK
  unfold Parisi.ST.Sm.LaplaceFacts
  refine ⟨fun x => kernel_integrable' g hKm hD x, ?_, ?_⟩
  · intro x
    exact (laplace_hasFDerivAt' g hKm hDm hder hD x).differentiableAt
  · intro x v
    refine ⟨?_, ?_⟩
    · exact Integrable.congr
        ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (diffKernel_integrable' g hDm hD x))
        (ae_of_all _ fun y => diffKernel_apply_eq hd g x v y)
    · rw [(laplace_hasFDerivAt' g hKm hDm hder hD x).fderiv,
        ContinuousLinearMap.integral_apply (diffKernel_integrable' g hDm hD x) v]
      unfold Parisi.ST.Sm.laplace
      exact integral_congr_ae (ae_of_all _ fun y => diffKernel_apply_eq hd g x v y)

end Parisi.SingleTransfer.Proofs
