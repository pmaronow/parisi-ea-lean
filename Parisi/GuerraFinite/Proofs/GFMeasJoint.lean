module
public import Parisi.GuerraFinite.Statements.Exchange
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Cascade

private theorem gfRef_measurable_aux {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (h : V → ℝ) : Measurable (gfRef (r := r) h) := by
  have hc : Measurable (fun w : Law (Branches r) => (w, boltzmann (gfField h))) :=
    measurable_id.prodMk measurable_const
  exact (MeasureTheory.ProbabilityMeasure.measurable_fun_prod).comp hc

private noncomputable def gfRefKernel {V : Type} [Fintype V] [DecidableEq V] {Ω : Type}
    [MeasurableSpace Ω] (r : ℕ) (h : V → ℝ) :
    Kernel (Law (Branches r) × Ω) (GFState V r) :=
  ⟨fun p => gfRef (r := r) h p.1, (gfRef_measurable_aux r h).comp measurable_fst⟩

private instance gfRefKernel_markov {V : Type} [Fintype V] [DecidableEq V] {Ω : Type}
    [MeasurableSpace Ω] (r : ℕ) (h : V → ℝ) : IsMarkovKernel (gfRefKernel (Ω := Ω) r h) :=
  ⟨fun p => gfRefProbability h p.1⟩

private theorem gfJoint_measurable_aux {V Ω : Type} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] (r : ℕ) (h : V → ℝ) (H : Ω → GFState V r → ℝ)
    (hH : Measurable (Function.uncurry H)) : Measurable (gfJoint h H) := by
  have hf : Measurable (fun q : (Law (Branches r) × Ω) × GFState V r =>
      Real.exp (H q.1.2 q.2)) :=
    Real.measurable_exp.comp
      (hH.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hint : StronglyMeasurable (fun p : Law (Branches r) × Ω =>
      ∫ x, Real.exp (H p.2 x) ∂(gfRefKernel (Ω := Ω) r h p)) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := gfRefKernel (Ω := Ω) r h)
      hf.stronglyMeasurable
  exact hint.measurable.log

public theorem GFMeasJoint : Parisi.GFMeasJointStatement := by
  unfold Parisi.GFMeasJointStatement
  intro V Ω _ _ _ r h H hH
  exact ⟨gfRef_measurable_aux r h, gfJoint_measurable_aux r h H hH⟩

end Parisi.GuerraFinite.Proofs
