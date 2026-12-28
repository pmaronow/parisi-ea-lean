module
public import Parisi.LocalChain.Statements.High
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

namespace Parisi.LocalChain.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private def mixKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (G : X → ProbabilityMeasure Y) (hG : Measurable G) : ProbabilityTheory.Kernel X Y where
  toFun ω := (G ω).toMeasure
  measurable' := measurable_subtype_coe.comp hG

private lemma memLp_of_bdd {Y : Type} [MeasurableSpace Y] (m : MeasureTheory.Measure Y)
    [MeasureTheory.IsFiniteMeasure m] {F : Y → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, ‖F y‖ ≤ C) (q : ℝ≥0∞) : MeasureTheory.MemLp F q m :=
  MeasureTheory.MemLp.of_bound hF.aestronglyMeasurable C (MeasureTheory.ae_of_all _ hC)

private lemma integrable_of_bdd {Y : Type} [MeasurableSpace Y] (m : MeasureTheory.Measure Y)
    [MeasureTheory.IsFiniteMeasure m] {F : Y → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, ‖F y‖ ≤ C) : MeasureTheory.Integrable F m :=
  MeasureTheory.memLp_one_iff_integrable.mp (memLp_of_bdd m hF hC 1)

private lemma bind_eq_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : MeasureTheory.Measure X) (κ : ProbabilityTheory.Kernel X Y) :
    ν.bind κ = (κ ∘ₖ ProbabilityTheory.Kernel.const Unit ν) () :=
  MeasureTheory.Measure.comp_eq_comp_const_apply

public theorem LCHighBind : Parisi.LCHighBindStatement := by
  intro X Y mX mY ν G hν hG
  dsimp only
  have hprob : IsProbabilityMeasure (ν.bind fun ω => (G ω).toMeasure) :=
    isProbabilityMeasure_bind (mixKernel G hG).measurable.aemeasurable
      (ae_of_all _ fun ω => (inferInstance : IsProbabilityMeasure (G ω).toMeasure))
  refine ⟨hprob, ?_⟩
  intro F hF hbd
  obtain ⟨C, hC⟩ := hbd
  have hbind : (ν.bind fun ω => (G ω).toMeasure)
      = (mixKernel G hG ∘ₖ ProbabilityTheory.Kernel.const Unit ν) () :=
    bind_eq_comp ν (mixKernel G hG)
  have hmix : Integrable F (ν.bind fun ω => (G ω).toMeasure) :=
    integrable_of_bdd _ hF hC
  have houter : Integrable F ((mixKernel G hG ∘ₖ ProbabilityTheory.Kernel.const Unit ν) ()) := by
    rw [← hbind]
    exact hmix
  have hint := Integrable.integral_comp houter
  rw [ProbabilityTheory.Kernel.const_apply] at hint
  have hiter : Integrable (fun ω => ∫ y, F y ∂(G ω).toMeasure) ν := hint
  have heq : (∫ ω, ∫ y, F y ∂(G ω).toMeasure ∂ν)
      = ∫ y, F y ∂(ν.bind fun ω => (G ω).toMeasure) := by
    have h := ProbabilityTheory.Kernel.integral_comp houter
    rw [ProbabilityTheory.Kernel.const_apply] at h
    rw [hbind]
    exact h.symm
  exact ⟨fun ω => integrable_of_bdd _ hF hC, hiter, hmix,
    fun q => memLp_of_bdd _ hF hC q, heq⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighBind : Parisi.LCHighBindStatement :=
  Parisi.LocalChain.Proofs.LCHighBind
