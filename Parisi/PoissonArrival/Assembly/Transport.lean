module
public import Parisi.PoissonArrival.Statements.Cloud
public import Parisi.PoissonArrival.Statements.Laplace
public import Parisi.Cascade.Interface

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Parisi.PoissonArrival
open Parisi.Cascade
open OAI.IsingPerceptron hiding cloudSum

theorem intensity_eq_powerIntensity (a : ℝ) : intensity a = powerIntensity a := rfl

theorem componentIdentity : ComponentIdentityStatement := by
  intro a
  exact ⟨intensity_eq_powerIntensity a, rfl⟩

theorem countingLaw_of_cells (components : ComponentIdentityStatement)
    (cells : CellProductStatement) (push : LabeledPushStatement) : CountingLawStatement := by
  intro a ha
  refine ⟨?_, (cells a).2.2⟩
  rw [(cells a).1, (components a).2]
  exact push a ha

theorem cloudTransport_of_countingLaw (law : CountingLawStatement)
    (occupied : OccupiedIntegralStatement) : CloudTransportStatement := by
  intro a ha f hf
  have h := (law a ha).1
  have hm : Measurable (fun ν : Measure ℝ => ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :=
    Measure.measurable_lintegral hf.ennreal_ofReal
  have heq : cloudSum f = fun e => ∫⁻ x, ENNReal.ofReal (f x) ∂labeledPoissonMeasure e :=
    (funext (occupied f hf)).symm
  rw [heq]
  refine ⟨hm.comp h.measurable, ?_⟩
  intro g hg
  exact h.lintegral_comp (hg.comp hm)

theorem measureLaplace_of_real (scalar : ExpMinusStatement)
    (realTest : RealLaplaceStatement) : MeasureLaplaceStatement := by
  intro a ha f hf hpos
  obtain ⟨hi, he⟩ := realTest a ha f hf hpos
  have hc := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => negExp_nonneg _)
  simp only [scalar.2]
  exact hc.symm.trans (congrArg ENNReal.ofReal he)

theorem poissonArrival_of_transport (transfer : CloudTransportStatement)
    (scalar : ExpMinusStatement) (measureTest : MeasureLaplaceStatement) :
    Contracts.PoissonArrivalStatement := by
  intro a ha f hf hpos
  exact ((transfer a ha f hf).2 expMinus scalar.1).trans (measureTest a ha f hf hpos)

end Parisi.PoissonArrival
