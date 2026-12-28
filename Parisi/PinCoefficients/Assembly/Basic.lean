module
public import Parisi.PinCoefficients.Statements.Basic
public import Parisi.Core.Interface
public import Parisi.Local.Interface

public section
open MeasureTheory
namespace Parisi
open Spatial Contracts

theorem PCHamiltonian_of_extra (extra : PCExtraStatement) (add : PCAdditiveStatement) :
    PCHamiltonianStatement :=
  add extra

theorem PCBasic_of_measurability (ham : PCHamiltonianStatement)
    (num : PCNumeratorMeasStatement) (val : PCValueStatement)
    (lik : PCLikelihoodStatement) : PCBasicStatement := by
  intro p d L B
  have ht : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Cascade.markedLaw
    infer_instance
  have ha : IsProbabilityMeasure (ambient d L) := by
    unfold ambient
    infer_instance
  exact ⟨ht, ha, (lik p d L B).1, (lik p d L B).2,
    fun i F => ⟨num ham p d L B i F, val ham p d L B i F⟩⟩

theorem PCBasic_of_steps (extra : PCExtraStatement) (add : PCAdditiveStatement)
    (num : PCNumeratorMeasStatement) (val : PCValueStatement)
    (lik : PCLikelihoodStatement) : PCBasicStatement :=
  PCBasic_of_measurability (PCHamiltonian_of_extra extra add) num val lik

theorem PCIncident_of_geometry (geo : GeometryStatement) (star : PCStarCountStatement)
    (unionCount : PCUnionCountStatement) : PCIncidentStatement := by
  intro d L
  have h := (geo d).2.2 L
  exact unionCount d L (star d L h.1.2.1 h.2.2.2.1)

theorem PCNormal_of_gaussian (gauss : GaussianStatement) (realPart : PCRealPartStatement) :
    PCNormalStatement :=
  realPart gauss.2.2.1

end Parisi
