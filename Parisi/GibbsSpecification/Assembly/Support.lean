module
public import Parisi.GibbsSpecification.Statements.Support
public import Parisi.Main.Interface

public section
open MeasureTheory Filter
namespace Parisi
open Main Contracts

theorem gsSimultaneous_of_fixed (h : GSFixedLimitStatement) : GSSimultaneousStatement := by
  intro p d P
  refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun B => ae_all_iff.mpr fun s =>
    ae_all_iff.mpr fun t => ?_
  by_cases hd : Disjoint A B
  · exact (h p d P A B s t hd).mono fun _ hz _ => hz
  · exact Eventually.of_forall fun _ hx => (hd hx).elim

theorem gsWindowTest_of_limits (ha : GSAnalyticStatement) (hf : GSFiniteStatement)
    (hc : GSFixedLimitStatement) (hg : GSGibbsStatement) : GSWindowTestStatement := by
  constructor
  · intro p d A B s t h
    refine ⟨ha.2.1 p d A B s t, fun z => (ha.2.2 p d A s z.1 z.2).2.2 _,
      hf.2.1 p d A B s t h, fun P => ?_⟩
    have hz : (fun z => DLRResidual p A s (cylinder B t) z ^ 2) =ᵐ[P.val.toMeasure]
        (fun _ => (0 : ℝ)) :=
      (hc p d P A B s t h).mono fun _ he => by simp [he]
    exact ⟨(integrable_const (0 : ℝ)).congr hz.symm, (integral_congr_ae hz).trans (integral_zero _ _)⟩
  · exact fun p d P => (gsSimultaneous_of_fixed hc p d P).and (hg p d P)

theorem gsWindowTest_of_adapters
    (ha : GSAnalyticStatement) (hm : GSJointMapsStatement)
    (hr : GSAdmissibleStatement) (hf : GSFiniteStatement)
    (hl : GSLiftStatement) (hp : GSProbeStatement)
    (hc : GSCylinderAdapterStatement) (hg : GSSupportAdapterStatement) :
    GSWindowTestStatement :=
  gsWindowTest_of_limits ha hf (hc hr hm hl ha.1 hp hf.1) (hg hr hm hl ha.1 hf.1)

theorem gibbsSpecification_of_windowTest
    (ht : GSWindowTestStatement) (hf : GSEventualStatement) : GibbsSpecificationStatement :=
  ⟨fun p d A B s t h => ⟨(ht.1 p d A B s t h).1, hf p d A B s t h⟩,
    fun p d P => (ht.2 p d P).mono fun _ hz => hz.2⟩

end Parisi
