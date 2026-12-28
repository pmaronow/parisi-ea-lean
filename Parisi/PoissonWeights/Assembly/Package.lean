module
public import Parisi.PoissonWeights.Assembly.Moments
public import Parisi.PoissonWeights.Assembly.Reindex
public import Parisi.PoissonWeights.Assembly.Slots
public import Parisi.Packages.Interface

public section
open MeasureTheory
namespace Parisi.PoissonWeights
open Cascade Contracts

theorem draws_of_leafLaw (hr : ReplicasStatement) (hn : NormalizeStatement)
    (he : LeafLawStatement) (hp : PowerStatement) : DrawStatement := by
  intro r m h
  refine ⟨(hr.1 _).1.comp (hn r m).1, ?_⟩
  filter_upwards [(hp r m h).1] with ω hω
  have hf := he r m ω hω.1 hω.2
  refine ⟨Measurable.of_eval (fun i => hf.measurable.comp (measurable_pi_apply i)), ?_⟩
  unfold replicas
  rw [Measure.coe_toProbabilityMeasure,
    Measure.infinitePi_map_pi _ (f := fun _ => encode r) (fun _ => hf.measurable)]
  simp only [hf.map_eq]

theorem weights_of_moments (hn : NormalizeStatement) (hp : PowerStatement) (hl : LogStatement) :
    PoissonWeightsStatement := by
  intro r m h
  obtain ⟨hg, hb, _⟩ := hp r m h
  exact ⟨(hn r m).1, hg, (hl r m h).2, hb,
    hg.mono fun ω hω => (hn r m).2 ω hω.1 hω.2⟩

theorem results_of_adapters (hIndex : ReindexStatement) (hForget : ForgetAdapterStatement)
    (hTest : SlotTestStatement) (hBad : BadCountMeasurableStatement)
    (hOne : LaplaceOneStatement) (hRead : ReadSlotsStatement)
    (hExp : ExponentsStatement) (hMom : MomentAdapterStatement) (hLog : LogAdapterStatement)
    (hArr : PoissonArrivalStatement) (hRep : ReplicasStatement) :
    PoissonWeightsStatement ∧ ForestSlotsStatement ∧ DrawStatement ∧ PowerStatement ∧
      LogStatement := by
  have hr := rawLaw_of_reindex hIndex hForget
  obtain ⟨_, _, _, ht, hn, he⟩ := hIndex
  have hp := power_of_raw hExp hr ht hMom
  have hl := log_of_raw hExp hr ht massMeasurable hLog
  exact ⟨weights_of_moments hn hp hl,
    forestSlots_of_cloud (cloudSlots_of_laplace hArr hTest hBad hOne hRead),
    draws_of_leafLaw hRep hn he hp, hp, hl⟩

theorem package_of_leaves
    (hAtom : WeightAtomStatement) (hCount : CountableLawStatement)
    (hMeas : AtomMeasurableStatement) (hPlace : PlaceBijectiveStatement)
    (hPi : ReindexPiStatement) (hRoot : SeparateRootStatement) (hRows : MapRowsStatement)
    (hJoin : JoinSplitStatement) (hSplit : SplitJoinStatement) (hUnpack : UnpackMeasurableStatement)
    (hStep : PathStepStatement) (hTotal : TotalAdapterStatement)
    (hLabel : LabeledAtomStatement) (hPush : PushAtomsStatement) (hForget : ForgetAdapterStatement)
    (hTest : SlotTestStatement) (hBad : BadCountMeasurableStatement)
    (hOne : LaplaceOneStatement) (hRead : ReadSlotsStatement)
    (hExp : ExponentsStatement) (hMom : MomentAdapterStatement) (hLog : LogAdapterStatement) :
    PoissonWeightsPackageStatement := by
  intro hArr hRep
  have he := reindex_of_leaves hAtom hCount hMeas hPlace hPi hRoot hRows hJoin hSplit hUnpack
    hStep hTotal hLabel hPush
  exact (results_of_adapters he hForget hTest hBad hOne hRead hExp hMom hLog hArr hRep).1

end Parisi.PoissonWeights
