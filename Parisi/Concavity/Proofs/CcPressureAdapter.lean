module

public import Parisi.Concavity.Statements.Model
public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus

namespace Parisi.Concavity.Proofs

open Parisi Parisi.Local MeasureTheory

private theorem ccPressure_of_gaussian_partition
    (hg : CcGaussianStatement) (hz : CcPartitionStatement) : CcPressureStatement := by
  intro V _ _ h s
  have hfun :
      (fun z => Real.log (partition (amplitudeEnergy (varianceAmplitude h s) z))) =
        fun z => Real.log (SpinGlass.monomialPartition (ccSites V) (Sum.elim h s) z) := by
    funext z
    rw [hz V h s z]
  refine ⟨?_, ?_⟩
  · rw [hg (Features V), hfun]
    exact SpinGlass.integrable_monomialLogPartition (ccSites V) (Sum.elim h s)
  · unfold Local.free SpinGlass.monomialPressure
    rw [hg (Features V), hfun]

public theorem CcPressureAdapter : Parisi.CcPressureAdapterStatement :=
  fun hg hz => ccPressure_of_gaussian_partition hg hz

end Parisi.Concavity.Proofs
