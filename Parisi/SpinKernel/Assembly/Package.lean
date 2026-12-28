module
public import Parisi.Packages.Interface
public import Parisi.SpinKernel.Assembly.Finite
public import Parisi.SpinKernel.Assembly.Kernels
public import Parisi.SpinKernel.Assembly.Profile

public section
namespace Parisi
open Contracts

theorem spinKernelPackage_of_clauses (hf : spinKernelFiniteStatement)
    (hm : spinKernelMeasStatement) (hp : spinKernelProfileStatement)
    (ht : spinKernelPeriodicStatement) : SpinKernelPackageStatement :=
  ⟨hf, hm, hp, ht⟩

theorem spinKernelPackage_of_leaves
    (hAtom : spinKernelAtomStatement)
    (hJoin : spinKernelJoinStatement)
    (hImage : spinKernelImageStatement)
    (hCancel : spinKernelCancelStatement)
    (hLaw : spinKernelLawMeasStatement)
    (hEnergy : spinKernelEnergyStatement)
    (hFeature : spinKernelFeatureStatement)
    (hSandwich : spinKernelSandwichStatement)
    (hInterval : spinKernelLogIntervalStatement) :
    SpinKernelPackageStatement := by
  have hMass := spinKernelMass_of_atom spinKernelPos hAtom
  have hScale := spinKernelScale_of_mass spinKernelPos hMass
  have hRest := spinKernelRestriction_of_scale hJoin hImage hScale
  have hPin := spinKernelPin_of_restriction spinKernelPos hRest hCancel
  have hSupp := spinKernelSupport_of_mass spinKernelPos hMass
  have hReal := spinKernelRealized_of_mass hMass spinKernelPartitionMeas hLaw
  have hBound := spinKernelAmplitudeBound_of_feature hFeature
  have hLog := spinKernelLogBound_of_sandwich hSandwich hInterval
  have hEnv := spinKernelEnvelope_of_coordinate spinKernelCoordinate
  have hInt := spinKernelLogIntegrable_of_bound spinKernelAmplitudeMeas
    spinKernelPartitionMeas hBound hLog hEnv
  exact spinKernelPackage_of_clauses
    (spinKernelFinite_of_pin spinKernelPos spinKernelEmpty hMass hSupp hPin)
    (spinKernelMeas_of_pin hReal hPin spinKernelMap)
    (spinKernelProfile_of_amplitude spinKernelAmplitudeMeas hReal hInt spinKernelDelete)
    (spinKernelPeriodic_of_gibbs (spinKernelGibbs_of_energy hReal hEnergy)
      spinKernelMap spinKernelPull)

end Parisi
