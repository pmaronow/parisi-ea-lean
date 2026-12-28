module
public import Parisi.PeriodicCompactness.Assembly.Kernels
public import Parisi.PeriodicCompactness.Assembly.Coordinates
public import Parisi.PeriodicCompactness.Assembly.Lift
public import Parisi.PeriodicCompactness.Assembly.Limits
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem periodicCompactnessPackage_of_leaves
    (hSide : pcSideKernelStatement) (hMass : pcKernelMassStatement)
    (hTail : pcTailZeroStatement)
    (hTor : pcTorusDirectionsStatement) (hLat : pcLatticeDirectionsStatement)
    (hIndex : pcIndexStatement) (hRead : pcReadContinuousStatement)
    (hVar : pcBondVarStatement) (hScale : pcScaleLawStatement) (hGroup : pcGroupLawStatement)
    (hOut : pcOutsideStatement) (hZero : pcZeroBondsStatement)
    (hReindex : pcReindexStatement) (hCancel : pcCancelStatement)
    (hState : pcFiniteStateStatement) (hRepeat : pcReadRepeatStatement)
    (hSpaces : pcSpacesStatement) (hTight : pcTightAdapterStatement)
    (hExtract : pcExtractStatement) (hRefine : pcRefineStatement)
    (hMarginal : pcDonorMarginalStatement) (hWitness : pcWitnessStatement) :
    PeriodicCompactnessPackageStatement := by
  intro hg hk hw
  have ha := pcAdmissible_of_kernels hg hSide hMass pcLocalKernel_of_representatives hTail
  have hProduct := pcProductLaw_of_coordinates hIndex hVar hScale hGroup
  have hLattice := pcLatticeLaw_of_directions hLat hProduct
  have hTorus := pcTorusLaw_of_directions hg hTor hSide hProduct
  have hEnergy := pcEnergy_of_reindex hg hSide hTor hOut hZero hReindex hCancel
  have hSpin := pcSpinRepeat_of_energy hk hState hEnergy
  have hProject := pcProjectRegular_of_read hRead
  have hJoint := pcJointLaw_of_repeat hk hRead hProject hTorus hSpin hRepeat
  exact pcCompactness_of_limits hw hSpaces ha hRead hProject hLattice hJoint
    hTight hExtract hRefine hWitness hMarginal

end Parisi
