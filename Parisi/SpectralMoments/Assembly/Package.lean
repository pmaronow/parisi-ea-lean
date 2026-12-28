module
public import Parisi.SpectralMoments.Assembly.Angular
public import Parisi.SpectralMoments.Assembly.Rows
public import Parisi.SpectralMoments.Assembly.Replicas
public import Parisi.SpectralMoments.Assembly.Moments
public import Parisi.SpectralMoments.Assembly.Symmetry
public import Parisi.Packages.Interface

public section
namespace Parisi
open Spatial Contracts Filter

theorem smVolume_of_moments (hm : SmMomentsStatement) (ho : SmOriginStatement)
    (hd : SmDensityStatement) (ha : SmAngularStatement) (hl : SmLowStatement)
    (hr : SmRowStatement) : SmVolumeStatement := by
  intro hg p d L i hs hx hw
  have moment := hm p d L i hs hw
  have den := hd hg p d L i hx hw
  have angle := ha d L (density p i) den.1 den.2
  have hgEq := (ho hg p d L i hs hx).trans (moment (unit d L) 0 1 Nat.zero_ne_one).1
  refine ⟨hgEq.trans angle.1, ?_, hr d L hs (((hg d).2.2 L).1.2.1)⟩
  intro s a b hab
  obtain ⟨highEq, rawEq⟩ := moment s a b hab
  rw [hgEq, highEq, rawEq]
  exact ⟨angle.2 s, (hl p d L i hs hw s).trans (add_le_add le_rfl (angle.2 s))⟩

theorem smPackage_of_volume (hl : SmLawStatement) (hv : SmVolumeStatement) :
    SpectralMomentsPackageStatement := by
  intro hs hx hr hg p
  exact Eventually.mono hs fun d hd L i =>
    hv hg p d L i (hd L) (hx p d L) (hl hr p d L (hx p d L) i)

theorem spectralMomentsPackage_of_leaves
    (adj : SmAdjointStatement) (shift : SmShiftSquaresStatement)
    (chord : SmUnitWaveStatement) (power : SmPowerStatement) (short : SmShortStatement)
    (prod : SmRealProductStatement) (boolProd : SmBoolProductStatement)
    (flip : SmFlipWaveStatement) (axisPhase : SmAxisPhaseStatement)
    (signed : SmSignedMapStatement) (cutoff : SmCutoffStatement)
    (swap : SmMeanSwapStatement) (axisMean : SmAxisMeanStatement)
    (pairMap : SmPairMapStatement) (pairEval : SmPairEvalStatement)
    (atom : SmAtomStatement) (integrate : SmIntegrateStatement)
    (mask : SmMaskStatement) (spatialMean : SmSpatialMeanStatement)
    (energyMean : SmEnergyMeanStatement) (mass : SmSpinMassStatement)
    (lowMode : SmLowModeStatement) (compl : SmComplementStatement)
    (avgLe : SmAverageLeStatement) (cov : SmCovarianceStatement)
    (actMat : SmActStatement) (changeFT : SmFTChangeStatement) :
    SpectralMomentsPackageStatement := by
  have reindex := smReindex_of_signed signed cutoff
  have cost := smSignCost_of_phases power short prod boolProd flip axisPhase
  have axes := smAxes_of_reindex reindex axisPhase
  have angular := smAngular_of_axes axisPhase swap axisMean reindex axes cost
  have hk := smK_of_act actMat
  have origin := smOrigin_of_shift cov (smShift_of_act actMat hk)
  have den := smDensity_of_signed cov hk signed changeFT
  have moments := smMoments_of_deterministic (smDeterministic_of_mask mask chord)
    spatialMean energyMean
  have lowCost := smLow_of_complement mass lowMode compl chord avgLe energyMean
  exact smPackage_of_volume (smLaw_of_atoms pairMap pairEval atom integrate)
    (smVolume_of_moments moments origin den angular lowCost (smRow_of_adjoint adj shift))

end Parisi
