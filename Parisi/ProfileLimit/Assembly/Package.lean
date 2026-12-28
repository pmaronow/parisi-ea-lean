module
public import Parisi.ProfileLimit.Assembly.Concentration
public import Parisi.ProfileLimit.Assembly.Arrays
public import Parisi.ProfileLimit.Assembly.Sampling
public import Parisi.ProfileLimit.Assembly.Translation
public import Parisi.ProfileLimit.Assembly.Uniform
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem plimProfileLimit_of_arrays (ht : Targets.torus_neighborhoodStatement)
    (hi : plimIncrementStatement) (ha : plimArrayStatement) : ProfileLimitStatement :=
  ⟨ht, fun p C D hD => ⟨hi p C D hD, ha p C D hD⟩⟩

theorem profileLimitPackage_of_leaves
    (traceLimit : plimTraceLimitStatement)
    (functionalIntegrable : plimFunctionalIntegrableStatement)
    (minAeq : plimMinAeqStatement)
    (blockTest : plimBlockTestStatement)
    (pairPoint : plimPairPointStatement)
    (liftMeasurable : plimLiftMeasurableStatement)
    (replicaMap : plimReplicaMapStatement)
    (sampleIntegrable : plimSampleIntegrableStatement)
    (changeAverage : plimChangeAverageStatement)
    (enclosure : plimEnclosureStatement)
    (shiftWeighted : plimShiftWeightedStatement)
    (meanConst : plimMeanConstStatement)
    (cardLimit : plimCardLimitStatement)
    (thinLimit : plimThinLimitStatement)
    (zeroBlock : plimZeroBlockStatement)
    (selection : plimDependentSelectionStatement) :
    ProfileLimitPackageStatement := by
  intro torus geom reps weak uniform profile typical lower perms stability nearFull minimum
  have hi := plimIncrement_of_restoration stability nearFull
  have hu := plimMixtureUpper_of_trace hi lower perms traceLimit
  have hc := plimConcentration_of_minimum hu weak minimum functionalIntegrable minAeq
  have he := plimEmpirical_of_extraction plimRestriction_of_tendsto typical hc pairPoint
  have ha := plimArray_of_empirical he (plimLawTest_of_block blockTest)
  have hs := plimSample_of_replicaMap reps weak liftMeasurable replicaMap sampleIntegrable changeAverage
  have hw := plimShiftWindow_of_weighted geom torus shiftWeighted
  have hcenter := plimCenter_of_shift torus blockTest hs hw
  have hf := plimFullWindow_of_profile torus profile blockTest enclosure
  have hd := plimDomination_of_center hcenter hf enclosure meanConst
  have hr := plimRegularTori_of_statistics geom (plimStatistics_of_rows torus meanConst)
    cardLimit thinLimit
  have hn := plimSelectedNat_of_domination torus hr ha hd
  have ht := plimNeighborhood_of_selections uniform selection (plimSelected_of_nat hn zeroBlock)
  exact plimProfileLimit_of_arrays ht hi ha

end Parisi
