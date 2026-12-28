module
public import Parisi.Profile.Assembly.Arrays
public import Parisi.Profile.Assembly.Traces
public import Parisi.Profile.Assembly.Columns
public import Parisi.Profile.Assembly.Addition
public import Parisi.Profile.Assembly.Kernels
public import Parisi.Profile.Assembly.Blocks
public import Parisi.Profile.Assembly.Bounds
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem profile_of_components (laws : profileSiteLawsStatement)
    (traces : profileTracesStatement) (eval : profileEvaluationStatement)
    (bounds : profileSiteBoundsStatement) (addition : profileAdditionStatement) :
    ProfileStatement := by
  intro p V _ _ _ K C hK hC
  refine ⟨fun i => ?_, traces p V K C hK hC⟩
  obtain ⟨gf, gm, df, dm, test⟩ := laws p V K i C hK (hC i)
  exact ⟨gf, gm, df, dm, test, fun h => (eval p V K i C hK (hC i) h).1,
    bounds p V K i C hK (hC i), addition p V K i hK⟩

theorem profilePackage_of_leaves
    (outside : profileOutsideSumStatement)
    (arrayCont : profileArrayContinuousStatement)
    (entries : profileArrayEntriesStatement)
    (flat : profileFlattenMapStatement)
    (mapped : profileMappedLawStatement)
    (sample : profileSampleIntegralStatement)
    (perm : profileSamplePermStatement)
    (relab : profileArrayPermStatement)
    (supp : profileArraySupportStatement)
    (one : profileOnePairStatement)
    (weightCont : profileWeightedContinuousStatement)
    (expand : profileExpandAverageStatement)
    (inj : profileColumnInjectiveStatement)
    (surj : profileColumnSurjectiveStatement)
    (extSpin : profileExtendBijectiveStatement)
    (sum : profileColumnSumStatement)
    (keep : profileKeepTermsStatement)
    (bond : profileBondTermsStatement)
    (reindex : profileReindexStatement)
    (group : profileGroupLawStatement)
    (scale : profileScaleFieldStatement)
    (cont : profileIncidentContinuousStatement)
    (param : profileParametricMeanStatement)
    (spinSum : profileSpinSumStatement)
    (ratio : profileLogRatioStatement)
    (empty : profileEmptyEnergyStatement)
    (pull : profilePullbackGapStatement)
    (nested : profileNestedIntegralStatement)
    (prod : profileBindProdStatement)
    (swap : profileBindSwapStatement)
    (repImage : profileReplicaImageStatement)
    (finImage : profileFiniteImageStatement)
    (normalMeas : profileNormalMeasStatement)
    (gram : profileCoeffGramStatement)
    (coshImage : profileCoshImageStatement)
    (transfer : profileMixLogStatement)
    (normalCosh : profileNormalCoshStatement)
    (mix : profileMixFiniteStatement)
    (fibers : profileConstantFibersStatement)
    (logMean : profileLogMeanStatement) : ProfilePackageStatement := by
  intro spin rep gaussian normal cavity
  have meas := profileReplicaMeas_of_replicas rep
  have point := profileArrayPointwise_of_entries rep entries
  have arrayMap := profileArrayMap_of_flatten meas arrayCont flat mapped
  have facts := profileLawFacts_of_array meas arrayCont point arrayMap sample perm relab supp
  have laws := profileSiteLaws_of_facts facts outside
  have pair := profilePairAverage_of_fixed (profileFixedPair_of_one rep one)
  have mixed := profileMixedTrace_of_expand meas sample weightCont expand pair
  have quad := profileQuadraticTrace_of_mixed meas sample weightCont expand mixed
  have traces := profileTraces_of_rows mixed quad (profileSecondLaw_of_site laws entries)
  have bij := profileColumnBijective_of_parts inj surj
  have read := profileReadLaw_of_groups bij reindex group scale
  have energy := profileEnergySplit_of_columns bij sum keep bond
  have coshMeas := profileCoshMeas_of_mean spin cont param
  have changeLog := profileLogChange_of_spinSum spin extSpin energy spinSum ratio
  have gap := profileIntegratedGap_of_change spin read (profileDeletedRead_of_read read)
    coshMeas changeLog (profilePressureMass_of_empty spin empty) pull
  have addition := profileAddition_of_gap gap nested
  have switch := profileSwitchOrder_of_bind prod swap
  have leading := profileLeading_of_replicas rep
  have nu := profileNuMeas_of_image spin cont finImage
  have cavRep := profileCavityRep_of_bind spin meas profileBindMap
  have left := profileLeftBind_of_array arrayMap arrayCont cavRep profileBindMap normalMeas
  have blocks := profileGaussianBlocks_of_switch switch profileBindMap left cavRep arrayCont
    normalMeas nu (profilePiMeas_of_leading meas leading) (profileBlockMeas_of_incident cont)
    (profileNormalBlock_of_gram normal outside entries profileIncidentLin gram)
    (profileIidBlock_of_image cont leading repImage)
  have eval := profileEvaluation_of_blocks cavity laws blocks nu coshImage transfer
  have law := profileIncidentLaw_of_gram gaussian cont outside profileIncidentLin gram
  have moment := profileCoshMoment_of_fiber coshMeas
    (profileCoshFiber_of_spin (profileSpinCosh_of_law law normalCosh) mix) fibers
  exact profile_of_components laws traces eval (profileSiteBounds_of_moment eval moment logMean)
    addition

end Parisi
