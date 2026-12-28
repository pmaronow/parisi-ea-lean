module
public import Parisi.Replicas.Assembly.Sampling
public import Parisi.Replicas.Assembly.Observables
public import Parisi.Replicas.Assembly.Cylinders
public import Parisi.Replicas.Assembly.Continuity
public import Parisi.Replicas.Assembly.Mixture
public import Parisi.Replicas.Assembly.Powers
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem replicas_of_components (sample : RepSamplingStatement)
    (obs : RepObservablesStatement) (fin : RepFiniteSpinStatement)
    (mix : RepMixtureStatement) : ReplicasStatement := by
  obtain ⟨ker, law, factor⟩ := sample
  obtain ⟨win, val, _, gram⟩ := obs
  obtain ⟨cond, joint⟩ := mix
  refine ⟨?_, ?_, fin, ?_, ?_, ?_⟩
  · intro X _
    exact ⟨ker X, fun G n e he => (law X G n e he).map_eq⟩
  · intro X _ G n m e r hd F H hf hh
    exact (factor X G n m e r hd F H hf hh).2
  · intro V _ A
    exact ⟨win V A, (cond V A).1, (cond V A).2, val V A⟩
  · intro V _ k A P
    obtain ⟨hp, test⟩ := joint V k A P
    exact ⟨hp, fun f => ⟨(test f).1, (test f).2.2.2.2⟩⟩
  · intro V _ w _
    exact gram V w

theorem replicasPackage_of_leaves
    (ker : RepKernelStatement) (box : RepSpliceBoxStatement) (mass : RepSpliceMassStatement)
    (sep : RepSeparateStatement) (factor : RepFactorStatement)
    (bound : RepWindowBoundStatement) (win : RepWindowContinuousStatement)
    (expand : RepGramExpandStatement) (sq : RepGramSquareStatement)
    (sites : RepSitesStatement) (law : RepSitesLawStatement) (atom : RepAtomStatement)
    (test : RepCylinderTestStatement) (closed : RepBadClosedStatement)
    (cut : RepCutoffStatement) (pad : RepPadStatement) (err : RepMeanBoundStatement)
    (bindInt : RepBindStatement) (read : RepReadStatement) (power : RepPowerStatement) :
    ReplicasPackageStatement := by
  have sample := repSampling_of_parts ker box mass sep factor
  have obs := repObservables_of_parts bound win expand sq
  have hpre := repPrefix_of_power power (repPrefixIntegral_of_sample sample.2.1)
  have fin := repFiniteSpin_of_parts sites law atom test sample.2.1 hpre
  have cont := repContinuous_of_parts closed cut pad err hpre
  have mix := repMixture_of_parts sample.1 cont obs.1 bindInt read
  exact replicas_of_components sample obs fin mix

end Parisi
