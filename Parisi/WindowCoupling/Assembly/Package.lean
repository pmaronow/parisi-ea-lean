module
public import Parisi.Packages.Interface
public import Parisi.WindowCoupling.Assembly.Radius
public import Parisi.WindowCoupling.Assembly.Labels
public import Parisi.WindowCoupling.Assembly.Cutoff

public section
namespace Parisi
open Contracts Main

theorem windowCouplingPackage_of_radius_base_labels (hc : WCCommonRadiusStatement)
    (hb : WCBaseLimitStatement) (hl : WCAllLabelsLimitStatement) :
    WindowCouplingPackageStatement := by
  intro hw hs hg hr p Λ hm k hk L A hA
  obtain ⟨b, hbpos, hdiam⟩ := hA.2
  obtain ⟨x, _, hx⟩ := hc hs hg hk L A b hbpos hdiam
  exact ⟨x, hl hr p L A x (hb hw hr p Λ hm L A x b hbpos hA.1 hx)⟩

theorem windowCouplingPackage_of_leaves
    (hw : WCSupportWitnessStatement) (ht : WCTwoStepsStatement)
    (hb : WCPairBoundStatement) (ha : WCAverageIntegrableStatement)
    (hp : WCPairProjectionStatement) (hd : WCWindowDiagonalStatement)
    (hm : WCMomentStatement) (hs : WCReciprocalStatement) : WindowCouplingPackageStatement := by
  have radius := wcCommonRadius_of_radiusAt (wcRadiusAt_of_witness_steps hw ht)
  have pairLaw := wcPairLaw_of_bound_integrable_projection hb ha hp
  have labels := wcLabels_of_pairLaw_diagonal pairLaw hd
  have mixedControl := wcMixedControl_of_pairLaw pairLaw
  have cutoff := wcUniformCutoff_of_moment_reciprocal_mixed_labels hm hs mixedControl labels
  exact windowCouplingPackage_of_radius_base_labels radius (wcBaseLimit_of_uniformCutoff cutoff)
    (wcAllLabelsLimit_of_labels labels)

end Parisi
