module
public import Parisi.Guerra.Assembly.Coordinates
public import Parisi.Guerra.Assembly.Pressure
public import Parisi.Guerra.Assembly.Trials
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem guerraPackage_of_leaves
    (hsplit : GuerraSplitNoiseStatement)
    (hscale : GuerraScaleFieldsStatement)
    (hedge : GuerraEdgeEntryStatement)
    (henergy : GuerraEnergyBoundStatement)
    (hspin : GuerraSpinLogBoundStatement)
    (hmeas : GuerraMeasurableLogStatement)
    (hbound : GuerraSectionBoundStatement)
    (heval : GuerraFieldEvalStatement)
    (hmean : GuerraMeanRuleStatement) :
    GuerraPackageStatement := by
  intro hfinite hrec hatomic hgauss hkernel
  have hjoint := guerraJointLaw_of_split_scale hsplit hscale
  have heq := guerraEnergy_of_edgeEntry hedge
  have hcontrol := guerraLogControl_of_energy_bound henergy hspin
  have hsections := guerraSections_of_log_control hcontrol hmeas hbound hgauss
  have htransfer := guerraLogTransfer_of_joint_energy hjoint heq hmeas hkernel
  have hdis := guerraDisintegration_of_sections_transfer hsections htransfer
  have htrial := guerraTrialIntegral_of_eval_mean heval hmean hrec
  have ha := guerraAtomic_of_disintegration_trial hdis htrial hfinite
  exact guerra_of_atomic_continuity ha hrec hatomic

end Parisi
