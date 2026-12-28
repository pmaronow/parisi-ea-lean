module
public import Parisi.CascadeMarking.Assembly.Moments
public import Parisi.CascadeMarking.Assembly.Prefix
public import Parisi.CascadeMarking.Assembly.Coordinates
public import Parisi.CascadeMarking.Assembly.Ratio
public import Parisi.CascadeMarking.Assembly.Evaluation
public import Parisi.Packages.Interface

public section
namespace Parisi.CascadeMarking

theorem package_of_leaves
    (path : PathLawStatement) (env : EnvelopeStatement) (sections : MassSectionStatement)
    (tonelli : TonelliStatement) (recip : InverseStatement)
    (fill : SweepStatement) (cost : ReadCostStatement) (read : ReadRecStatement)
    (means : MeanBoundStatement)
    (slots : SlotStatement) (edge : EdgeStatement) (coordinate : CoordinateStatement)
    (adapt : JoinAdapterStatement) (roll : TerminalSweepStatement)
    (factor : FactorStatement) (kernelMean : KernelMeanStatement) (evaluate : NoiseLogStatement)
    (packing : PackingStatement) (transfer : ChangeLawStatement) :
    Parisi.Contracts.CascadeMarkingPackageStatement := by
  intro pw _replicas
  have moments := moments_of_singleSign (singleSign_of_sections path env sections tonelli) recip
  have transition := transition_of_prefix (prefix_of_step (step_of_mean means cost)) read fill
  have join := join_of_slots slots coordinate adapt
  have terminal := terminal_of_sweep (readLeaf_of_edge edge) roll fill
  have identify := ratio_of_factor factor leafKernel_of_transport kernelMean terminal
  have extended := extendedLog_of_ratio packing transition join project_of_measurable
    identify evaluate transfer
  exact marking_of_moments moments (log_of_extended extended emptyLog) pw

end Parisi.CascadeMarking
