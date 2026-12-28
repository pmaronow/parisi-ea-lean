module
public import Parisi.AuxKernel.Statements.Transport
public import Parisi.AuxKernel.Statements.Adapters
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

def AKToolsStatement : Prop :=
  AKSiteFieldStatement ∧ AKFieldCovStatement ∧ AKLeafAverageStatement ∧
  AKFixedGoodStatement ∧ AKMarginalStatement ∧ AKCutLawStatement ∧ AKCutSpinStatement ∧
  AKScaleDerivStatement ∧ AKExtraMomentsStatement ∧ AKZGoodStatement ∧
  AKRealMomentsStatement ∧ AKReferenceLawStatement ∧ AKPinMomentsStatement

def AKResultsStatement : Prop :=
  PoissonWeightsStatement → GaussianStatement → SpinKernelStatement → ReplicasStatement →
    TorusProfileStatement → GeometryStatement → AuxKernelStatement ∧ AKToolsStatement

end Parisi
