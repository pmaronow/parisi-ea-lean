module

public import Parisi.Maxima.Assembly.Transport
public import Parisi.Maxima.Assembly.Comparison
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem maximaPackage_of_comparison (hcomparison : MaximaComparisonStatement) :
    MaximaPackageStatement := by
  intro hchain hconc hG _
  obtain ⟨C, hC, hbound⟩ := hcomparison hchain hconc hG
  refine ⟨C, hC, ?_⟩
  intro I J T _ _ _ _ P F h hP hF hinc
  obtain ⟨hi, _, hle⟩ := hbound I J T P F h hP hF hinc
  exact ⟨hi, hle⟩

theorem maximaPackage_of_leaves
    (hcont : MaximaLipContinuousStatement) (hproj : MaximaProjectionStatement)
    (hmax : MaximaFiniteMaxStatement) (hlin : MaximaGaussianLinearStatement)
    (hdiff : MaximaDifferenceStatement) (hevents : MaximaPushEventsStatement)
    (hpos : MaximaPositiveLipStatement) : MaximaPackageStatement :=
  maximaPackage_of_comparison (maximaComparison_of_centeredLaw
    (maximaCenteredLaw_of_transport (maximaTransport_of_projections hcont hproj hmax)
      (maximaIncrements_of_events hdiff hevents hpos))
    (maximaWidth_of_linear hlin hmax))

end Parisi
