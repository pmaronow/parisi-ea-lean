module
public import Parisi.NormalRealization.Assembly.Laws
public import Parisi.Packages.Interface

public section
namespace Parisi

theorem nrPackage_of_leaves (regular : nrSqrtRegularStatement) (rows : nrSqrtRowsStatement)
    (psd : nrRectPSDStatement) (canonical : nrCanonicalStatement)
    (action : nrJointActionStatement) : Contracts.NormalRealizationPackageStatement := by
  intro gaussian
  have rect := nrRectangular_of_gram psd rows canonical (nrEqualGram_of_gaussian gaussian)
  have sampler := nrSampler_of_factor (nrFactor_of_sqrt regular rows) action rect
  exact nrNormalRealization_of_sampler sampler rect

end Parisi
