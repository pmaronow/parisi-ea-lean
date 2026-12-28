module
public import Parisi.Gaussian.Assembly.Analysis
public import Parisi.Gaussian.Assembly.Transform
public import Parisi.Gaussian.Assembly.Moments
public import Parisi.Gaussian.Assembly.Joint
public import Parisi.Packages.Interface

public section
namespace Parisi

theorem gaussian_of_branches
    (stein : GaussianSteinStatement) (envelope : GaussianEnvelopeStatement)
    (transform : GaussianTransformStatement) (image : GaussianRealImageStatement)
    (mixed : GaussianMixedMomentStatement) (joint : GaussianJointImageStatement) :
    Contracts.GaussianStatement := by
  refine ⟨stein, envelope, transform, ?_, ?_⟩
  · intro I _ a b
    exact ⟨(image I a).2, (mixed I a b).2⟩
  · intro I J K _ _ _ A B h
    exact (joint I J K A B h).2.2

theorem gaussianPackage_of_leaves
    (bound : GaussianGrowthBoundStatement)
    (transfer : GaussianGrowthTransferStatement)
    (adapter : GaussianSteinAdapterStatement)
    (one : GaussianOneTransformStatement)
    (coeff : GaussianSquaredCoefficientsStatement)
    (square : GaussianScalarSquareStatement)
    (polarize : GaussianPolarizeIntegralStatement)
    (lengths : GaussianPolarizeCoefficientsStatement)
    (comp : GaussianLinComposeStatement)
    (rows : GaussianDualRowsStatement) :
    Contracts.GaussianPackageStatement := by
  have product := gaussianProduct_of_finitePi gaussianFinitePi
  have data := gaussianSteinData_of_bounds gaussianAbsExp bound transfer
  have transform := gaussianTransform_of_product product one
  have linear := gaussianLinearTransform_of_transform transform one gaussianVarianceCast coeff
  have image := gaussianRealImage_of_transform gaussianLinMeasurable linear
  have moments := gaussianSquareMoment_of_image image square gaussianSquarePullback gaussianVarianceCast
  have projected := gaussianProjectedLaw_of_image image
    (gaussianVectorMeasurable_of_rows gaussianLinMeasurable)
    comp (gaussianGramVariance_of_compose comp gaussianLinSymmetry)
  exact gaussian_of_branches (gaussianStein_of_data data adapter)
    (gaussianEnvelope_of_product product gaussianAbsExp) transform image
    (gaussianMixedMoment_of_squares moments gaussianLinAdd polarize lengths)
    (gaussianJointImage_of_projections projected (gaussianLawExt_of_dualRows rows))

end Parisi
