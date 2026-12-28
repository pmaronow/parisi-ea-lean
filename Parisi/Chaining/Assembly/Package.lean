module
public import Parisi.Chaining.Assembly.Gaussian
public import Parisi.Chaining.Assembly.Image
public import Parisi.Chaining.Assembly.Bounds
public import Parisi.Chaining.Assembly.Atlas
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem chainingPackage_of_leaves
    (scalar : ChainingScalarStatement) (increment : ChainingIncrementStatement)
    (joint : ChainingJointStatement) (image : ChainingImageStatement)
    (restrictMax : ChainingRestrictionStatement) (tail : ChainingTailStatement)
    (supIntegrable : ChainingSupIntegrableStatement) (supMean : ChainingSupMeanStatement)
    (upper : ChainingUpperStatement) (majorizing : ChainingMajorizingStatement) :
    ChainingPackageStatement := by
  have canonical := chainingCanonical_of_moments scalar increment
  have gauss := chainingGaussian_of_scalar_joint_canonical scalar joint canonical
  have supremum := chainingSup_of_integrable_mean supIntegrable supMean
  have width := chainingWidth_of_gaussian_sup_majorizing gauss supremum majorizing
  have compare := chainingComparison_of_width_upper_sup_real width upper supremum chainingReal_of_bounds
  intro hG
  exact chainingLift_of_image_restriction_tail image restrictMax tail (compare hG)

end Parisi
