module
public import Parisi.Chaining.Statements.Gaussian
import Parisi.Vendor.Atlas.MathlibExt.Probability.GenericChainingGaussian

public section
namespace Parisi
open MeasureTheory Contracts Local MathlibExt.Probability.GenericChaining

theorem chainingCanonical_of_moments (scalar : ChainingScalarStatement)
    (increment : ChainingIncrementStatement) : ChainingCanonicalStatement := by
  intro hG J I _ _ a hd
  have hinc := fun i j => increment hG J (a i) (a j) (scalar hG J (a i - a j)).2.1
  refine edist_eq_canonicalDist (iid J).toMeasure (fun i => lin (a i))
    (fun i j => (hinc i j).1) ?_
  intro i j
  rw [(hinc i j).2, ← hd i j, Real.sqrt_sq dist_nonneg]

theorem chainingGaussian_of_scalar_joint_canonical (scalar : ChainingScalarStatement)
    (joint : ChainingJointStatement) (canonical : ChainingCanonicalStatement) :
    ChainingGaussianStatement := by
  intro hG J I _ _ _ a hd
  have hm := fun i => (scalar hG J (a i)).1
  obtain ⟨hmv, hgv⟩ := joint hG J I a hm
  exact ⟨hm, fun i => (scalar hG J (a i)).2.2.1, fun i => (scalar hG J (a i)).2.2.2,
    hmv, hgv, canonical hG J I a hd⟩

end Parisi
