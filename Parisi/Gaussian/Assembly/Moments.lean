module
public import Parisi.Gaussian.Statements.Transform
public import Parisi.Gaussian.Statements.Moments

public section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

theorem gaussianSquarePullback : GaussianSquarePullbackStatement := by
  intro Ω _ μ X ν hX he hi
  subst ν
  exact ⟨hi.comp_measurable hX,
    (integral_map hX.aemeasurable hi.aestronglyMeasurable).symm⟩

theorem gaussianSquareMoment_of_image (hm : GaussianRealImageStatement)
    (hs : GaussianScalarSquareStatement) (hp : GaussianSquarePullbackStatement)
    (hv : GaussianVarianceCastStatement) : GaussianSquareMomentStatement := by
  intro I _ a
  obtain ⟨hx, hmap⟩ := hm I a
  obtain ⟨hi, he⟩ := hs (sqNorm a).toNNReal
  obtain ⟨hz, hz'⟩ := hp _ _ _ _ hx hmap hi
  exact ⟨hz, hz'.trans (he.trans (hv I a))⟩

theorem gaussianLinAdd : GaussianLinAddStatement := by
  intro I _ a b
  funext z
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem gaussianMixedMoment_of_squares (hs : GaussianSquareMomentStatement)
    (ha : GaussianLinAddStatement) (hp : GaussianPolarizeIntegralStatement)
    (hc : GaussianPolarizeCoefficientsStatement) : GaussianMixedMomentStatement := by
  intro I _ a b
  obtain ⟨h₁, e₁⟩ := hs I a
  obtain ⟨h₂, e₂⟩ := hs I b
  have h := hs I (a + b)
  rw [ha I a b] at h
  obtain ⟨hi, he⟩ := hp _ _ (lin a) (lin b) h₁ h₂ h.1
  refine ⟨hi, he.trans ?_⟩
  rw [h.2, e₁, e₂, hc I a b]

end Parisi
