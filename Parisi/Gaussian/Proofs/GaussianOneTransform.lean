module
public import Parisi.Gaussian.Statements.Transform

namespace Parisi.Gaussian.Proofs

open MeasureTheory ProbabilityTheory

private lemma integrable_cexp_gaussian (v : NNReal) (c : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (c * ↑x)) (gaussianReal 0 v) := by
  have hz : c.re ∈ integrableExpSet id (gaussianReal 0 v) := by
    rw [integrableExpSet_id_gaussianReal]
    exact Set.mem_univ _
  exact integrable_cexp_mul_of_re_mem_integrableExpSet measurable_id.aemeasurable hz

private lemma complexMGF_gaussian (v : NNReal) (c : ℂ) :
    complexMGF id (gaussianReal 0 v) c = Complex.exp (((v : ℝ) : ℂ) * c ^ 2 / 2) := by
  rw [complexMGF_id_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add]

public theorem GaussianOneTransform : Parisi.GaussianOneTransformStatement := by
  intro v c
  exact ⟨integrable_cexp_gaussian v c, complexMGF_gaussian v c⟩

end Parisi.Gaussian.Proofs
