module
public import Parisi.Heat.Statements.Scalar
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Parisi.Heat.Proofs

open MeasureTheory Set Filter Topology

private theorem ampDiff_hasDerivAt (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (z x : ℝ) :
    HasDerivAt (fun u : ℝ => g (u * z)) (z * deriv g (x * z)) x := by
  have hd : HasDerivAt g (deriv g (x * z)) (x * z) :=
    ((hg.differentiable (by norm_num)) (x * z)).hasDerivAt
  have hl : HasDerivAt (fun u : ℝ => u * z) z x :=
    ((hasDerivAt_id' (x := x)).mul_const z).congr_deriv (one_mul z)
  have h := hd.comp x hl
  exact h.congr_deriv (mul_comm _ _)

public theorem AmpDifferentiate : Parisi.Heat.AmpDifferentiateStatement := by
  unfold Parisi.Heat.AmpDifferentiateStatement
  intro g hg hdom t ht
  obtain ⟨B, hB, hbnd⟩ := hdom (|t| + 1) (by positivity)
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hcont : ∀ x : ℝ, Continuous (fun z : ℝ => z * deriv g (x * z)) := by
    intro x
    fun_prop
  have hint : Integrable (fun z : ℝ => z * deriv g (t * z)) Parisi.standard :=
    hB.mono' (hcont t).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact hbnd t (by linarith) z)
  refine ⟨hint, ?_⟩
  have hS : Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : ∀ x ∈ Ioo (t - 1) (t + 1), |x| ≤ |t| + 1 := by
    intro x hx
    exact abs_le.mpr ⟨by linarith [hx.1, neg_abs_le t], by linarith [hx.2, le_abs_self t]⟩
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Parisi.standard)
    (F := fun u z => g (u * z)) (F' := fun u z => z * deriv g (u * z))
    (x₀ := t) (s := Ioo (t - 1) (t + 1)) (bound := B) hS
    (Filter.Eventually.of_forall fun u =>
      (show Continuous (fun z : ℝ => g (u * z)) by fun_prop).aestronglyMeasurable)
    ht (hcont t).aestronglyMeasurable
    (ae_of_all _ fun z u hu => by
      rw [Real.norm_eq_abs]
      exact hbnd u (hsub u hu) z)
    hB
    (ae_of_all _ fun z u _ => ampDiff_hasDerivAt g hg z u)
  exact hmain.2

end Parisi.Heat.Proofs
