module
public import Parisi.CorrelationAlgebra.Statements.Bounds

namespace Parisi.CorrelationAlgebra.Proofs

open MeasureTheory

private lemma sign_abs_one (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

private lemma sign_sq_one (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

private lemma measurable_signCoord (V : Type) (x : V) :
    Measurable (fun s : Spin V => sign (s x)) :=
  (show Measurable sign from Measurable.of_discrete).comp (measurable_pi_apply x)

private lemma norm_signCoord_le (V : Type) (s : Spin V) (x : V) :
    ‖sign (s x)‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact (sign_abs_one (s x)).le

private lemma memLp_signCoord (V : Type) (G : Law (Spin V)) (x : V) :
    MemLp (fun s : Spin V => sign (s x)) 2 G.toMeasure :=
  MemLp.of_bound (measurable_signCoord V x).aestronglyMeasurable 1
    (ae_of_all _ fun s => norm_signCoord_le V s x)

private lemma integral_sq_signCoord (V : Type) (G : Law (Spin V)) (x : V) :
    ∫ s, (fun s : Spin V => sign (s x)) s ^ 2 ∂G.toMeasure = 1 := by
  have hconst : (fun s : Spin V => sign (s x) ^ 2) = fun _ => (1 : ℝ) :=
    funext fun s => sign_sq_one (s x)
  rw [hconst, integral_const, probReal_univ, one_smul]

public theorem corrAlgSpinVariance : Parisi.corrAlgSpinVarianceStatement := by
  intro V G x X
  have hmem : MemLp X 2 G.toMeasure := memLp_signCoord V G x
  refine ⟨hmem, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hmem]
  congr 1
  exact integral_sq_signCoord V G x

end Parisi.CorrelationAlgebra.Proofs
