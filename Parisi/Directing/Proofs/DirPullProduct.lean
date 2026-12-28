module
public import Parisi.Directing.Statements.Fixed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace Parisi.Directing.Proofs

open MeasureTheory

private lemma factor_measurable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    (f : Fin n → C(Parisi.Signed, ℝ)) (u : Fin n → Z → Parisi.Signed)
    (hu : ∀ j, Measurable (u j)) (j : Fin n) :
    Measurable (fun z => f j (u j z)) :=
  (f j).continuous.measurable.comp (hu j)

private lemma pull_measurable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    (f : Fin n → C(Parisi.Signed, ℝ)) (u : Fin n → Z → Parisi.Signed)
    (hu : ∀ j, Measurable (u j)) :
    Measurable (fun z => ∏ j, f j (u j z)) :=
  Finset.measurable_prod Finset.univ fun j _ => factor_measurable f u hu j

private lemma pull_bound {Z : Type} {n : ℕ}
    (f : Fin n → C(Parisi.Signed, ℝ)) (u : Fin n → Z → Parisi.Signed) (z : Z) :
    ‖∏ j, f j (u j z)‖ ≤ ∏ j, ‖f j‖ := by
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
    fun j _ => ContinuousMap.norm_coe_le_norm (f j) (u j z)

public theorem DirPullProduct : Parisi.DirPullProductStatement := by
  intro Z _ n f u hu
  refine ⟨pull_measurable f u hu, ?_⟩
  intro μ _
  refine ⟨(pull_measurable f u hu).aestronglyMeasurable, ?_⟩
  exact HasFiniteIntegral.of_bounded (C := ∏ j, ‖f j‖)
    (ae_of_all μ fun z => pull_bound f u z)

end Parisi.Directing.Proofs
