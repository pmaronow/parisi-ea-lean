module
public import Parisi.RetentionIdentity.Statements.Edges
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace Parisi.RetentionIdentity.Proofs

open MeasureTheory

private lemma abs_sign_mul_sign (s t : Bool) :
    |Parisi.sign s * Parisi.sign t| = 1 := by
  cases s <;> cases t <;> simp [Parisi.sign]

private lemma integrable_sign_mul (V : Type) [Fintype V] [DecidableEq V] (G : Parisi.Law (Parisi.Spin V))
    (i j : V) :
    Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j)) G.toMeasure :=
  Integrable.of_finite

private lemma twoPoint_eq_sum (V : Type) [Fintype V] [DecidableEq V] (G : Parisi.Law (Parisi.Spin V))
    (i j : V) :
    Parisi.twoPoint G i j =
      ∑ σ : Parisi.Spin V, G.toMeasure.real {σ} * (Parisi.sign (σ i) * Parisi.sign (σ j)) := by
  have hint := integrable_sign_mul V G i j
  unfold Parisi.twoPoint
  rw [integral_fintype hint]
  simp only [smul_eq_mul]

private lemma measurable_real_singleton (V : Type) [Fintype V] [DecidableEq V] (σ : Parisi.Spin V) :
    Measurable (fun G : Parisi.Law (Parisi.Spin V) => G.toMeasure.real {σ}) := by
  show Measurable (fun G : Parisi.Law (Parisi.Spin V) => (G.toMeasure {σ}).toReal)
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_singleton σ)).comp measurable_subtype_coe)

private lemma measurable_twoPoint (V : Type) [Fintype V] [DecidableEq V] (i j : V) :
    Measurable (fun G : Parisi.Law (Parisi.Spin V) => Parisi.twoPoint G i j) := by
  have hfun : (fun G : Parisi.Law (Parisi.Spin V) => Parisi.twoPoint G i j) =
      fun G => ∑ σ : Parisi.Spin V,
        G.toMeasure.real {σ} * (Parisi.sign (σ i) * Parisi.sign (σ j)) :=
    funext fun G => twoPoint_eq_sum V G i j
  rw [hfun]
  exact Finset.measurable_sum _ fun σ _ => (measurable_real_singleton V σ).mul_const _

private lemma abs_twoPoint_le_one (V : Type) [Fintype V] [DecidableEq V] (G : Parisi.Law (Parisi.Spin V))
    (i j : V) :
    |Parisi.twoPoint G i j| ≤ 1 := by
  have hbound : ∀ᵐ σ ∂G.toMeasure,
      ‖Parisi.sign (σ i) * Parisi.sign (σ j)‖ ≤ 1 :=
    ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_sign_mul_sign]
  have h := norm_integral_le_of_norm_le_const hbound
  unfold Parisi.twoPoint
  rw [← Real.norm_eq_abs]
  simpa [probReal_univ] using h

public theorem riSignTest : Parisi.riSignTestStatement := by
  unfold Parisi.riSignTestStatement
  intro V _ _ i j
  exact ⟨measurable_twoPoint V i j,
    fun G => ⟨integrable_sign_mul V G i j, abs_twoPoint_le_one V G i j⟩⟩

end Parisi.RetentionIdentity.Proofs
