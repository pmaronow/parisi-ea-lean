module
public import Parisi.PinSeries.Statements.Basics

namespace Parisi.PinSeries.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma psTest_singleton_real (x : Spin (Torus d L)) :
    Measurable fun G : Law (Spin (Torus d L)) => G.toMeasure.real {x} := by
  have h1 : Measurable fun G : Law (Spin (Torus d L)) => G.toMeasure {x} :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe
  exact h1.ennreal_toReal

private lemma psTest_tuple_measurable (n : ℕ) (c : (Fin n → Spin (Torus d L)) → ℝ) :
    Measurable fun G : Law (Spin (Torus d L)) =>
      ∑ v : Fin n → Spin (Torus d L), c v * ∏ j, G.toMeasure.real {v j} := by
  refine Finset.measurable_sum Finset.univ fun v _ => ?_
  exact Measurable.const_mul
    (Finset.measurable_prod Finset.univ fun j _ => psTest_singleton_real (v j)) (c v)

private lemma psTest_factor (n : ℕ) (U : Parisi.Spatial.Test d L)
    (hU : Parisi.Spatial.First n U) (σ : Parisi.Spatial.Config d L) :
    U σ = U (fill n fun i : Fin n => σ i.val) :=
  hU σ _ fun i hi => by simp [fill, hi]

private lemma psTest_measurable (n : ℕ) (U : Parisi.Spatial.Test d L)
    (hU : Parisi.Spatial.First n U) : Measurable U := by
  have hres : Measurable fun σ : Parisi.Spatial.Config d L => fun i : Fin n => σ i.val :=
    Measurable.of_eval fun i : Fin n => measurable_pi_apply (i : ℕ)
  have hf : Measurable fun s : Fin n → Spin (Torus d L) => U (fill n s) :=
    measurable_of_countable _
  convert hf.comp hres using 1
  funext σ
  exact psTest_factor n U hU σ

private lemma psTest_bound (n : ℕ) (U : Parisi.Spatial.Test d L)
    (hU : Parisi.Spatial.First n U) (σ : Parisi.Spatial.Config d L) :
    |U σ| ≤ ∑ s : Fin n → Spin (Torus d L), |U (fill n s)| := by
  rw [psTest_factor n U hU σ]
  exact Finset.single_le_sum (f := fun s : Fin n → Spin (Torus d L) => |U (fill n s)|)
    (fun s _ => abs_nonneg _) (Finset.mem_univ _)

public theorem PsTestLaw : Parisi.PsTestLawStatement := by
  intro hT d L n U hU
  have hUm : Measurable U := psTest_measurable n U hU
  refine ⟨hUm, ⟨∑ s : Fin n → Spin (Torus d L), |U (fill n s)|,
    Finset.sum_nonneg fun s _ => abs_nonneg _, fun σ => psTest_bound n U hU σ⟩, ?_, ?_⟩
  · intro G
    refine Integrable.mono' (integrable_const (∑ s : Fin n → Spin (Torus d L), |U (fill n s)|))
      hUm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs]
    exact psTest_bound n U hU σ
  · have hEq : (fun G : Law (Spin (Torus d L)) => psEval G U) =
        fun G : Law (Spin (Torus d L)) =>
          ∑ v : Fin n → Spin (Torus d L), U (fill n v) * ∏ j, G.toMeasure.real {v j} :=
      funext fun G => hT d L n U hU G
    rw [hEq]
    exact psTest_tuple_measurable n (fun v => U (fill n v))

end Parisi.PinSeries.Proofs
