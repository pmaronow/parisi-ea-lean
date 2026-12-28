module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open MeasureTheory
open Parisi.Spatial Parisi.ColumnSwap

private lemma measurable_real_singleton {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    Measurable fun μ : ProbabilityMeasure X => μ.toMeasure.real {x} := by
  have h1 : Measurable fun μ : ProbabilityMeasure X => μ.toMeasure {x} :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe
  exact h1.ennreal_toReal

private lemma weight_nonneg_le_one {d : Dim} {L : Side} {n : ℕ}
    (G : Law (Spin (Torus d L))) (a : Slots d L n) :
    0 ≤ Parisi.ColumnSwap.weight G a ∧ Parisi.ColumnSwap.weight G a ≤ 1 := by
  unfold Parisi.ColumnSwap.weight
  exact ⟨Finset.prod_nonneg fun j _ => measureReal_nonneg,
    Finset.prod_le_one₀ (fun j _ => measureReal_nonneg) (fun j _ => measureReal_le_one)⟩

private lemma weight_measurable {d : Dim} {L : Side} {n : ℕ}
    (K : Env d L → Law (Spin (Torus d L))) (hK : Measurable K) (a : Slots d L n) :
    Measurable fun ω => Parisi.ColumnSwap.weight (K ω) a := by
  have hfac : ∀ j : ↥(Finset.range n),
      Measurable fun ω => (K ω).toMeasure.real {a j} :=
    fun j => (measurable_real_singleton (a j)).comp hK
  show Measurable fun ω => ∏ j, (K ω).toMeasure.real {a j}
  exact Finset.measurable_prod _ (fun j _ => hfac j)

public theorem csWeight : Parisi.csWeightStatement := by
  intro d L hprob K hK n a
  refine ⟨fun ω => (weight_nonneg_le_one (K ω) a).1, weight_measurable K hK a, ?_⟩
  refine Integrable.mono' (integrable_const (1 : ℝ)) (weight_measurable K hK a).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg_le_one (K ω) a).1]
  exact (weight_nonneg_le_one (K ω) a).2

end Parisi.ColumnSwap.Proofs
