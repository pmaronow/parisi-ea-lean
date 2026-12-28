module
public import Parisi.OddExpansion.Statements.Finite

namespace Parisi.OddExpansion.Proofs

open MeasureTheory

private lemma measurable_real_singleton {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] (G : Ω → Parisi.Law X) (hG : Measurable G) (x : X) :
    Measurable (fun ω => (G ω).toMeasure.real {x}) := by
  have h1 : Measurable (fun ω => (G ω).toMeasure) := measurable_subtype_coe.comp hG
  have h2 : Measurable (fun ω => (G ω).toMeasure {x}) :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp h1
  show Measurable (fun ω => ((G ω).toMeasure {x}).toReal)
  exact h2.ennreal_toReal

private lemma ambient_isFinite (d : Parisi.Dim) (L : Parisi.Side) :
    IsFiniteMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem oeWeightIntegral : Parisi.oeWeightIntegralStatement := by
  unfold Parisi.oeWeightIntegralStatement
  intro d L n G hG u
  have hfac : ∀ a : ↥(Finset.range n),
      Measurable (fun ω => (G ω).toMeasure.real {u a}) :=
    fun a => measurable_real_singleton G hG (u a)
  have hmeas : Measurable (fun ω => Parisi.oeWeight (G ω) u) := by
    unfold Parisi.oeWeight
    exact Finset.measurable_fun_prod Finset.univ (fun a _ => hfac a)
  have hnn : ∀ ω, 0 ≤ Parisi.oeWeight (G ω) u := by
    intro ω
    unfold Parisi.oeWeight
    exact Finset.prod_nonneg (fun a _ => measureReal_nonneg)
  have hle : ∀ ω, Parisi.oeWeight (G ω) u ≤ 1 := by
    intro ω
    unfold Parisi.oeWeight
    exact Finset.prod_le_one₀ (fun a _ => measureReal_nonneg) (fun a _ => measureReal_le_one)
  have hfin : IsFiniteMeasure (Parisi.Spatial.ambient d L) := ambient_isFinite d L
  refine ⟨hnn, hmeas, ?_⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (hnn ω)]
  exact hle ω

end Parisi.OddExpansion.Proofs
