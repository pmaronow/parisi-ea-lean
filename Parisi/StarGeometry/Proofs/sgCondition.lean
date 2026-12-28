module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory

private theorem measurableSet_pinEvent_aux {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) : MeasurableSet (Parisi.pinEvent B) := by
  have h : Parisi.pinEvent B = ⋂ x ∈ B, (fun σ : Parisi.Spin V => σ x) ⁻¹' {true} := by
    ext σ
    simp [Parisi.pinEvent]
  rw [h]
  exact Finset.measurableSet_biInter B fun x _ =>
    (measurable_pi_apply x) (measurableSet_singleton true)

private theorem pinned_eq_cond_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : Parisi.Law (Parisi.Spin V)) (B : Finset V)
    (h : G.toMeasure (Parisi.pinEvent B) ≠ 0) :
    Parisi.pinned G B = (⟨ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent B),
      ProbabilityTheory.cond_isProbabilityMeasure h⟩ : Parisi.Law (Parisi.Spin V)) := by
  simp only [Parisi.pinned, h, reduceDIte]
  rfl

private theorem condition_aux {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (K : Parisi.SpinKernel V Ω) (B : Finset V) (hK : Measurable K.realized)
    (hne : ∀ ω, (K.realized ω).toMeasure (Parisi.pinEvent B) ≠ 0) :
    Measurable (K.conditionPlus B) ∧
      ∀ ω, (K.conditionPlus B ω).toMeasure (Parisi.pinEvent B) = 1 := by
  have hS : MeasurableSet (Parisi.pinEvent B) := measurableSet_pinEvent_aux B

  have hev : ∀ T : Set (Parisi.Spin V), MeasurableSet T →
      Measurable fun ω => (K.realized ω).toMeasure T := fun T hT =>
    (Measure.measurable_coe hT).comp (measurable_subtype_coe.comp hK)

  have hcond : Measurable fun ω =>
      ProbabilityTheory.cond (K.realized ω).toMeasure (Parisi.pinEvent B) := by
    refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
    show Measurable fun ω =>
      ProbabilityTheory.cond (K.realized ω).toMeasure (Parisi.pinEvent B) T
    have key : (fun ω => ProbabilityTheory.cond (K.realized ω).toMeasure
        (Parisi.pinEvent B) T)
        = fun ω => ((K.realized ω).toMeasure (Parisi.pinEvent B))⁻¹ *
            (K.realized ω).toMeasure (Parisi.pinEvent B ∩ T) :=
      funext fun ω => ProbabilityTheory.cond_apply hS _ T
    rw [key]
    exact (hev _ hS).inv.mul (hev _ (hS.inter hT))

  have hprob : Measurable fun ω =>
      (⟨ProbabilityTheory.cond (K.realized ω).toMeasure (Parisi.pinEvent B),
        ProbabilityTheory.cond_isProbabilityMeasure (hne ω)⟩ : Parisi.Law (Parisi.Spin V)) :=
    Measurable.subtype_mk hcond
  have hfun : K.conditionPlus B = fun ω =>
      (⟨ProbabilityTheory.cond (K.realized ω).toMeasure (Parisi.pinEvent B),
        ProbabilityTheory.cond_isProbabilityMeasure (hne ω)⟩ : Parisi.Law (Parisi.Spin V)) :=
    funext fun ω => pinned_eq_cond_aux (K.realized ω) B (hne ω)
  refine ⟨?_, fun ω => ?_⟩
  · rw [hfun]
    exact hprob
  · have h1 := congrFun hfun ω
    rw [h1]
    exact ProbabilityTheory.cond_apply_self (hne ω) (measure_ne_top _ _)

public theorem sgCondition : Parisi.sgConditionStatement := by
  intro V Ω _ _ _ K B hK hne
  exact condition_aux K B hK hne

end Parisi.StarGeometry.Proofs
