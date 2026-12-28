module
public import Parisi.Regression.Statements.Sampling

namespace Parisi.Regression.Proofs

open MeasureTheory

private def featSplit (V : Type) (z : Parisi.Features V → ℝ) :
    (V → ℝ) × (Parisi.Edge V → ℝ) :=
  (fun i => z (Sum.inl i), fun e => z (Sum.inr e))

private def glue (V : Type) (p : (V → ℝ) × (V → ℝ)) : V ⊕ V → ℝ :=
  Sum.elim p.1 p.2

private def halves (V : Type) (z : V ⊕ V → ℝ) : (V → ℝ) × (V → ℝ) :=
  (fun i => z (Sum.inl i), fun i => z (Sum.inr i))

private lemma measurable_featSplit (V : Type) : Measurable (featSplit V) := by
  unfold featSplit
  exact (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)).prodMk
    (Measurable.of_eval fun e => measurable_pi_apply (Sum.inr e))

private lemma measurable_glue (V : Type) : Measurable (glue V) := by
  refine Measurable.of_eval (fun x => ?_)
  rcases x with i | i
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

private lemma glue_halves (V : Type) : glue V ∘ halves V = id := by
  funext z x
  rcases x with i | i <;> rfl

private lemma map_swap_featSplit (V : Type) (hE : Parisi.regSplit V (Parisi.Edge V)) :
    Measure.map (Prod.swap ∘ featSplit V) (Parisi.iid (Parisi.Features V)).toMeasure =
      (Parisi.iid (Parisi.Edge V)).toMeasure.prod (Parisi.iid V).toMeasure := by
  have h : MeasurePreserving (featSplit V) (Parisi.iid (Parisi.Features V)).toMeasure
      ((Parisi.iid V).toMeasure.prod (Parisi.iid (Parisi.Edge V)).toMeasure) := hE
  rw [← Measure.map_map measurable_swap (measurable_featSplit V), h.map_eq, Measure.prod_swap]

private lemma map_glue (V : Type) (hVV : Parisi.regSplit V V) :
    Measure.map (glue V) ((Parisi.iid V).toMeasure.prod (Parisi.iid V).toMeasure) =
      (Parisi.iid (V ⊕ V)).toMeasure := by
  have h : MeasurePreserving (halves V) (Parisi.iid (V ⊕ V)).toMeasure
      ((Parisi.iid V).toMeasure.prod (Parisi.iid V).toMeasure) := hVV
  rw [← h.map_eq, Measure.map_map (measurable_glue V) h.measurable, glue_halves V, Measure.map_id]

private lemma regEnv_law (V : Type) (hE : Parisi.regSplit V (Parisi.Edge V))
    (hVV : Parisi.regSplit V V)
    (f : (V ⊕ V → ℝ) → (V → ℝ) × (V → ℝ)) (hf : Measurable f) :
    (Parisi.regBase V).map (Parisi.regEnv f) =
      (Parisi.iid (Parisi.Edge V)).toMeasure.prod ((Parisi.iid (V ⊕ V)).toMeasure.map f) := by
  have hA : Measurable (Prod.map (Prod.swap ∘ featSplit V) (id : (V → ℝ) → (V → ℝ))) :=
    (measurable_swap.comp (measurable_featSplit V)).prodMap measurable_id
  have hQ : Measurable (Prod.map (id : (Parisi.Edge V → ℝ) → (Parisi.Edge V → ℝ))
      (f ∘ glue V)) :=
    measurable_id.prodMap (hf.comp (measurable_glue V))
  have hPA := measurePreserving_prodAssoc (Parisi.iid (Parisi.Edge V)).toMeasure
    (Parisi.iid V).toMeasure (Parisi.iid V).toMeasure
  have hP := hPA.measurable

  have L1 : (Parisi.regBase V).map (Prod.map (Prod.swap ∘ featSplit V) id) =
      ((Parisi.iid (Parisi.Edge V)).toMeasure.prod (Parisi.iid V).toMeasure).prod
        (Parisi.iid V).toMeasure := by
    have h := Measure.map_prod_map (Parisi.iid (Parisi.Features V)).toMeasure
      (Parisi.iid V).toMeasure (measurable_swap.comp (measurable_featSplit V)) measurable_id
    rw [Measure.map_id, map_swap_featSplit V hE] at h
    exact h.symm

  have hg : Measure.map (f ∘ glue V) ((Parisi.iid V).toMeasure.prod (Parisi.iid V).toMeasure) =
      (Parisi.iid (V ⊕ V)).toMeasure.map f := by
    rw [← Measure.map_map hf (measurable_glue V), map_glue V hVV]
  have L3 : Measure.map (Prod.map id (f ∘ glue V))
      ((Parisi.iid (Parisi.Edge V)).toMeasure.prod
        ((Parisi.iid V).toMeasure.prod (Parisi.iid V).toMeasure)) =
      (Parisi.iid (Parisi.Edge V)).toMeasure.prod ((Parisi.iid (V ⊕ V)).toMeasure.map f) := by
    have h := Measure.map_prod_map (Parisi.iid (Parisi.Edge V)).toMeasure
      ((Parisi.iid V).toMeasure.prod (Parisi.iid V).toMeasure) (measurable_id (α := Parisi.Edge V → ℝ))
      (hf.comp (measurable_glue V))
    rw [Measure.map_id, hg] at h
    exact h.symm
  have hfun : Parisi.regEnv f = Prod.map id (f ∘ glue V) ∘ MeasurableEquiv.prodAssoc ∘
      Prod.map (Prod.swap ∘ featSplit V) id := by
    funext x
    rfl
  have hmain : (Parisi.regBase V).map (Parisi.regEnv f) =
      ((((Parisi.regBase V).map (Prod.map (Prod.swap ∘ featSplit V) id)).map
        MeasurableEquiv.prodAssoc)).map (Prod.map id (f ∘ glue V)) := by
    rw [hfun, Measure.map_map hP hA, Measure.map_map hQ (hP.comp hA)]
  rw [hmain, L1, hPA.map_eq, L3]

public theorem RegEnvironment : Parisi.RegEnvironmentStatement := by
  intro V _ _ hE hVV f g hf hg hfg
  rw [regEnv_law V hE hVV f hf, regEnv_law V hE hVV g hg]
  have h2 : (Parisi.iid (V ⊕ V)).toMeasure.map f = (Parisi.iid (V ⊕ V)).toMeasure.map g :=
    congrArg ProbabilityMeasure.toMeasure hfg
  rw [h2]

end Parisi.Regression.Proofs
