module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.Cascade

private lemma measurable_toMeasure_prob (Ω : Type) [MeasurableSpace Ω] :
    Measurable (fun P : ProbabilityMeasure Ω => P.toMeasure) :=
  measurable_subtype_coe

private lemma measurable_pair_read (r : ℕ) (i j : ℕ) {β : Type} [MeasurableSpace β]
    (g : Branches r × Branches r → β) :
    Measurable (fun α : ℕ → Branches r => g (α i, α j)) := by
  have hpair : Measurable (fun α : ℕ → Branches r => (α i, α j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (measurable_of_countable g).comp hpair

private lemma measurable_leaf_entry (r : ℕ) (q : Parisi.FiniteRecursion.Grid r) (i j : ℕ) :
    Measurable (fun α : ℕ → Branches r =>
      (if i = j then Parisi.signed 1 else Parisi.signed (depthValue q (α i) (α j)) :
        Parisi.Signed)) :=
  measurable_pair_read r i j
    (fun p => if i = j then Parisi.signed 1 else Parisi.signed (depthValue q p.1 p.2))

private lemma measurable_leafArray_of (r : ℕ) (q : Parisi.FiniteRecursion.Grid r) :
    Measurable (leafArray q) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_leaf_entry r q i j

private lemma measurable_push_replicas (r : ℕ) (q : Parisi.FiniteRecursion.Grid r)
    (hRep : Parisi.Contracts.ReplicasStatement) :
    Measurable (fun w : Parisi.Law (Branches r) =>
      (Parisi.replicas w).toMeasure.map (leafArray q)) := by
  have hrep : Measurable (fun w : Parisi.Law (Branches r) => (Parisi.replicas w).toMeasure) :=
    (measurable_toMeasure_prob (ℕ → Branches r)).comp ((hRep.1 (Branches r)).1)
  exact (Measure.measurable_map (leafArray q) (measurable_leafArray_of r q)).comp hrep

private lemma measurable_draws_of (X : Type) [MeasurableSpace X] (n : ℕ)
    (hRep : Parisi.Contracts.ReplicasStatement) :
    Measurable (Parisi.FiniteRecursion.draws (X := X) n) := by
  have hfun : (Parisi.FiniteRecursion.draws (X := X) n) = fun w : Parisi.Law X =>
      (Parisi.replicas w).toMeasure.map
        (fun σ : ℕ → X => Parisi.sampleAt σ (fun i : Fin n => (i : ℕ))) := by
    funext w
    exact ((hRep.1 X).2 w n (fun i : Fin n => (i : ℕ)) Fin.val_injective).symm
  have hs : Measurable (fun σ : ℕ → X => Parisi.sampleAt σ (fun i : Fin n => (i : ℕ))) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hrep : Measurable (fun w : Parisi.Law X => (Parisi.replicas w).toMeasure) :=
    (measurable_toMeasure_prob (ℕ → X)).comp ((hRep.1 X).1)
  rw [hfun]
  exact (Measure.measurable_map _ hs).comp hrep

public theorem SampleMaps : Parisi.FiniteRecursion.SampleMapsStatement := by
  unfold Parisi.FiniteRecursion.SampleMapsStatement
  intro hRep
  refine ⟨fun X hX n => measurable_draws_of X n hRep, fun r q =>
    ⟨measurable_leafArray_of r q, measurable_push_replicas r q hRep⟩⟩

end Parisi.FiniteRecursion.Proofs
