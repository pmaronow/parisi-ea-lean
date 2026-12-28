module
public import Parisi.CorrelationAlgebra.Statements.Expectations

namespace Parisi.CorrelationAlgebra.Proofs

open MeasureTheory

private theorem restrict_measurable (V : Type) (A : Finset V) :
    Measurable (fun s : Parisi.Spin V => fun i : A => s i.val) :=
  Measurable.of_eval (fun (i : A) => measurable_pi_apply i.val)

private theorem cylinder_eq_preimage (V : Type) (A : Finset V) (t : Parisi.Spin A) :
    Parisi.cylinder A t = (fun s : Parisi.Spin V => fun i : A => s i.val) ⁻¹' {t} := by
  ext s
  simp only [Parisi.cylinder, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
    funext_iff]

private theorem indicator_expansion (V : Type) [DecidableEq V] (A : Finset V)
    (f : Parisi.Spin A → ℝ) (s : Parisi.Spin V) :
    f (fun i : A => s i.val) =
      ∑ t : Parisi.Spin A, (Parisi.cylinder A t).indicator (fun _ => f t) s := by
  rw [Finset.sum_eq_single (fun i : A => s i.val)]
  · have hmem : ∀ i : A, s i.val = s i.val := fun _ => rfl
    rw [Set.indicator_of_mem (show s ∈ Parisi.cylinder A (fun i : A => s i.val) from hmem)]
  · intro t _ ht
    apply Set.indicator_of_notMem
    intro hmem
    apply ht
    funext i
    have h' : ∀ i : A, s i.val = t i := hmem
    exact (h' i).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem cylinder_measurableSet (V : Type) (A : Finset V) (t : Parisi.Spin A) :
    MeasurableSet (Parisi.cylinder A t) := by
  rw [cylinder_eq_preimage]
  exact restrict_measurable V A (measurableSet_singleton t)

public theorem corrAlgRestriction : Parisi.corrAlgRestrictionStatement := by
  intro V _ _ A G f
  have hint : ∀ t : Parisi.Spin A,
      Integrable ((Parisi.cylinder A t).indicator (fun _ => f t)) G.toMeasure :=
    fun t => (integrable_const (f t)).indicator (cylinder_measurableSet V A t)
  have hsum : Integrable
      (fun s : Parisi.Spin V => ∑ t : Parisi.Spin A,
        (Parisi.cylinder A t).indicator (fun _ => f t) s) G.toMeasure :=
    integrable_finsetSum _ (fun t _ => hint t)
  have hfun : (fun s : Parisi.Spin V => f (fun i : A => s i.val)) =
      (fun s : Parisi.Spin V => ∑ t : Parisi.Spin A,
        (Parisi.cylinder A t).indicator (fun _ => f t) s) :=
    funext fun s => indicator_expansion V A f s
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hsum
  · calc ∫ s, f (fun i : A => s i.val) ∂G.toMeasure
        = ∫ s, ∑ t : Parisi.Spin A,
            (Parisi.cylinder A t).indicator (fun _ => f t) s ∂G.toMeasure := by
          rw [hfun]
      _ = ∑ t : Parisi.Spin A,
            ∫ s, (Parisi.cylinder A t).indicator (fun _ => f t) s ∂G.toMeasure :=
          integral_finsetSum _ (fun t _ => hint t)
      _ = ∑ t : Parisi.Spin A, Parisi.corrAlgWeight A G t * f t := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [integral_indicator_const _ (cylinder_measurableSet V A t), smul_eq_mul]
          rfl

end Parisi.CorrelationAlgebra.Proofs
