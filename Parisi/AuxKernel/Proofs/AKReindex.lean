module
public import Parisi.AuxKernel.Statements.Forest
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Cascade

private lemma akTail_flatten (r : ℕ) (m : Fin r → ℝ) :
    (Parisi.akTailLaw m).toMeasure.map
        (fun z : Parisi.AKTail r => fun x : Parisi.AKChildIndex r => z x.1 x.2)
      = Measure.infinitePi
          (fun x : Parisi.AKChildIndex r => (arrivals (m x.1)).toMeasure) :=
  MeasureTheory.Measure.infinitePi_map_piCurry_symm
    (X := fun _ _ => Parisi.Cascade.Cloud)
    (fun i : Fin r => fun _ : Parisi.Cascade.Branches (i.val + 1) =>
      (arrivals (m i)).toMeasure)

private lemma akSlot_map (r : ℕ) (m : Fin r → ℝ)
    (hinj : Function.Injective (Parisi.akSlot (r := r))) :
    (Measure.infinitePi
        (fun x : Parisi.AKChildIndex r => (arrivals (m x.1)).toMeasure)).map
        (fun ω : Parisi.AKChildIndex r → Parisi.Cascade.Cloud =>
          fun p : ℕ × (ℕ × Parisi.AKParent r) => ω (Parisi.akSlot p))
      = Measure.infinitePi
          (fun p : ℕ × (ℕ × Parisi.AKParent r) => (arrivals (m p.2.2.1)).toMeasure) :=
  MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj
    (Ω := fun _ => Parisi.Cascade.Cloud)
    (P := fun x : Parisi.AKChildIndex r => (arrivals (m x.1)).toMeasure) hinj

public theorem AKReindex : Parisi.AKReindexStatement := by
  unfold Parisi.AKReindexStatement
  intro r m hinj
  have hF : Measurable
      (fun z : Parisi.AKTail r => fun x : Parisi.AKChildIndex r => z x.1 x.2) := by
    refine measurable_pi_iff.mpr fun x => ?_
    exact (measurable_pi_apply x.2).comp (measurable_pi_apply x.1)
  have hG : Measurable
      (fun ω : Parisi.AKChildIndex r → Parisi.Cascade.Cloud =>
        fun p : ℕ × (ℕ × Parisi.AKParent r) => ω (Parisi.akSlot p)) :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply _
  have hmeas : Measurable
      (fun z : Parisi.AKTail r => fun p : ℕ × (ℕ × Parisi.AKParent r) =>
        z (Parisi.akSlot p).1 (Parisi.akSlot p).2) := by
    refine measurable_pi_iff.mpr fun p => ?_
    exact (measurable_pi_apply (Parisi.akSlot p).2).comp
      (measurable_pi_apply (Parisi.akSlot p).1)
  refine ⟨hmeas, ?_⟩
  show Measure.map
      ((fun ω : Parisi.AKChildIndex r → Parisi.Cascade.Cloud =>
          fun p : ℕ × (ℕ × Parisi.AKParent r) => ω (Parisi.akSlot p)) ∘
        (fun z : Parisi.AKTail r => fun x : Parisi.AKChildIndex r => z x.1 x.2))
      (Parisi.akTailLaw m).toMeasure = _
  rw [← Measure.map_map hG hF, akTail_flatten r m, akSlot_map r m hinj]

end Parisi.AuxKernel.Proofs
