module
public import Parisi.Replicas.Statements.Sampling
import Mathlib.Probability.Independence.InfinitePi

public section
open MeasureTheory
namespace Parisi

theorem repSampleLaw : RepSampleLawStatement := by
  intro X _ G n e he
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)), ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => G.toMeasure) he

theorem repSpliceLaw_of_boxes (box : RepSpliceBoxStatement)
    (mass : RepSpliceMassStatement) : RepSpliceLawStatement := by
  intro X _ G D
  have hm : Measurable (repSplice (X := X) D) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ D
    · simpa only [repSplice, ite_eq_left hi, Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_snd (α := ℕ → X) (β := ℕ → X))
    · simpa only [repSplice, ite_eq_right hi, Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_fst (α := ℕ → X) (β := ℕ → X))
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℕ => G.toMeasure) ?_⟩
  intro S B hB
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet (fun i _ => hB i)), box X D S B]
  exact mass X G D S B hB

theorem repDisjoint_of_splice (law : RepSpliceLawStatement) (sep : RepSeparateStatement)
    (factor : RepFactorStatement) : RepDisjointStatement := by
  intro X _ G n m e r hd F H hf hh
  refine factor _ _ _ (law X G (Finset.univ.image r))
    (fun σ => F (sampleAt σ e)) (fun σ => H (sampleAt σ r)) hf hh ?_
  intro p
  obtain ⟨he, hr⟩ := sep X n m e r hd p
  rw [he, hr]

theorem repSampling_of_parts (ker : RepKernelStatement) (box : RepSpliceBoxStatement)
    (mass : RepSpliceMassStatement) (sep : RepSeparateStatement)
    (factor : RepFactorStatement) : RepSamplingStatement :=
  ⟨ker, repSampleLaw, repDisjoint_of_splice (repSpliceLaw_of_boxes box mass) sep factor⟩

end Parisi
