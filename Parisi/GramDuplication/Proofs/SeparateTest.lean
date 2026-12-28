module
public import Parisi.GramDuplication.Statements.Extension

namespace Parisi.GramDuplication.Proofs

open MeasureTheory

private lemma measurable_block_one (n : ℕ) : Measurable (Parisi.block (C := 1) n) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply j.val).comp (measurable_pi_apply i.val)

private lemma measurable_entry_zero_one : Measurable (fun R : Parisi.Arr => R 0 1) :=
  (measurable_pi_apply (1 : ℕ)).comp (measurable_pi_apply (0 : ℕ))

private lemma integrable_of_test {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) (A : ℝ) (hA : ∀ x, |g x| ≤ A) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable A
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hA x)

public theorem SeparateTest : Parisi.GramDuplication.SeparateTestStatement := by
  intro P n F f hF hf
  obtain ⟨hFm, A, hA⟩ : Measurable F ∧ ∃ A : ℝ, ∀ x, |F x| ≤ A := hF
  obtain ⟨hfm, B, hB⟩ : Measurable f ∧ ∃ B : ℝ, ∀ y, |f y| ≤ B := hf
  have hblock : Measurable (Parisi.block (C := 1) n) := measurable_block_one n
  have hsnd : Measurable (fun R : Parisi.Arr => R 0 1) := measurable_entry_zero_one
  have hFbl : Measurable (fun R : Parisi.Arr => F (Parisi.block n R)) := hFm.comp hblock
  have hfsnd : Measurable (fun R : Parisi.Arr => f (R 0 1)) := hfm.comp hsnd

  have hI1 : Integrable (fun R : Parisi.Arr => F (Parisi.block n R)) P.toMeasure :=
    integrable_of_test hFbl A (fun R => hA _)
  have hI2 : Integrable (fun R : Parisi.Arr => f (R 0 1)) P.toMeasure :=
    integrable_of_test hfsnd B (fun R => hB _)

  have hIα : Integrable F (P.toMeasure.map (Parisi.block n)) :=
    integrable_of_test hFm A hA
  have hIβ : Integrable f (P.toMeasure.map (fun R : Parisi.Arr => R 0 1)) :=
    integrable_of_test hfm B hB
  have hprod : Integrable (fun z : Parisi.Block 1 n × Parisi.Signed => F z.1 * f z.2)
      (Parisi.GramDuplication.separate P n) := by
    unfold Parisi.GramDuplication.separate
    exact Integrable.mul_prod hIα hIβ

  have hint : ∫ z, F z.1 * f z.2 ∂(Parisi.GramDuplication.separate P n) =
      (∫ x, F x ∂(P.toMeasure.map (Parisi.block n))) *
        ∫ y, f y ∂(P.toMeasure.map (fun R : Parisi.Arr => R 0 1)) := by
    unfold Parisi.GramDuplication.separate
    exact integral_prod_mul F f
  have e1 : ∫ x, F x ∂(P.toMeasure.map (Parisi.block n)) =
      ∫ R, F (Parisi.block n R) ∂P.toMeasure :=
    integral_map hblock.aemeasurable hFm.aestronglyMeasurable
  have e2 : ∫ y, f y ∂(P.toMeasure.map (fun R : Parisi.Arr => R 0 1)) =
      ∫ R, f (R 0 1) ∂P.toMeasure :=
    integral_map hsnd.aemeasurable hfm.aestronglyMeasurable
  refine ⟨hblock, hsnd, hI1, hI2, hprod, ?_⟩
  rw [hint, e1, e2]

end Parisi.GramDuplication.Proofs
