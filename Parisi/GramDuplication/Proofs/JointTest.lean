module
public import Parisi.GramDuplication.Statements.Extension

namespace Parisi.GramDuplication.Proofs

open MeasureTheory

private lemma jt_measurable_coord (i j : ℕ) : Measurable (fun R : Parisi.Arr => R i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma jt_measurable_block (n : ℕ) :
    Measurable (fun R : Parisi.Arr => Parisi.block (C := 1) n R) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact jt_measurable_coord i.val j.val

private lemma jt_measurable_pair (n j : ℕ) :
    Measurable (fun R : Parisi.Arr => (Parisi.block (C := 1) n R, R 0 j)) :=
  (jt_measurable_block n).prodMk (jt_measurable_coord 0 j)

private lemma jt_integrable_of_abs_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (H : α → ℝ) (hH : Measurable H) (C : ℝ) (hC : ∀ x, |H x| ≤ C) :
    Integrable H μ :=
  (integrable_const C).mono' hH.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

private lemma jt_abs_mul_le {X Y : Type} (F : X → ℝ) (f : Y → ℝ) (A B : ℝ)
    (hA : ∀ x, |F x| ≤ A) (hB : ∀ y, |f y| ≤ B) (x : X) (y : Y) :
    |F x * f y| ≤ |A| * |B| := by
  rw [abs_mul]
  exact mul_le_mul ((hA x).trans (le_abs_self A)) ((hB y).trans (le_abs_self B))
    (abs_nonneg _) (abs_nonneg _)

public theorem JointTest : Parisi.GramDuplication.JointTestStatement := by
  intro P n j F f hF hf
  obtain ⟨hFm, A, hA⟩ : Measurable F ∧ ∃ A : ℝ, ∀ x, |F x| ≤ A := hF
  obtain ⟨hfm, B, hB⟩ : Measurable f ∧ ∃ B : ℝ, ∀ y, |f y| ≤ B := hf
  have hg : Measurable (fun R : Parisi.Arr => (Parisi.block (C := 1) n R, R 0 j)) :=
    jt_measurable_pair n j
  have hH : Measurable (fun z : Parisi.Block 1 n × Parisi.Signed => F z.1 * f z.2) :=
    (hFm.comp measurable_fst).mul (hfm.comp measurable_snd)
  have hK : Measurable (fun R : Parisi.Arr => F (Parisi.block n R) * f (R 0 j)) :=
    (hFm.comp (jt_measurable_block n)).mul (hfm.comp (jt_measurable_coord 0 j))
  have hJfin : IsFiniteMeasure (Parisi.GramDuplication.joint P n j) := by
    unfold Parisi.GramDuplication.joint
    infer_instance
  have hJint : Integrable (fun z : Parisi.Block 1 n × Parisi.Signed => F z.1 * f z.2)
      (Parisi.GramDuplication.joint P n j) :=
    jt_integrable_of_abs_le _ _ hH (|A| * |B|) fun z => jt_abs_mul_le F f A B hA hB z.1 z.2
  have hPint : Integrable (fun R : Parisi.Arr => F (Parisi.block n R) * f (R 0 j))
      P.toMeasure :=
    jt_integrable_of_abs_le _ _ hK (|A| * |B|) fun R =>
      jt_abs_mul_le F f A B hA hB (Parisi.block n R) (R 0 j)
  have heq : (∫ z, F z.1 * f z.2 ∂Parisi.GramDuplication.joint P n j) =
      ∫ R, F (Parisi.block n R) * f (R 0 j) ∂P.toMeasure := by
    unfold Parisi.GramDuplication.joint
    exact integral_map hg.aemeasurable hH.aestronglyMeasurable
  exact ⟨hg, hJint, hPint, heq⟩

end Parisi.GramDuplication.Proofs
