module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Local

private def rowA (s c : ℝ) : Fin 2 → Fin 2 → ℝ := ![![s, c], ![c, -s]]

private def rowB : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

private def gramMap (s c : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun z i => lin (rowA s c i) z

private lemma gram_cond (s c : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∀ i j : Fin 2, lin (rowA s c i) (rowA s c j) = lin (rowB i) (rowB j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rowA, rowB, lin, Fin.sum_univ_two] <;> first | linear_combination hcs | ring

private lemma gramMap_measurable (s c : ℝ) : Measurable (gramMap s c) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  change Measurable fun z : Fin 2 → ℝ => ∑ j, rowA s c i j * z j
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))

private lemma gramMap_map_pi (s c : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hGram : plGramStatement)
    (hIid : plIidStatement) :
    (Measure.pi fun _ : Fin 2 => standard).map (gramMap s c) =
      Measure.pi fun _ : Fin 2 => standard := by
  have h := hGram (Fin 2) (Fin 2) (Fin 2) (rowA s c) rowB (gram_cond s c hcs)
  have hid : (fun z : Fin 2 → ℝ => fun i : Fin 2 => lin (rowB i) z) = id := by
    funext z i
    fin_cases i <;> simp [rowB, lin, Fin.sum_univ_two]
  rw [hid, Measure.map_id, hIid (Fin 2)] at h
  exact h

private lemma conj_eq (s c : ℝ) :
    (fun z : ℝ × ℝ => (s * z.1 + c * z.2, c * z.1 - s * z.2)) =
      MeasurableEquiv.finTwoArrow ∘ gramMap s c ∘ MeasurableEquiv.finTwoArrow.symm := by
  funext z
  obtain ⟨a, b⟩ := z
  simp [gramMap, rowA, lin, Fin.sum_univ_two]
  ring

public theorem plOrthogonal : Parisi.plOrthogonalStatement := by
  unfold Parisi.plOrthogonalStatement
  intro hGram hIid c s hcs
  have hP : IsProbabilityMeasure standard := by unfold standard; infer_instance
  have hE : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (Measure.pi fun _ : Fin 2 => standard) (standard.prod standard) :=
    measurePreserving_finTwoArrow standard
  have hΨ : MeasurePreserving (gramMap s c)
      (Measure.pi fun _ : Fin 2 => standard) (Measure.pi fun _ : Fin 2 => standard) :=
    ⟨gramMap_measurable s c, gramMap_map_pi s c hcs hGram hIid⟩
  rw [conj_eq s c]
  exact hE.comp (hΨ.comp (MeasurePreserving.symm MeasurableEquiv.finTwoArrow hE))

end Parisi.PinLikelihood.Proofs
