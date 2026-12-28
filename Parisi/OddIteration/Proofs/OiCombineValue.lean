module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

open Spatial

variable {d : Dim} {L : Side}

private theorem combine_correction_value (s : ℝ) (E G : Expansion d L) (σ : Config d L)
    (x : Torus d L) :
    (oiCombine s E G).correction.value σ x =
      s * E.correction.value σ x + G.correction.value σ x := by
  simp only [oiCombine, Form.value, List.map_append, List.map_map, List.sum_append,
    List.sum_map_mul_left, mul_assoc, Function.comp_def]

private theorem combine_evalList (s : ℝ) (E G : Expansion d L) (f : Emission d L → ℝ) :
    evalList (oiCombine s E G).signals f =
      s * evalList E.signals f + evalList G.signals f := by
  simp only [oiCombine, evalList, List.map_append, List.map_map, List.sum_append,
    List.sum_map_mul_left, mul_assoc, Function.comp_def]

public theorem OiCombineValue : Parisi.oiCombineValueStatement := by
  unfold Parisi.oiCombineValueStatement
  intro d L s E G
  exact ⟨fun σ x => combine_correction_value s E G σ x,
    fun f => combine_evalList s E G f⟩

end Parisi.OddIteration.Proofs
