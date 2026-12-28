module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

open Parisi

private theorem exists_pos_of_psBase {J : Type} [Fintype J] {w : J → ℝ} (hw : psBase w) :
    ∃ j, 0 < w j := by
  by_contra h
  have hle : ∑ j, w j ≤ 0 :=
    Finset.sum_nonpos (fun j _ => not_lt.mp (fun hj => h ⟨j, hj⟩))
  linarith [hw.2]

private theorem allTrue_mem_pinEvent (d : Dim) (L : Side) (B : Finset (Torus d L)) :
    (fun _ => true : Torus d L → Bool) ∈ pinEvent B :=
  fun _ _ => rfl

private theorem psBase_weights_of_base (d : Dim) (L : Side) (J : Type) [Fintype J]
    (w : J → ℝ) (hw : psBase w) : psBase (psWeights d L w) := by
  obtain ⟨j, hj⟩ := exists_pos_of_psBase hw
  refine ⟨fun h => hw.1 h.2, ?_⟩
  exact Finset.sum_pos' (fun h _ => hw.1 h.2)
    ⟨((fun _ => true : Torus d L → Bool), j), Finset.mem_univ _, hj⟩

private theorem psBase_pinned_of_base (d : Dim) (L : Side) (J : Type) [Fintype J]
    (w : J → ℝ) (hw : psBase w) (B : Finset (Torus d L)) : psBase (psPinned B w) := by
  obtain ⟨j, hj⟩ := exists_pos_of_psBase hw
  have hnn : ∀ h, 0 ≤ psPinned B w h := by
    intro h
    unfold psPinned
    split_ifs
    · exact hw.1 h.2
    · exact le_rfl
  refine ⟨hnn, ?_⟩
  refine Finset.sum_pos' (fun h _ => hnn h)
    ⟨((fun _ => true : Torus d L → Bool), j), Finset.mem_univ _, ?_⟩
  unfold psPinned
  split_ifs with hm
  · exact hj
  · exact absurd (allTrue_mem_pinEvent d L B) hm

public theorem PsBaseWeights : Parisi.PsBaseWeightsStatement := by
  unfold PsBaseWeightsStatement
  intro d L J _ w hw B
  exact ⟨psBase_weights_of_base d L J w hw, psBase_pinned_of_base d L J w hw B⟩

end Parisi.PinSeries.Proofs
