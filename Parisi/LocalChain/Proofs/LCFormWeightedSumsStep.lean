module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem sum_flatMap_map {α β : Type} (g : β → ℝ) (f : α → List β) (l : List α) :
    ((l.flatMap f).map g).sum = (l.map fun t => ((f t).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem branch_mass {d : Dim} {L : Side} (hS : LCFormScaleStatement) (c : ℝ)
    (F : Form d L) :
    ((if c = 0 then [] else (lcScale c F).atoms).map fun a => |a.scalar|).sum =
      |c| * F.mass := by
  by_cases h : c = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact (hS c F).2.1

private theorem branch_value {d : Dim} {L : Side} (hS : LCFormScaleStatement) (c : ℝ)
    (F : Form d L) (σ : Config d L) (x : Torus d L) :
    ((if c = 0 then [] else (lcScale c F).atoms).map
      fun a => a.scalar * a.test (move σ x)).sum = c * F.value σ x := by
  by_cases h : c = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact (hS c F).2.2 σ x

public theorem LCFormWeightedSumsStep : Parisi.LCFormWeightedSumsStepStatement := by
  unfold LCFormWeightedSumsStepStatement LCFormWeightedSumsStatement
  intro hS d L W c G
  refine ⟨?_, ?_⟩
  · show ((((Finset.univ : Finset (Torus d L)).toList.flatMap fun t =>
        if c t = 0 then [] else (lcScale (c t) (G t)).atoms).map fun a => |a.scalar|).sum) =
        ∑ t, |c t| * (G t).mass
    rw [sum_flatMap_map, ← Finset.sum_map_toList]
    congr 1
    apply List.map_congr_left
    intro t _
    exact branch_mass hS (c t) (G t)
  · intro σ x
    show ((((Finset.univ : Finset (Torus d L)).toList.flatMap fun t =>
        if c t = 0 then [] else (lcScale (c t) (G t)).atoms).map
          fun a => a.scalar * a.test (move σ x)).sum) =
        ∑ t, c t * (G t).value σ x
    rw [sum_flatMap_map, ← Finset.sum_map_toList]
    congr 1
    apply List.map_congr_left
    intro t _
    exact branch_value hS (c t) (G t) σ x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormWeightedSumsStep : Parisi.LCFormWeightedSumsStepStatement :=
  Parisi.LocalChain.Proofs.LCFormWeightedSumsStep
