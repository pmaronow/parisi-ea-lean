module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial

private theorem posAt_zero_eq {d : Dim} {L : Side} (w : Spatial.Path d L) (k : ℕ) :
    posAt 1 (0 : Vec d L) w k = pathAt w k := by
  funext a
  simp [posAt, pathAt]

private theorem prefixOnly_succ {d : Dim} {L : Side} {j : ℕ} {A : Hist d L j → ℝ} {k : ℕ}
    (h : AuxPath.prefixOnly A k) : AuxPath.prefixOnly A (k + 1) := by
  obtain ⟨hm, hb, hd⟩ := h
  exact ⟨hm, hb, fun w w' hw => hd w w' (fun i hi => hw i (by omega))⟩

private theorem sq_fun_eq {d : Dim} {L : Side} (f : Spatial.Path d L → ℝ) :
    (fun (w : Spatial.Path d L) (_ : Cube d L) => f w * f w) =
      (fun (w : Spatial.Path d L) (_ : Cube d L) => f w ^ 2) := by
  funext w _
  rw [pow_two]

public theorem auxPathProjectMean : Parisi.auxPathProjectMeanStatement := by
  unfold Parisi.auxPathProjectMeanStatement
  intro hpos hwalk hflat hprefix d L hA hsf H B hreg
  unfold Parisi.auxPathPrefixStatement at hprefix
  have hP := hprefix hpos hwalk hflat d L hA hsf

  have key : ∀ (k : ℕ) (A : Spatial.Path d L → ℝ), k ≤ depth d → AuxPath.prefixOnly A k →
      AuxPath.initial H (fun w σ => A w * B σ) =
        AuxPath.initial H (fun w _ => A w * AuxPath.prefixMean H B k w) := by
    intro k A hk hAk
    have h := hP H B (depth d) le_rfl 0 k hk A hAk
    have hfun : (fun (w : Spatial.Path d L) (_ : Cube d L) =>
        A w * dOne H B (depth d - k) (posAt 1 0 w k)) =
        (fun (w : Spatial.Path d L) (_ : Cube d L) => A w * AuxPath.prefixMean H B k w) := by
      funext w _
      rw [posAt_zero_eq]
      rfl
    exact h.trans (congrArg (walk H 1 (depth d) 0) hfun)

  have part1 : ∀ k, k ≤ depth d →
      AuxPath.insertion H B k = AuxPath.prefixSquare H B k := by
    intro k hk
    exact (key k (AuxPath.prefixMean H B k) hk (hreg k hk).1).trans
      (congrArg (AuxPath.initial H) (sq_fun_eq (AuxPath.prefixMean H B k)))

  have part2 : ∀ k, k < depth d →
      AuxPath.initial H (fun w _ => AuxPath.prefixMean H B k w *
        AuxPath.prefixMean H B (k + 1) w) = AuxPath.prefixSquare H B k := by
    intro k hk
    have e := key (k + 1) (AuxPath.prefixMean H B k) hk
      (prefixOnly_succ (hreg k hk.le).1)
    exact e.symm.trans (part1 k hk.le)
  unfold Parisi.AuxPath.projections
  exact ⟨part1, part2⟩

end Parisi.AuxPath.Proofs
