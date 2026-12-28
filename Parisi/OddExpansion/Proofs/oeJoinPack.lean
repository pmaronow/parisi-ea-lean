module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem filt_mix (a : ℝ) (l k : List (ℝ × Node d L))
    (hC : oeListRules a 1 l k) (P : Node d L → Bool) :
    mass ((oeMixList a 1 l k).filter (fun z => P z.2)) =
      |a| * mass (l.filter (fun z => P z.2)) + mass (k.filter (fun z => P z.2)) := by
  obtain ⟨-, -, -, hP⟩ := hC
  have h := hP P
  simp only [abs_one, one_mul] at h
  exact h

private theorem child_origin (a : ℝ) (l k : List (ℝ × Node d L))
    (hC : oeListRules a 1 l k) (z : ℝ × Node d L) (hz : z ∈ oeMixList a 1 l k) :
    (∃ u ∈ l, z.2 = u.2) ∨ (∃ u ∈ k, z.2 = u.2) := by
  obtain ⟨hmem, -, -, -⟩ := hC
  exact hmem z hz

private theorem grow_eq (a : ℝ) (E G : Expansion d L) (hC : oeListRules a 1 E.children G.children)
    (j : ℕ) :
    oeGrow (oeBlend a 1 E G) j = |a| * oeGrow E j + oeGrow G j :=
  filt_mix a E.children G.children hC (fun x => decide (len x.chain = j+1))

private theorem short_eq (a : ℝ) (E G : Expansion d L) (hC : oeListRules a 1 E.children G.children)
    (j : ℕ) :
    oeShort (oeBlend a 1 E G) j = |a| * oeShort E j + oeShort G j :=
  filt_mix a E.children G.children hC (fun x => decide (len x.chain < j))

public theorem oeJoinPack : Parisi.oeJoinPackStatement := by
  unfold Parisi.oeJoinPackStatement
  intro d L C a q E G N r m n v R hR hE hG
  obtain ⟨hC, -, -⟩ := hR
  obtain ⟨hGrowE, hShortE, hChE⟩ := hE
  obtain ⟨hGrowG, hShortG, hChG⟩ := hG
  unfold oePack
  refine ⟨?_, ?_, ?_⟩
  · rw [grow_eq a E G hC]
    exact (add_le_add (mul_le_mul_of_nonneg_left hGrowE (abs_nonneg a)) hGrowG).trans
      (le_of_eq (by ring))
  · rw [short_eq a E G hC]
    exact (add_le_add (mul_le_mul_of_nonneg_left hShortE (abs_nonneg a)) hShortG).trans
      (le_of_eq (by ring))
  · intro z hz
    have hz' : z ∈ oeMixList a 1 E.children G.children := hz
    rcases child_origin a E.children G.children hC z hz' with ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩
    · rw [hzu]
      exact hChE u hu
    · rw [hzu]
      exact hChG u hu

end Parisi.OddExpansion.Proofs
