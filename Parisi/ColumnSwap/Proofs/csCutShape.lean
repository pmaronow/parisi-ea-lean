module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private theorem len_split (l r : Chain d L) (C : Form d L) :
    len (l ++ Factor.mult C :: r) = len l + len r := by
  simp [len]

private theorem chainWidth_split (l r : Chain d L) (C : Form d L) :
    chainWidth (l ++ Factor.mult C :: r) = chainWidth l + C.width + chainWidth r := by
  simp [chainWidth, factorWidth]
  omega

private theorem ends_split {l r : Chain d L} {C : Form d L}
    (h : ends (l ++ Factor.mult C :: r)) : ∃ s r', r = r' ++ [Factor.conv s] := by
  have h2 : starts (r.reverse ++ (Factor.mult C :: l.reverse)) := by
    simpa [ends, List.reverse_append] using h
  rcases hr : r.reverse with _ | ⟨f, rs⟩
  · simp [hr, starts] at h2
  · rcases f with s | D
    · exact ⟨s, rs.reverse, by simpa using congrArg List.reverse hr⟩
    · simp [hr, starts] at h2

private theorem starts_split_head {l r : Chain d L} {C : Form d L}
    (h : starts (l ++ Factor.mult C :: r)) : ∃ s l', l = Factor.conv s :: l' := by
  rcases l with _ | ⟨f, l'⟩
  · simp [starts] at h
  · rcases f with s | D
    · exact ⟨s, l', rfl⟩
    · simp [starts] at h

public theorem csCutShape : Parisi.csCutShapeStatement := by
  intro d L J r n R c hJ hends hok
  subst hJ
  obtain ⟨s, r', hr⟩ := ends_split hends
  have hlen : 0 < len c.right := by
    rw [hr]
    simp [len]
  unfold Cut.Good
  refine ⟨?_, (hok c.mid (by simp)).1, (hok c.mid (by simp)).2, ?_, hlen, ?_, ?_, ?_, ?_⟩
  · intro C hC
    exact hok C (List.mem_append_left _ hC)
  · intro C hC
    exact hok C (List.mem_append_right _ (List.mem_cons_of_mem _ hC))
  · rw [len_split]
    omega
  · rw [len_split]
    omega
  · exact (chainWidth_split c.left c.right c.mid).symm.le
  · intro hst
    obtain ⟨s', l', hl⟩ := starts_split_head hst
    constructor
    · rw [hl]
      simp [len]
    · rw [hl]
      simp [starts]

end Parisi.ColumnSwap.Proofs
