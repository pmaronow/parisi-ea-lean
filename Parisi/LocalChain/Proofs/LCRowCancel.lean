module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

open Parisi

private theorem lcrc_zero {d : Dim} {L : Side} (h : ValidProfile (torusK d L))
    (s : Torus d L) : lcRowCoeff s 0 = 0 := by
  have hsymm := h.1
  have hdiag := h.2.2
  unfold lcRowCoeff
  by_cases hs : s = 0
  · subst hs
    simp
  · have hi : Spatial.identity d L s 0 = 0 := by simp [Spatial.identity, hs]
    have hj : Spatial.identity d L 0 0 = 1 := by simp [Spatial.identity]
    rw [hi, hj, hdiag 0, hsymm s 0]
    ring

private theorem lcrc_self {d : Dim} {L : Side} (h : ValidProfile (torusK d L))
    (s : Torus d L) : lcRowCoeff s s = 0 := by
  have hdiag := h.2.2
  unfold lcRowCoeff
  by_cases hs : s = 0
  · subst hs
    simp
  · have hi : Spatial.identity d L 0 s = 0 := by simp [Spatial.identity, Ne.symm hs]
    have hj : Spatial.identity d L s s = 1 := by simp [Spatial.identity]
    rw [hi, hj, hdiag s]
    ring

private theorem lcrc_bound {d : Dim} {L : Side} (h : ValidProfile (torusK d L))
    (s z : Torus d L) : |lcRowCoeff s z| ≤ torusK d L 0 z + torusK d L s z := by
  have hnn := h.2.1
  by_cases hz0 : z = 0
  · rw [hz0, lcrc_zero h s, abs_zero]
    linarith [hnn 0 0, hnn s 0]
  · by_cases hzs : z = s
    · rw [hzs, lcrc_self h s, abs_zero]
      linarith [hnn 0 s, hnn s s]
    · have h0 : 0 ≤ torusK d L 0 z := hnn 0 z
      have hs : 0 ≤ torusK d L s z := hnn s z
      have hi0 : Spatial.identity d L 0 z = 0 := by simp [Spatial.identity, Ne.symm hz0]
      have hi1 : Spatial.identity d L s z = 0 := by simp [Spatial.identity, Ne.symm hzs]
      have hc : lcRowCoeff s z = torusK d L 0 z - torusK d L s z := by
        unfold lcRowCoeff
        rw [hi0, hi1]
        ring
      rw [hc]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

public theorem LCRowCancel : Parisi.LCRowCancelStatement := by
  intro hK d L s
  have h : ValidProfile (torusK d L) := (hK (d := d) (L := L)).1
  exact ⟨lcrc_zero h s, lcrc_self h s, lcrc_bound h s⟩

public theorem _root_.Parisi.LCRowCancel : Parisi.LCRowCancelStatement :=
  Parisi.LocalChain.Proofs.LCRowCancel

end Parisi.LocalChain.Proofs
