module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem cs_or_tri (hD : Parisi.ColumnSwap.distOK d L) (x y z : Torus d L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold Parisi.ColumnSwap.distOK at hD
  obtain ⟨hG, -⟩ := hD
  unfold Parisi.GraphDistance at hG
  exact hG.2.2.1 x y z

private theorem cs_or_symm (hD : Parisi.ColumnSwap.distOK d L) (x y : Torus d L) :
    torusDist x y = torusDist y x := by
  unfold Parisi.ColumnSwap.distOK at hD
  obtain ⟨hG, -⟩ := hD
  unfold Parisi.GraphDistance at hG
  exact hG.2.1 x y

private theorem cs_or_shift (hD : Parisi.ColumnSwap.distOK d L) (x s : Torus d L) :
    torusDist x (x + s) = radius s := by
  unfold Parisi.ColumnSwap.distOK at hD
  obtain ⟨-, hT⟩ := hD
  have h := hT 0 s x
  rw [zero_add, add_comm s x] at h
  unfold radius
  exact h

private theorem cs_or_radius_le (hD : Parisi.ColumnSwap.distOK d L) (x y : Torus d L) :
    radius y ≤ radius x + torusDist x y := by
  unfold radius
  exact cs_or_tri hD 0 x y

public theorem csOffsetRadius : Parisi.csOffsetRadiusStatement := by
  unfold Parisi.csOffsetRadiusStatement
  intro d L hD b s h R hb hs hcase
  unfold Parisi.ColumnSwap.offsetOK

  have e2 : torusDist (h + b) h = radius b :=
    (cs_or_symm hD (h + b) h).trans (cs_or_shift hD h b)
  have e3 : torusDist (h + b) (h + b + s) = radius s := cs_or_shift hD (h + b) s
  have e1 : radius h ≤ radius (h + b) + torusDist (h + b) h :=
    cs_or_radius_le hD (h + b) h
  have e4 : radius (h + b + s) ≤ radius (h + b) + torusDist (h + b) (h + b + s) :=
    cs_or_radius_le hD (h + b) (h + b + s)
  rcases hcase with hc | hc
  ·
    refine ⟨?_, ?_, ?_⟩ <;> omega
  ·
    have e5 : radius (h + b) ≤ radius (h + b + s) + torusDist (h + b + s) (h + b) :=
      cs_or_radius_le hD (h + b + s) (h + b)
    have e6 : torusDist (h + b + s) (h + b) = radius s :=
      (cs_or_symm hD (h + b + s) (h + b)).trans e3
    refine ⟨?_, ?_, ?_⟩ <;> omega

end Parisi.ColumnSwap.Proofs
