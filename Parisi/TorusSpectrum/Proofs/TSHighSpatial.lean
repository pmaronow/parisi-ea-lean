module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

open Parisi.Spatial

private theorem high_apply {d : Dim} {L : Side} (x y : Torus d L) :
    high d L x y =
      (∑ k ∈ highModes d L, (wave k (x - y)).re) / (Fintype.card (Torus d L) : ℝ) :=
  rfl

private theorem re_wave_neg {d : Dim} {L : Side} (hw : TSWaveStatement) (k z : Torus d L) :
    (wave k (-z)).re = (wave k z).re := by
  have h : wave k (-z) = (starRingEnd ℂ) (wave k z) := (hw d L k).2.2.2.1 z
  rw [h, Complex.conj_re]

private theorem re_wave_swap {d : Dim} {L : Side} (hw : TSWaveStatement) (k x y : Torus d L) :
    (wave k (y - x)).re = (wave k (x - y)).re := by
  rw [show y - x = -(x - y) from (neg_sub x y).symm, re_wave_neg hw]

public theorem TSHighSpatial : Parisi.TSHighSpatialStatement := by
  intro hw d L
  refine ⟨?_, ?_, ?_⟩
  ·
    intro x y
    simp only [high_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (re_wave_swap hw k x y).symm
  ·
    intro x y z
    simp only [high_apply, add_sub_add_right_eq_sub]
  ·
    intro x y
    simp only [high_apply, neg_sub_neg]
    congr 1
    exact Finset.sum_congr rfl fun k _ => re_wave_swap hw k x y

end Parisi.TorusSpectrum.Proofs
