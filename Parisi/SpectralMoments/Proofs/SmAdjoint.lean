module
public import Parisi.SpectralMoments.Statements.Rows

namespace Parisi.SpectralMoments.Proofs

open Parisi.Spatial

private lemma sum_shift_add {d : Dim} {L : Side} (f : Torus d L → ℝ) (s : Torus d L) :
    ∑ z, f (z + s) = ∑ z, f z :=
  Equiv.sum_comp (Equiv.addRight s) f

private lemma sum_P_shift {d : Dim} {L : Side} (P K : Mat d L) (s x y : Torus d L) :
    ∑ z, P x z * K (z + s) y = ∑ z, P x (z - s) * K z y := by
  have h := sum_shift_add (fun w => P x (w - s) * K w y) s
  simp only [add_sub_cancel_right] at h
  exact h

private lemma act_diff_apply {d : Dim} {L : Side} (P K : Mat d L)
    (hK : ∀ y z, K y z = K z y) (s x y : Torus d L) :
    act K (fun z => P x z - P x (z - s)) y =
      ∑ z, P x z * K z y - ∑ z, P x (z - s) * K z y := by
  simp only [Parisi.Spatial.act, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun z _ => ?_ <;> rw [hK y z] <;> ring

private lemma mul_diff_apply {d : Dim} {L : Side} (P K : Mat d L) (s x y : Torus d L) :
    Parisi.Spatial.mul P (fun z y => K z y - K (z + s) y) x y =
      ∑ z, P x z * K z y - ∑ z, P x (z - s) * K z y := by
  simp only [Parisi.Spatial.mul, mul_sub, Finset.sum_sub_distrib]
  rw [sum_P_shift]

public theorem SmAdjoint : Parisi.SmAdjointStatement := by
  unfold Parisi.SmAdjointStatement
  intro d L P K hK s x
  funext y
  rw [mul_diff_apply, act_diff_apply P K hK s x y]

end Parisi.SpectralMoments.Proofs
