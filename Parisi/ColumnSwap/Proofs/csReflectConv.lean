module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

private theorem torusDist_reflect {d : Dim} {L : Side} (hD : distOK d L)
    (a x y : Torus d L) :
    torusDist (a - x) (a - y) = torusDist x y := by
  have h := hD.2 (a - x) (a - y) (x + y - a)
  have e1 : a - x + (x + y - a) = y := by abel
  have e2 : a - y + (x + y - a) = x := by abel
  rw [e1, e2] at h
  rw [← h]
  exact hD.1.2.1 y x

private theorem torusK_reflect {d : Dim} {L : Side} (hD : distOK d L)
    (a x y : Torus d L) :
    torusK d L (a - x) (a - y) = torusK d L x y := by
  unfold torusK
  rw [torusDist_reflect hD a x y]

private theorem identity_reflect {d : Dim} {L : Side} (a x y : Torus d L) :
    Spatial.identity d L (a - x) (a - y) = Spatial.identity d L x y := by
  by_cases h : x = y
  · subst h
    simp [Spatial.identity]
  · have h' : a - x ≠ a - y := fun e => h (sub_right_inj.mp e)
    simp [Spatial.identity, h, h']

private theorem convolve_true_apply {d : Dim} {L : Side} (s u v : Torus d L) :
    Spatial.convolve s true u v =
      torusK d L u v + torusK d L 0 s * Spatial.identity d L u v :=
  rfl

public theorem csReflectConv : Parisi.csReflectConvStatement := by
  unfold Parisi.csReflectConvStatement
  intro d L hD s a x y
  rw [convolve_true_apply, convolve_true_apply, torusK_reflect hD a x y,
    identity_reflect a x y]

end Parisi.ColumnSwap.Proofs
