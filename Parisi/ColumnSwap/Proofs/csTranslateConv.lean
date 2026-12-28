module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs
open Parisi.Spatial

private theorem torusK_translate {d : Dim} {L : Side} (hD : distOK d L)
    (a x w : Torus d L) :
    torusK d L (a + x) (a + w) = torusK d L x w := by
  have hT : torusDist (a + x) (a + w) = torusDist x w := by
    rw [add_comm a x, add_comm a w]
    unfold distOK at hD
    exact hD.2 x w a
  simp only [torusK, hT]

private theorem low_translate {d : Dim} {L : Side} (hS : SpectrumFacts d L)
    (a x y : Torus d L) :
    low d L (a + x) (a + y) = low d L x y := by
  have hQ : IsProjection (low d L) := hS.2.2.2.2.1
  unfold IsProjection at hQ
  rw [add_comm a x, add_comm a y]
  exact hQ.2.2.2.1 x y a

private theorem mul_translate {d : Dim} {L : Side} (hD : distOK d L)
    (hS : SpectrumFacts d L) (a x y : Torus d L) :
    mul (torusK d L) (low d L) (a + x) (a + y) = mul (torusK d L) (low d L) x y := by
  show ∑ z, torusK d L (a + x) z * low d L z (a + y)
      = ∑ z, torusK d L x z * low d L z y
  calc ∑ z, torusK d L (a + x) z * low d L z (a + y)
      = ∑ w, torusK d L (a + x) (a + w) * low d L (a + w) (a + y) :=
        (Equiv.sum_comp (Equiv.addLeft a)
          (fun z => torusK d L (a + x) z * low d L z (a + y))).symm
    _ = ∑ w, torusK d L x w * low d L w y :=
        Finset.sum_congr rfl fun w _ => by
          rw [torusK_translate hD, low_translate hS]

private theorem identity_translate {d : Dim} {L : Side} (a x y : Torus d L) :
    identity d L (a + x) (a + y) = identity d L x y := by
  simp only [identity, add_right_inj]

public theorem csTranslateConv : Parisi.csTranslateConvStatement := by
  unfold Parisi.csTranslateConvStatement
  intro d L hD hS s a x y
  have hK : ∀ u v : Torus d L, convolve s false u v =
      mul (torusK d L) (low d L) u v + torusK d L 0 s * identity d L u v :=
    fun u v => rfl
  rw [hK, hK, mul_translate hD hS a x y, identity_translate a x y]

end Parisi.ColumnSwap.Proofs
