module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem act_low_add_high (d : Dim) (L : Side) (v : Vec d L) :
    act (low d L) v + act (high d L) v = v := by
  funext x
  have hI : act (identity d L) v x = v x := by
    simp [act, identity]
  have hL : act (low d L) v x = act (identity d L) v x - act (high d L) v x := by
    simp only [act, low, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [Pi.add_apply, hL, hI]
  ring

public theorem LCSplitStep : Parisi.LCSplitStepStatement := by
  intro hLow hShift d L hs s a b σ
  have h1 : act (mul (Parisi.torusK d L) (low d L)) (phiDiff s a b σ) =
      act (low d L) (raw s a b σ) :=
    (hLow hs).1 s a b σ
  have h2 : act (convolve s) (phiDiff s a b σ) =
      fun x => act (mul (Parisi.torusK d L) (low d L)) (phiDiff s a b σ) x
        + Parisi.torusK d L 0 s * phiDiff s a b σ x :=
    hShift (A := mul (Parisi.torusK d L) (low d L)) (c := Parisi.torusK d L 0 s)
      (v := phiDiff s a b σ)
  have hid := act_low_add_high d L (raw s a b σ)
  funext x
  have e1 : act (mul (Parisi.torusK d L) (low d L)) (phiDiff s a b σ) x =
      act (low d L) (raw s a b σ) x := congrFun h1 x
  have e2 : act (convolve s) (phiDiff s a b σ) x =
      act (mul (Parisi.torusK d L) (low d L)) (phiDiff s a b σ) x
        + Parisi.torusK d L 0 s * phiDiff s a b σ x := congrFun h2 x
  have e3 : act (low d L) (raw s a b σ) x + act (high d L) (raw s a b σ) x =
      raw s a b σ x := congrFun hid x
  show raw s a b σ x + Parisi.torusK d L 0 s * phiDiff s a b σ x =
    act (high d L) (raw s a b σ) x + act (convolve s) (phiDiff s a b σ) x
  linarith [e1, e2, e3]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCSplitStep : Parisi.LCSplitStepStatement :=
  Parisi.LocalChain.Proofs.LCSplitStep
