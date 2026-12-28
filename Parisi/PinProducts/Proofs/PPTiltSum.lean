module
public import Parisi.PinProducts.Statements.Integration

namespace Parisi.PinProducts.Proofs

open Parisi

private lemma tilt_prod_exchange {I : Type} [Fintype I] {ι : Type} [Fintype ι]
    (p : Parameters) (d : Dim) (a : ι → I → ℝ) (z : I → ℝ) :
    (∏ l, PP.tilt p d (a l) z) = PP.tilt p d (fun c => ∑ l, a l c) z := by
  unfold PP.tilt
  calc (∏ l, ∏ c, Real.exp (a l c * (Real.sqrt (PP.v p d) * z c)))
      = ∏ c, ∏ l, Real.exp (a l c * (Real.sqrt (PP.v p d) * z c)) := Finset.prod_comm
    _ = ∏ c, Real.exp (∑ l, a l c * (Real.sqrt (PP.v p d) * z c)) :=
        Finset.prod_congr rfl (fun c _ => (Real.exp_sum _ _).symm)
    _ = ∏ c, Real.exp ((∑ l, a l c) * (Real.sqrt (PP.v p d) * z c)) :=
        Finset.prod_congr rfl (fun c _ => by rw [Finset.sum_mul])

public theorem PPTiltSum : Parisi.PPTiltSumStatement := by
  unfold Parisi.PPTiltSumStatement
  intro p d L B j D σ z
  exact tilt_prod_exchange p d (fun l => PP.delta B (D l) (σ l)) z

end Parisi.PinProducts.Proofs
