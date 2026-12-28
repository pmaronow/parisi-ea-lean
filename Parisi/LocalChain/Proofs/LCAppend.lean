module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

private theorem spatial_mul_assoc {d : Parisi.Dim} {L : Parisi.Side}
    (A B C : Parisi.Spatial.Mat d L) :
    Parisi.Spatial.mul (Parisi.Spatial.mul A B) C =
      Parisi.Spatial.mul A (Parisi.Spatial.mul B C) := by
  funext x y
  calc Parisi.Spatial.mul (Parisi.Spatial.mul A B) C x y
      = ∑ w, ∑ z, A x z * B z w * C w y := by
        simp only [Parisi.Spatial.mul, Finset.sum_mul]
    _ = ∑ z, ∑ w, A x z * B z w * C w y := Finset.sum_comm
    _ = Parisi.Spatial.mul A (Parisi.Spatial.mul B C) x y := by
        simp only [Parisi.Spatial.mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
        ring

private theorem spatial_identity_mul {d : Parisi.Dim} {L : Parisi.Side}
    (X : Parisi.Spatial.Mat d L) :
    Parisi.Spatial.mul (Parisi.Spatial.identity d L) X = X := by
  funext x y
  simp [Parisi.Spatial.mul, Parisi.Spatial.identity, ite_mul]

private theorem spatial_foldr_mul {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (q : Bool) (J : Parisi.Spatial.Chain d L)
    (X : Parisi.Spatial.Mat d L) :
    J.foldr (fun f N => Parisi.Spatial.mul (Parisi.Spatial.factorValue q σ f) N) X =
      Parisi.Spatial.mul (Parisi.Spatial.matrix J σ q) X := by
  induction J with
  | nil =>
    show X = Parisi.Spatial.mul (Parisi.Spatial.identity d L) X
    exact (spatial_identity_mul X).symm
  | cons f J ih =>
    have hm : Parisi.Spatial.matrix (f :: J) σ q =
        Parisi.Spatial.mul (Parisi.Spatial.factorValue q σ f)
          (Parisi.Spatial.matrix J σ q) := rfl
    simp only [List.foldr_cons]
    rw [ih, hm, spatial_mul_assoc]

public theorem LCAppend : Parisi.LCAppendStatement := by
  unfold Parisi.LCAppendStatement
  intro d L J M σ q
  unfold Parisi.Spatial.matrix
  rw [List.foldr_append]
  exact spatial_foldr_mul σ q J _

public theorem _root_.Parisi.LCAppend : Parisi.LCAppendStatement :=
  Parisi.LocalChain.Proofs.LCAppend

end Parisi.LocalChain.Proofs
