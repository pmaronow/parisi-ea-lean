module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial

private lemma mul_identity_right {d : Dim} {L : Side} (A : Mat d L) :
    Spatial.mul A (Spatial.identity d L) = A := by
  funext x y
  simp [Spatial.mul, Spatial.identity]

private lemma matrix_single {d : Dim} {L : Side} (s : Torus d L) (σ : Config d L) :
    Spatial.matrix [Spatial.Factor.conv s] σ =
      Spatial.mul (Spatial.convolve s) (Spatial.identity d L) := by
  simp [Spatial.matrix, Spatial.factorValue]

private lemma act_half {d : Dim} {L : Side} (A : Mat d L) (v : Vec d L) (x : Torus d L) :
    Spatial.act A (fun y => v y / 2) x = Spatial.act A v x / 2 := by
  unfold Spatial.act
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

public theorem MbApply : Parisi.MbApplyStatement := by
  intro d L hin hch σ x
  obtain ⟨hrow, -⟩ := hch
  have hr := congrFun (hrow (unit d L) 0 1 σ) x
  have hψ : (mbInput d L).value σ = fun y => phiDiff (unit d L) 0 1 σ y / 2 :=
    funext (hin σ)
  have hL : mbLow d L σ x =
      Spatial.act (Spatial.convolve (unit d L)) (phiDiff (unit d L) 0 1 σ) x / 2 := by
    simp only [mbLow, applyChain, mbNode]
    rw [matrix_single, mul_identity_right, hψ]
    exact act_half _ _ _
  unfold mbX gradHi
  rw [hr, hL]
  simp only [Pi.add_apply]
  ring

end Parisi.MomentBound.Proofs
