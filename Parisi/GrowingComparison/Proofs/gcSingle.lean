module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma mul_identity_right_gc (M : Parisi.Spatial.Mat d L) :
    Parisi.Spatial.mul M (Parisi.Spatial.identity d L) = M := by
  funext x y
  unfold Parisi.Spatial.mul Parisi.Spatial.identity
  simp [mul_ite]

private lemma matrix_single_conv_gc (s : Torus d L) (σ : Config d L) :
    Parisi.Spatial.matrix [Parisi.Spatial.Factor.conv s] σ = Parisi.Spatial.convolve s := by
  unfold Parisi.Spatial.matrix
  simp only [List.foldr_cons, List.foldr_nil, Parisi.Spatial.factorValue]
  exact mul_identity_right_gc _

public theorem gcSingle : Parisi.gcSingleStatement := by
  unfold Parisi.gcSingleStatement
  intro d L F ψ hψ σ x
  have hM : Parisi.Spatial.matrix [Parisi.Spatial.Factor.conv (0 : Torus d L)] σ
      = Parisi.Spatial.convolve (0 : Torus d L) :=
    matrix_single_conv_gc (0 : Torus d L) σ
  simp only [Parisi.Spatial.applyChain, Parisi.Spatial.act]
  rw [hM, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← hψ σ y]
  ring

end Parisi.GrowingComparison.Proofs
