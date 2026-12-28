module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

open Parisi Spatial Contracts

private lemma gcLeft_width (d : Dim) (L : Side) : (gcLeft d L).width = 1 := rfl

private lemma gcNode_width (d : Dim) (L : Side) : (gcNode d L).width = 1 := rfl

private lemma gcNode_len (d : Dim) (L : Side) : Spatial.len (gcNode d L).chain = 1 := rfl

private lemma chainOK_gcNode (d : Dim) (L : Side) (r : Torus d L) (n R : ℕ) :
    Spatial.chainOK (gcNode d L).chain r n R := by
  unfold Spatial.chainOK
  intro C hC
  simp [gcNode] at hC

public theorem gcNodeInput : Parisi.gcNodeInputStatement := by
  intro d L B A m hB hE hDir hLeft hRight hOdd
  have hm : 4 ≤ m := by
    have h := hE
    unfold extended regime at h
    exact h.1.2.1
  have hrad : radius (unit d L) ≤ 2 := by
    have h : radius (unit d L) = 1 := by
      unfold gcDirection at hDir
      exact hDir.2.1
    omega
  have hOK : Spatial.Node.OK (gcNode d L) (unit d L) 2 2 2 := by
    unfold Spatial.Node.OK
    refine ⟨chainOK_gcNode d L _ _ _, hRight, hOdd, ?_⟩
    have := gcNode_width d L
    omega
  unfold Spatial.pinInput
  refine ⟨hB, hE, hrad, hLeft, hOK, ?_, ?_, ?_⟩
  · have h1 := gcLeft_width d L
    have h2 := gcNode_width d L
    omega
  · have := gcNode_len d L
    omega
  · have := gcNode_len d L
    omega

end Parisi.GrowingComparison.Proofs
