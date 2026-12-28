module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

open Parisi Parisi.Spatial

private lemma sgS_slot0 {d : Dim} {L : Side} {σ τ : Config d L}
    (h : ∀ i < 2, σ i = τ i) : σ 0 = τ 0 :=
  h 0 (by norm_num)

private lemma sgS_slot1 {d : Dim} {L : Side} {σ τ : Config d L}
    (h : ∀ i < 2, σ i = τ i) : σ 1 = τ 1 :=
  h 1 (by norm_num)

private lemma sgS_u {d : Dim} {L : Side} {σ τ : Config d L}
    (h : ∀ i < 2, σ i = τ i) : Parisi.u σ 0 1 = Parisi.u τ 0 1 := by
  have h0 := sgS_slot0 h
  have h1 := sgS_slot1 h
  funext x
  simp only [Parisi.u, h0, h1]

private lemma sgS_grad {d : Dim} {L : Side} {σ τ : Config d L}
    (h : ∀ i < 2, σ i = τ i) : grad d L σ = grad d L τ := by
  have hu := sgS_u h
  show diff (unit d L) (act (torusK d L) (Parisi.u σ 0 1)) =
    diff (unit d L) (act (torusK d L) (Parisi.u τ 0 1))
  rw [hu]

public theorem sgSlots : Parisi.sgSlotsStatement := by
  unfold Parisi.sgSlotsStatement Parisi.Spatial.First
  intro d L k T
  refine ⟨fun σ τ h => ?_, fun σ τ h => ?_⟩
  · show (grad d L σ 0) ^ k = (grad d L τ 0) ^ k
    rw [congrFun (sgS_grad h) 0]
  · simp only [Parisi.sgPair, sgS_slot0 h, sgS_slot1 h]

end Parisi.StarGeometry.Proofs
