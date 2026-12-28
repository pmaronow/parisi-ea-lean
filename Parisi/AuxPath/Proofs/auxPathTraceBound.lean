module
public import Parisi.AuxPath.Statements.Levels

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial

private lemma complement_rows_nonneg {d : Dim} {L : Side} (M : Mat d L)
    (hM : ∀ v : Vec d L, 0 ≤ ip v (act M v)) (σ : Spin (Torus d L)) :
    0 ≤ ∑ i : Torus d L,
      ip (signedVec σ (fun l => identity d L i l - centered d L i l))
        (act M (signedVec σ (fun l => identity d L i l - centered d L i l))) :=
  Finset.sum_nonneg fun _ _ => hM _

private lemma diag_trace_le {d : Dim} {L : Side} (M : Mat d L) (hD : ∀ i, M i i ≤ 1) :
    ∑ i : Torus d L, M i i ≤ (Fintype.card (Torus d L) : ℝ) := by
  calc ∑ i : Torus d L, M i i ≤ ∑ _i : Torus d L, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => hD i
    _ = (Fintype.card (Torus d L) : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ]

public theorem auxPathTraceBound : Parisi.auxPathTraceBoundStatement := by
  unfold Parisi.auxPathTraceBoundStatement
  intro hComp d L hSpec M hM hD σ
  have hC : (∑ i : Torus d L, M i i) - projectedTrace σ M
      = ∑ i : Torus d L,
          ip (signedVec σ (fun l => identity d L i l - centered d L i l))
            (act M (signedVec σ (fun l => identity d L i l - centered d L i l))) :=
    hComp d L hSpec M σ
  have hN := complement_rows_nonneg M hM σ
  have hS := diag_trace_le M hD
  linarith

end Parisi.AuxPath.Proofs
