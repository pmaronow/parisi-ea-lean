module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial

private lemma chain_nil_of_ends {d : Dim} {L : Side} (J : Chain d L)
    (h : ends J) (h0 : len J = 0) : J = [] := by
  obtain ⟨K, rfl⟩ : ∃ K : Chain d L, J = K.reverse :=
    ⟨J.reverse, (List.reverse_reverse J).symm⟩
  unfold ends at h
  rw [List.reverse_reverse] at h
  cases K with
  | nil => simp
  | cons f K' =>
    cases f with
    | conv a =>
      exfalso
      simp [len] at h0
    | mult C =>
      simp [starts] at h

private lemma sizeSq_nonneg' {d : Dim} {L : Side} (v : Vec d L) : 0 ≤ sizeSq v := by
  unfold sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg (v x)

private lemma identity_act' {d : Dim} {L : Side} (v : Vec d L) :
    act (identity d L) v = v := by
  funext x
  simp [act, identity]

private lemma identity_opBound' {d : Dim} {L : Side} :
    OpBound (identity d L) 3 := by
  unfold OpBound
  refine ⟨by norm_num, fun v => ?_⟩
  rw [identity_act']
  nlinarith [sizeSq_nonneg' v]

private lemma sizeSq_identity_row' {d : Dim} {L : Side} (x : Torus d L) :
    sizeSq (identity d L x) = 1 := by
  have hs : ∀ y : Torus d L, (if x = y then (1:ℝ) else 0) ^ 2 = if x = y then 1 else 0 := by
    intro y
    split_ifs <;> norm_num
  simp only [sizeSq, identity, hs]
  simp

private lemma identity_rowBound' {d : Dim} {L : Side} :
    RowBound (identity d L) 3 := by
  unfold RowBound
  refine ⟨by norm_num, fun x => ?_⟩
  rw [sizeSq_identity_row']
  norm_num

public theorem csEmpty : Parisi.csEmptyStatement := by
  intro d L J b s hends hlen σ
  have hnil : J = [] := chain_nil_of_ends J hends hlen
  subst hnil
  have hcol : column ([] : Chain d L) b s σ = identity d L := by
    funext x y
    rfl
  have hw : w d (len ([] : Chain d L)) = 1 := by
    simp [w, len]
  have hwr : wRow d (len ([] : Chain d L)) = 1 := by
    simp [wRow, len]
  rw [hcol, hw, hwr, mul_one]
  exact ⟨identity_opBound', identity_rowBound'⟩

end Parisi.ColumnSwap.Proofs
