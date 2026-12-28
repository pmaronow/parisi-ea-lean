module
public import Parisi.ExchangeScore.Statements.Results

namespace Parisi.ExchangeScore.Proofs

open Parisi

private theorem xsrm_torusDist_add_left {d : Dim} {L : Side} (x z w : Torus d L) :
    torusDist (x + z) (x + w) = torusDist z w := by
  unfold torusDist
  simp only [Pi.add_apply, add_sub_add_left_eq_sub]

private theorem xsrm_torusK_add_left {d : Dim} {L : Side} (x z y : Torus d L) :
    torusK d L (x + z) (x + y) = torusK d L z y := by
  unfold torusK
  rw [xsrm_torusDist_add_left]

private theorem xsrm_act_translate {d : Dim} {L : Side} (x z : Torus d L)
    (g : Torus d L → ℝ) :
    Parisi.Spatial.act (torusK d L) (fun y => g (x + y)) z =
      Parisi.Spatial.act (torusK d L) g (x + z) := by
  unfold Parisi.Spatial.act
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_addLeft, xsrm_torusK_add_left]

private theorem xsrm_row_apply {d : Dim} {L : Side} (s : Torus d L)
    (σ : Parisi.Spatial.Config d L) (y : Torus d L) :
    Parisi.Spatial.row s 0 1 σ y =
      (Parisi.Spatial.act (torusK d L) (u σ 0 1) y
          - Parisi.Spatial.act (torusK d L) (u σ 0 1) (y + s))
        + torusK d L 0 s * (u σ 0 1 y - u σ 0 1 (y + s)) := rfl

private theorem xsrm_row_congr {d : Dim} {L : Side} (s : Torus d L)
    (σ τ : Parisi.Spatial.Config d L) (h : u σ 0 1 = u τ 0 1) :
    Parisi.Spatial.row s 0 1 σ = Parisi.Spatial.row s 0 1 τ := by
  funext y
  rw [xsrm_row_apply, xsrm_row_apply, h]

private theorem xsrm_first_two {d : Dim} {L : Side} (s : Torus d L) (m : ℕ) :
    Parisi.Spatial.First 2
      (fun σ : Parisi.Spatial.Config d L => |Parisi.Spatial.row s 0 1 σ 0| ^ (2 * m)) := by
  intro σ τ h
  have h0 : σ 0 = τ 0 := h 0 (by norm_num)
  have h1 : σ 1 = τ 1 := h 1 (by norm_num)
  have hu : u σ 0 1 = u τ 0 1 := by
    funext y
    unfold u
    rw [h0, h1]
  show |Parisi.Spatial.row s 0 1 σ 0| ^ (2 * m) = |Parisi.Spatial.row s 0 1 τ 0| ^ (2 * m)
  rw [xsrm_row_congr s σ τ hu]

private theorem xsrm_row_move {d : Dim} {L : Side} (s x : Torus d L)
    (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.row s 0 1 (Parisi.Spatial.move σ x) 0 =
      Parisi.Spatial.row s 0 1 σ x := by
  have hu : u (Parisi.Spatial.move σ x) 0 1 = fun y => u σ 0 1 (x + y) := rfl
  have h1 := xsrm_act_translate x 0 (u σ 0 1)
  have h2 := xsrm_act_translate x (0 + s) (u σ 0 1)
  rw [xsrm_row_apply, xsrm_row_apply, hu]
  simp only [add_zero, zero_add] at h1 h2 ⊢
  rw [h1, h2]

public theorem XsRowMove : Parisi.XsRowMoveStatement := by
  unfold Parisi.XsRowMoveStatement
  intro d L x s m
  exact ⟨fun z w => xsrm_torusDist_add_left x z w,
    xsrm_first_two s m,
    fun σ => xsrm_row_move s x σ⟩

end Parisi.ExchangeScore.Proofs
