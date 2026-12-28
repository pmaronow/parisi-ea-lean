module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs
open Parisi

private theorem card_axis_image_le (d : Dim) (L : Side) (f : Axis d → Torus d L) :
    (Finset.univ.image f).card ≤ d.val := by
  calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Axis d)).card :=
        Finset.card_image_le
    _ = d.val := by simp

private theorem card_neighbors_le (d : Dim) (L : Side) (x : Torus d L) :
    (neighbors x).val.card ≤ 2 * d.val := by
  have h := Finset.card_union_le (Finset.univ.image fun i : Axis d => x + axis i)
    (Finset.univ.image fun i : Axis d => x - axis i)
  have h1 := card_axis_image_le d L (fun i : Axis d => x + axis i)
  have h2 := card_axis_image_le d L (fun i : Axis d => x - axis i)
  show ((Finset.univ.image fun i : Axis d => x + axis i) ∪
    (Finset.univ.image fun i : Axis d => x - axis i)).card ≤ 2 * d.val
  omega

private theorem kernel_sum_le (d : Dim) (L : Side) (x : Torus d L)
    (hshell : ∀ y : Torus d L, torusDist x y = 1 → y ∈ (neighbors x).val) :
    (∑ y, torusK d L x y) ≤ 1 := by
  have hpos : (0:ℝ) < 2 * (d.val : ℝ) := by
    have : (0:ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
    linarith
  have hsub : Finset.univ.filter (fun y : Torus d L => torusDist x y = 1) ⊆
      (neighbors x).val := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact hshell y hy.2
  have hcard : (Finset.univ.filter (fun y : Torus d L => torusDist x y = 1)).card ≤
      2 * d.val :=
    (Finset.card_le_card hsub).trans (card_neighbors_le d L x)
  have hcardR : ((Finset.univ.filter (fun y : Torus d L => torusDist x y = 1)).card : ℝ) ≤
      2 * (d.val : ℝ) := by
    exact_mod_cast hcard
  have hsum : (∑ y, torusK d L x y) =
      ∑ y ∈ Finset.univ.filter (fun y : Torus d L => torusDist x y = 1),
        (2 * (d.val : ℝ))⁻¹ := by
    rw [Finset.sum_filter]
    rfl
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.filter (fun y : Torus d L => torusDist x y = 1)).card : ℝ) *
        (2 * (d.val : ℝ))⁻¹
      ≤ (2 * (d.val : ℝ)) * (2 * (d.val : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hcardR (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

public theorem SRScoreKernelFromShell : Parisi.SRScoreKernelFromShellStatement := by
  intro hshell d L x
  exact kernel_sum_le d L x (fun y hy => hshell d L x y hy)

end Parisi.SwapRemainder.Proofs
