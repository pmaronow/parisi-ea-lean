module
public import Parisi.SwapRemainder.Statements.OddTail

namespace Parisi.SwapRemainder.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private abbrev sRoddSw (b s y : Parisi.Torus d L) (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.Config d L :=
  fun i => σ i ∘ Equiv.swap (y + b) (y + b + s)

private theorem sRodd_first_eq (N : Parisi.Spatial.Node d L) (F : Parisi.Spatial.Field d L)
    (b s : Parisi.Torus d L) (hA : Parisi.Spatial.antisymmetric N.input b s)
    (σ : Parisi.Spatial.Config d L) (y : Parisi.Torus d L) :
    Parisi.Spatial.oneSwap b s y (fun τ => Parisi.sROddU N F τ y) σ =
      ∑ x, Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ *
        Parisi.Spatial.column N.chain b s σ x y * (-N.input.value σ y) := by
  have hψ : N.input.value (sRoddSw b s y σ) y = -N.input.value σ y := hA y σ
  show ∑ x, F (sRoddSw b s y σ) x *
      Parisi.Spatial.matrix N.chain (sRoddSw b s y σ) false x y *
      N.input.value (sRoddSw b s y σ) y = _
  rw [hψ]
  exact Finset.sum_congr rfl fun x _ => rfl

private theorem sRodd_diff_eq (N : Parisi.Spatial.Node d L) (F : Parisi.Spatial.Field d L)
    (b s : Parisi.Torus d L) (hA : Parisi.Spatial.antisymmetric N.input b s)
    (σ : Parisi.Spatial.Config d L) (y : Parisi.Torus d L) :
    Parisi.Spatial.oneSwap b s y (fun τ => Parisi.sROddU N F τ y) σ -
        Parisi.sROddW N F b s σ y =
      N.input.value σ y * ∑ x, Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ) := by
  rw [sRodd_first_eq N F b s hA σ y]
  have hW : Parisi.sROddW N F b s σ y =
      -N.input.value σ y * ∑ z, Parisi.Spatial.column N.chain b s σ z y * F σ z := rfl
  rw [hW]
  have h1 : ∑ x, Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ *
        Parisi.Spatial.column N.chain b s σ x y * (-N.input.value σ y) =
      -N.input.value σ y * ∑ x, Parisi.Spatial.column N.chain b s σ x y *
        Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x, Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ) =
      ∑ x, Parisi.Spatial.column N.chain b s σ x y * F σ x -
        ∑ x, Parisi.Spatial.column N.chain b s σ x y *
          Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem sRodd_gap_eq_abs (N : Parisi.Spatial.Node d L) (F : Parisi.Spatial.Field d L)
    (b s : Parisi.Torus d L) (hA : Parisi.Spatial.antisymmetric N.input b s)
    (σ : Parisi.Spatial.Config d L) (y : Parisi.Torus d L) :
    Parisi.sROddGap (Parisi.sROddU N F) (Parisi.sROddW N F b s) b s σ y =
      |N.input.value σ y| * |∑ x, Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ)| := by
  show |Parisi.Spatial.oneSwap b s y (fun τ => Parisi.sROddU N F τ y) σ -
      Parisi.sROddW N F b s σ y| = _
  rw [sRodd_diff_eq N F b s hA σ y, abs_mul]

private theorem sRodd_gap_le (N : Parisi.Spatial.Node d L) (F : Parisi.Spatial.Field d L)
    (b s : Parisi.Torus d L) (hA : Parisi.Spatial.antisymmetric N.input b s)
    (σ : Parisi.Spatial.Config d L) (hu : ∀ y, |N.input.value σ y| ≤ 1)
    (y : Parisi.Torus d L) :
    Parisi.sROddGap (Parisi.sROddU N F) (Parisi.sROddW N F b s) b s σ y ≤
      ∑ x, |Parisi.Spatial.column N.chain b s σ x y| *
        |F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ| := by
  rw [sRodd_gap_eq_abs N F b s hA σ y]
  calc |N.input.value σ y| * |∑ x, Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ)|
      ≤ 1 * |∑ x, Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ)| :=
        mul_le_mul_of_nonneg_right (hu y) (abs_nonneg _)
    _ = |∑ x, Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ)| := one_mul _
    _ ≤ ∑ x, |Parisi.Spatial.column N.chain b s σ x y *
        (F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |Parisi.Spatial.column N.chain b s σ x y| *
        |F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ| :=
        Finset.sum_congr rfl fun x _ => abs_mul _ _

public theorem SROddGap : Parisi.SROddGapStatement := by
  unfold Parisi.SROddGapStatement
  intro d L N F b s σ hA hu
  calc ∑ y, Parisi.sROddGap (Parisi.sROddU N F) (Parisi.sROddW N F b s) b s σ y
      ≤ ∑ y, ∑ x, |Parisi.Spatial.column N.chain b s σ x y| *
          |F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ| :=
        Finset.sum_le_sum fun y _ => sRodd_gap_le N F b s hA σ hu y
    _ = ∑ x, ∑ y, |Parisi.Spatial.column N.chain b s σ x y| *
          |F σ x - Parisi.Spatial.oneSwap b s y (fun τ => F τ x) σ| := Finset.sum_comm
    _ = Parisi.sROddRowSum (Parisi.Spatial.column N.chain b s σ) F b s σ := rfl

end Parisi.SwapRemainder.Proofs
