module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

private theorem flipped_move_neg {d : Dim} {L : Side} (σ : Config d L) (r y : Torus d L) :
    flipped (move σ (-(y + y))) (y + y + r) = flipped σ r := by
  funext i z
  simp only [flipped, move]
  congr 1
  abel

public theorem ppOddAction : Parisi.ppOddActionStatement := by
  unfold Parisi.ppOddActionStatement
  intro d L J r n R Y hF hOK hY hOdd σ
  have hflip : ∀ (τ : Config d L) (x y a : Torus d L),
      matrix J (flipped τ a) false x y = matrix J τ false (a - r - x) (a - r - y) :=
    (hF.2 J r n R hOK).1
  have htr : ∀ (τ : Config d L) (a x : Torus d L), Y (move τ a) x = Y τ (a + x) := hY.2
  have hodd : ∀ y : Torus d L, Y (flipped σ r) y = -Y σ (-y) := by
    intro y
    have h1 : Y (flipped (move σ (-(y + y))) (y + y + r)) y = -Y (move σ (-(y + y))) y :=
      hOdd _ _
    rw [flipped_move_neg, htr, show -(y + y) + y = -y by abel] at h1
    exact h1
  have hM : ∀ y : Torus d L, matrix J (flipped σ r) false 0 y = matrix J σ false 0 (-y) := by
    intro y
    rw [hflip σ 0 y r]
    simp only [sub_self, zero_sub]
  have hre : ∑ y, matrix J σ false 0 (-y) * Y σ (-y) = ∑ y, matrix J σ false 0 y * Y σ y :=
    Equiv.sum_comp (Equiv.neg (Torus d L)) (fun y => matrix J σ false 0 y * Y σ y)
  simp only [applyChain, act, hM, hodd, mul_neg, Finset.sum_neg_distrib, hre]

end Parisi.PinnedPairing.Proofs
