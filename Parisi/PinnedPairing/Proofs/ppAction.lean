module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

private theorem matrix_move_eq (d : Parisi.Dim) (L : Parisi.Side) (J : Parisi.Spatial.Chain d L)
    (r : Parisi.Torus d L)
    (hrefl : ∀ (σ : Parisi.Spatial.Config d L) (x y : Parisi.Torus d L) (a : Parisi.Torus d L),
      Parisi.Spatial.matrix J (Parisi.Spatial.flipped σ a) false x y
        = Parisi.Spatial.matrix J σ false (a - r - x) (a - r - y))
    (σ : Parisi.Spatial.Config d L) (a x y : Parisi.Torus d L) :
    Parisi.Spatial.matrix J (Parisi.Spatial.move σ a) false x y
      = Parisi.Spatial.matrix J σ false (a + x) (a + y) := by
  have hm : Parisi.Spatial.move σ a = Parisi.Spatial.flipped (Parisi.Spatial.flipped σ a) 0 := by
    funext i z
    simp only [Parisi.Spatial.move, Parisi.Spatial.flipped]
    congr 1
    abel
  have e1 : a - r - (0 - r - x) = a + x := by abel
  have e2 : a - r - (0 - r - y) = a + y := by abel
  rw [hm, hrefl (Parisi.Spatial.flipped σ a) x y 0, hrefl σ (0 - r - x) (0 - r - y) a, e1, e2]

public theorem ppAction : Parisi.ppActionStatement := by
  unfold Parisi.ppActionStatement
  intro d L J r n R Y hF hJ hmat hY
  have H := hF.2 J r n R hJ
  dsimp only at H
  obtain ⟨hrefl, -⟩ := H
  unfold Parisi.ppCov at hY ⊢
  obtain ⟨hFirst, hCov⟩ := hY
  refine ⟨?_, ?_⟩
  · intro x σ τ h
    have hY' : Y σ = Y τ := funext fun y => hFirst y σ τ h
    show Parisi.Spatial.act (Parisi.Spatial.matrix J σ false) (Y σ) x
      = Parisi.Spatial.act (Parisi.Spatial.matrix J τ false) (Y τ) x
    rw [hmat σ τ h, hY']
  · intro σ a x
    show (∑ y, Parisi.Spatial.matrix J (Parisi.Spatial.move σ a) false x y * Y (Parisi.Spatial.move σ a) y)
      = ∑ y, Parisi.Spatial.matrix J σ false (a + x) y * Y σ y
    have hs : ∑ y, Parisi.Spatial.matrix J (Parisi.Spatial.move σ a) false x y * Y (Parisi.Spatial.move σ a) y
        = ∑ y, Parisi.Spatial.matrix J σ false (a + x) (a + y) * Y σ (a + y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [matrix_move_eq d L J r hrefl σ a x y, hCov σ a y]
    rw [hs]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun y => rfl)

end Parisi.PinnedPairing.Proofs
