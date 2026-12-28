module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

private theorem tayJSubtract_first_swap {d : Dim} {L : Side} (n : ℕ) (x y : Torus d L)
    (U : Parisi.Spatial.Test d L) (hU : Parisi.Spatial.First n U) :
    Parisi.Spatial.First n (Parisi.Spatial.swapTest x y U) := by
  intro σ τ h
  show U (fun i => σ i ∘ Equiv.swap x y) = U (fun i => τ i ∘ Equiv.swap x y)
  apply hU
  intro i hi
  rw [h i hi]

private theorem tayJSubtract_first_sub {d : Dim} {L : Side} (n : ℕ)
    (U V : Parisi.Spatial.Test d L)
    (hU : Parisi.Spatial.First n U) (hV : Parisi.Spatial.First n V) :
    Parisi.Spatial.First n (fun σ => U σ - V σ) := by
  intro σ τ h
  show U σ - V σ = U τ - V τ
  rw [hU σ τ h, hV σ τ h]

public theorem TayJSubtract : Parisi.TayJSubtractStatement := by
  intro p d L hlin i B x s n U hU
  obtain ⟨E, hE, -⟩ := hlin i B n
  have hS : Parisi.Spatial.First n (Parisi.Spatial.swapTest x (x+s) U) :=
    tayJSubtract_first_swap n x (x+s) U hU
  have hD : Parisi.Spatial.First n (fun σ => U σ - Parisi.Spatial.swapTest x (x+s) U σ) :=
    tayJSubtract_first_sub n U _ hU hS
  have hfun : (fun σ => U σ - Parisi.Spatial.swapTest x (x+s) U σ)
      = U - Parisi.Spatial.swapTest x (x+s) U := rfl
  calc Parisi.Spatial.expect p i B (fun σ => U σ - Parisi.Spatial.swapTest x (x+s) U σ)
      = E (fun σ => U σ - Parisi.Spatial.swapTest x (x+s) U σ) := (hE _ hD).symm
    _ = E U - E (Parisi.Spatial.swapTest x (x+s) U) := by
        rw [hfun, map_sub]
    _ = Parisi.Spatial.expect p i B U
          - Parisi.Spatial.expect p i B (Parisi.Spatial.swapTest x (x+s) U) := by
        rw [hE U hU, hE _ hS]

end Parisi.TaylorExpansion.Proofs
