module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem alDiv_diag (p : Parameters) (d : Dim) (L : Side) (k : ℕ)
    (σ : ALSpin d L) (z : ALInput d L) :
    (∑ x : Torus d L, (alFDer p k k σ x z - alFDer p k (k+1) σ x z)) =
      Real.sqrt (delta d) * alHess p k z σ := by
  have key : ∀ x : Torus d L,
      alFDer p k k σ x z - alFDer p k (k+1) σ x z =
        Real.sqrt (delta d) * alRowH p k σ x z := by
    intro x
    have h1 : k ≤ k := le_refl k
    have h2 : ¬ (k + 1 ≤ k) := by omega
    unfold alFDer
    simp only [h1, h2, ↓reduceIte, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => key x), ← Finset.mul_sum]
  rfl

private theorem alDiv_succ (p : Parameters) (d : Dim) (L : Side) (k j : ℕ)
    (h : j + 1 = k) (σ : ALSpin d L) (z : ALInput d L) :
    (∑ x : Torus d L, (alFDer p j k σ x z - alFDer p j (k+1) σ x z)) = 0 := by
  have hk1 : ¬ k ≤ j := by omega
  have hk2 : ¬ k + 1 ≤ j := by omega
  refine Finset.sum_eq_zero (fun x _ => ?_)
  unfold alFDer
  simp only [hk1, hk2, ↓reduceIte, sub_zero]

public theorem ALDiv : Parisi.ALDivStatement := by
  unfold Parisi.ALDivStatement Parisi.alDiv
  intro p d L k j hv σ z
  unfold Parisi.alValid at hv
  obtain ⟨_, h | h⟩ := hv
  · have hne : ¬ j = k := by omega
    simp only [hne, ↓reduceIte, zero_mul]
    exact alDiv_succ p d L k j h σ z
  · rw [h]
    simp only [↓reduceIte]
    exact alDiv_diag p d L k σ z

end Parisi.AuxLevel.Proofs
