module
public import Parisi.Permutations.Statements.Average

namespace Parisi.Permutations.Proofs

open Parisi

private theorem exists_perm_map {V : Type} [DecidableEq V] (i j u v : V)
    (hij : i ≠ j) (huv : u ≠ v) :
    ∃ τ : Equiv.Perm V, τ i = u ∧ τ j = v := by
  let a : Equiv.Perm V := Equiv.swap i u
  have hai : a i = u := Equiv.swap_apply_left i u
  have haj : a j ≠ u := by
    rw [← hai]
    exact (Equiv.injective a).ne hij.symm
  let b : Equiv.Perm V := Equiv.swap (a j) v
  have hbu : b u = u := Equiv.swap_apply_of_ne_of_ne (Ne.symm haj) huv
  have hbaj : b (a j) = v := Equiv.swap_apply_left (a j) v
  refine ⟨a.trans b, ?_, ?_⟩
  · rw [Equiv.trans_apply, hai, hbu]
  · rw [Equiv.trans_apply, hbaj]

private theorem perm_sum_orbit {V : Type} [Fintype V] [DecidableEq V] (K : Profile V)
    (i j u v : V) (hij : i ≠ j) (huv : u ≠ v) :
    ∑ π : Equiv.Perm V, K (π u) (π v) = ∑ π : Equiv.Perm V, K (π i) (π j) := by
  obtain ⟨τ, hi, hj⟩ := exists_perm_map i j u v hij huv
  have hrw : ∀ π : Equiv.Perm V, K (π u) (π v) = K ((π * τ) i) ((π * τ) j) := by
    intro π
    simp only [Equiv.Perm.mul_apply, hi, hj]
  simp only [hrw]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun π : Equiv.Perm V => K (π i) (π j))

public theorem PermAverageOrbit : Parisi.PermAverageOrbitStatement := by
  intro V _ _ K i j u v hij huv
  simp only [permAverage, mean, permRelabel]
  rw [perm_sum_orbit K i j u v hij huv]

end Parisi.Permutations.Proofs
