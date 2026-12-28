module
public import Parisi.Permutations.Statements.Average

namespace Parisi.Permutations.Proofs

open Parisi

private lemma exists_pair_of_edge {V : Type} (e : Edge V) :
    ∃ i j : V, e.val = Sym2.mk i j :=
  Sym2.ind (f := fun x : Sym2 V => ∃ i j : V, x = Sym2.mk i j)
    (fun i j => ⟨i, j, rfl⟩) e.val

private lemma edgeEntry_of_mk {V : Type} (e : Edge V) (i j : V) (h : e.val = Sym2.mk i j)
    (L : Profile V) : edgeEntry L e = (L i j + L j i) / 2 := by
  unfold edgeEntry
  rw [h]
  rfl

private lemma sum_orientations {V : Type} [Fintype V] [DecidableEq V] (t : ℝ) (K : Profile V)
    (i j : V) :
    ∑ π : Equiv.Perm V, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
        (t * ((K (π i) (π j) + K (π j) (π i)) / 2)) =
      (t * (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ / 2) * (∑ π : Equiv.Perm V, K (π i) (π j)) +
      (t * (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ / 2) * (∑ π : Equiv.Perm V, K (π j) (π i)) := by
  have hpt : ∀ π : Equiv.Perm V,
      (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (t * ((K (π i) (π j) + K (π j) (π i)) / 2)) =
        (t * (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ / 2) * K (π i) (π j) +
        (t * (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ / 2) * K (π j) (π i) := fun π => by ring
  rw [Finset.sum_congr rfl (fun π _ => hpt π), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

public theorem PermAverageBonds : Parisi.PermAverageBondsStatement := by
  intro p V _ _ K
  funext e
  obtain ⟨i, j, h⟩ := exists_pair_of_edge e
  have hsum := sum_orientations p.t K i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permBonds,
    edgeEntry_of_mk e i j h]
  simp only [permAverage, mean, permRelabel]
  rw [hsum]
  ring

end Parisi.Permutations.Proofs
