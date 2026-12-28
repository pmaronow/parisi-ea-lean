module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

open Parisi.Local

private theorem nfCS_row (V : Type) [Fintype V] (K : Parisi.Profile V) (t : ℝ) (u : V → ℝ)
    (i : V) :
    ∑ j, t * K i j * u i = t * (u i * row K i) := by
  unfold row
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

public theorem nfChargeSum : Parisi.nfChargeSumStatement := by
  intro V _ K hK t q u
  have hsym : ∀ i j, K i j = K j i := hK.1
  have hexp : ∀ i j, t * K i j * (q + u i + u j)
      = t * q * K i j + t * K i j * u i + t * K i j * u j := fun i j => by ring
  have hA : ∑ i, ∑ j, t * q * K i j = t * q * ∑ i, row K i := by
    simp only [row, Finset.mul_sum]
  have hB : ∑ i, ∑ j, t * K i j * u i = t * ∑ i, u i * row K i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => nfCS_row V K t u i
  have hC : ∑ i, ∑ j, t * K i j * u j = t * ∑ i, u i * row K i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := nfCS_row V K t u j
    rw [← hj]
    exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]
  simp only [hexp, Finset.sum_add_distrib]
  rw [hA, hB, hC]
  ring

end Parisi.NearFull.Proofs
