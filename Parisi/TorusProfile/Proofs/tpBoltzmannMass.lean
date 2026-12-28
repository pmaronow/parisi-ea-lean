module
public import Parisi.TorusProfile.Statements.Translation

namespace Parisi.TorusProfile.Proofs

private theorem partition_eq_of_bijective {V : Type} [Fintype V] [DecidableEq V]
    (S : Parisi.Spin V → Parisi.Spin V) (hS : Function.Bijective S)
    (H H' : Parisi.Spin V → ℝ) (hH : ∀ σ, H' (S σ) = H σ) :
    Parisi.partition H' = Parisi.partition H := by
  have h : ∑ σ, Real.exp (H' (S σ)) = ∑ σ, Real.exp (H' σ) :=
    hS.sum_comp (fun τ => Real.exp (H' τ))
  unfold Parisi.partition
  rw [← h]
  exact Finset.sum_congr rfl (fun σ _ => by rw [hH σ])

public theorem tpBoltzmannMass : Parisi.tpBoltzmannMassStatement := by
  intro V _ _ S hS H H' hH hLeft hRight σ
  have hpart : Parisi.partition H' = Parisi.partition H :=
    partition_eq_of_bijective S hS H H' hH
  rw [hLeft σ, hRight (S σ), hH σ, hpart]

end Parisi.TorusProfile.Proofs
