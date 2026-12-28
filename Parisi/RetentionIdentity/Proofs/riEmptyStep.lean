module
public import Parisi.RetentionIdentity.Statements.Finite

namespace Parisi.RetentionIdentity.Proofs

private theorem features_isEmpty_of_isEmpty (V : Type) [IsEmpty V] :
    IsEmpty (Parisi.Features V) := by
  refine ⟨fun x => ?_⟩
  rcases x with v | e
  · exact isEmptyElim v
  · induction e.1 using Sym2.ind with
    | _ a b => exact isEmptyElim a

private theorem profileEnergy_eq_zero_of_isEmpty (V : Type) [Fintype V] [DecidableEq V]
    [IsEmpty V] (p : Parisi.Parameters) (K : Parisi.Profile V) (z : Parisi.Noise V)
    (σ : Parisi.Spin V) : Parisi.profileEnergy p K z σ = 0 := by
  have := features_isEmpty_of_isEmpty V
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  exact Finset.sum_of_isEmpty _

private theorem partition_eq_one_of_isEmpty (V : Type) [Fintype V] [DecidableEq V]
    [IsEmpty V] (H : Parisi.Spin V → ℝ) (hH : ∀ σ, H σ = 0) :
    Parisi.partition H = 1 := by
  unfold Parisi.partition
  rw [Fintype.sum_unique, hH, Real.exp_zero]

public theorem riEmptyStep : Parisi.riEmptyStepStatement := by
  unfold Parisi.riEmptyStepStatement Parisi.riEmptyStatement
  intro _hSpin V _ _ _ p K
  have hpart : ∀ z : Parisi.Noise V,
      Parisi.partition (Parisi.profileEnergy p K z) = 1 := fun z =>
    partition_eq_one_of_isEmpty V _ (fun σ => profileEnergy_eq_zero_of_isEmpty V p K z σ)
  unfold Parisi.riD
  simp only [hpart, Real.log_one, MeasureTheory.integral_zero]

end Parisi.RetentionIdentity.Proofs
