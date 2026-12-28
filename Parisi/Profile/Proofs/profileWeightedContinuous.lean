module
public import Parisi.Profile.Statements.Traces

namespace Parisi.Profile.Proofs

private theorem coord_sign_continuous {V : Type} (n : ℕ) (x : V) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.sign (σ n x)) := by
  have h1 : Continuous (fun σ : ℕ → Parisi.Spin V => σ n x) :=
    (continuous_apply x).comp (continuous_apply n)
  exact (continuous_of_discreteTopology (f := Parisi.sign)).comp h1

private theorem u_continuous {V : Type} (i : V) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 i) := by
  exact (coord_sign_continuous 0 i).mul (coord_sign_continuous 1 i)

private theorem weighted_continuous {V : Type} [Fintype V] (w : V → ℝ) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.weighted w σ 0 1) := by
  unfold Parisi.weighted
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (u_continuous x)

public theorem profileWeightedContinuous : Parisi.profileWeightedContinuousStatement := by
  unfold Parisi.profileWeightedContinuousStatement
  intro V _ w i
  exact ⟨u_continuous i, weighted_continuous w⟩

end Parisi.Profile.Proofs
