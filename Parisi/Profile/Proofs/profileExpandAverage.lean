module
public import Parisi.Profile.Statements.Traces

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma weighted_expand {V : Type} [Fintype V] (w : V → ℝ) (F : (ℕ → Parisi.Spin V) → ℝ)
    (σ : ℕ → Parisi.Spin V) :
    F σ * Parisi.weighted w σ 0 1 = ∑ j, w j * (F σ * Parisi.u σ 0 1 j) := by
  unfold Parisi.weighted
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma weighted_continuous {V : Type} [Fintype V] (w : V → ℝ)
    (hu : ∀ i : V, Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 i)) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.weighted w σ 0 1) := by
  unfold Parisi.weighted
  exact continuous_finsetSum _ (fun x _ => continuous_const.mul (hu x))

public theorem profileExpandAverage : Parisi.profileExpandAverageStatement := by
  unfold Parisi.profileExpandAverageStatement
  intro V _ P w F hF hu hsample
  have hW := weighted_continuous w hu
  have hprod : Continuous (fun σ : ℕ → Parisi.Spin V => F σ * Parisi.weighted w σ 0 1) :=
    hF.mul hW
  have hcj : ∀ j : V, Continuous (fun σ : ℕ → Parisi.Spin V => F σ * Parisi.u σ 0 1 j) :=
    fun j => hF.mul (hu j)
  rw [← (hsample _ hprod).2]
  simp only [weighted_expand w F]
  rw [integral_finsetSum _ (fun j _ => ((hsample _ (hcj j)).1).const_mul (w j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (hsample _ (hcj j)).2]

end Parisi.Profile.Proofs
