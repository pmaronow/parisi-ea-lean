module
public import Parisi.Profile.Statements.Addition

namespace Parisi.Profile.Proofs

open Parisi Parisi.Local

private theorem profileSpinSum_sum_comp (V : Type) [Fintype V] [DecidableEq V] (i : V)
    (hb : Function.Bijective (profileExtend i)) (H : Spin V → ℝ) :
    Parisi.partition H =
      ∑ x : Spin (Outside i) × Bool, Real.exp (H (profileExtend i x)) :=
  ((Equiv.ofBijective (profileExtend i) hb).sum_comp (fun σ => Real.exp (H σ))).symm

private theorem profileSpinSum_pair (D Y : ℝ) :
    Real.exp (D + Parisi.sign true * Y) + Real.exp (D + Parisi.sign false * Y) =
      Real.exp D * (2 * Real.cosh Y) := by
  have hT : Parisi.sign true = 1 := by simp [Parisi.sign]
  have hF : Parisi.sign false = -1 := by simp [Parisi.sign]
  rw [hT, hF, Real.cosh_eq, one_mul, neg_one_mul, Real.exp_add, Real.exp_add]
  ring

public theorem profileSpinSum : Parisi.profileSpinSumStatement := by
  intro V _ _ i hb H D Y hH
  rw [profileSpinSum_sum_comp V i hb H, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Fintype.sum_bool, hH τ true, hH τ false]
  exact profileSpinSum_pair (D τ) (Y τ)

end Parisi.Profile.Proofs
