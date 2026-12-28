module
public import Parisi.ProfileLimit.Statements.Uniform

namespace Parisi.ProfileLimit.Proofs

open Filter

private lemma tendsto_three_pow_succ :
    Tendsto (fun k : ℕ => 3 ^ (k + 1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 3)).comp
    (Filter.tendsto_add_atTop_nat 1)

public theorem plimCardLimit : Parisi.plimCardLimitStatement := by
  intro L hL
  refine Filter.tendsto_atTop_mono (fun k => ?_) tendsto_three_pow_succ
  rw [hL k.succPNat]
  exact pow_le_pow_left₀ (Nat.zero_le 3) (L k.succPNat).property _

end Parisi.ProfileLimit.Proofs
