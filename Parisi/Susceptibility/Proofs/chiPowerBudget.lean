module
public import Parisi.Susceptibility.Statements.Estimates

namespace Parisi.Susceptibility.Proofs

open Filter

private theorem chiPowerBudget_nat (b c B : ℝ) (hb : 1 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, B ≤ b ^ n * c := by
  have h1 : Tendsto (fun n : ℕ => b ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb
  have h2 : ∀ᶠ n : ℕ in atTop, B / c ≤ b ^ n :=
    h1.eventually_ge_atTop (B / c)
  filter_upwards [h2] with n hn
  exact (div_le_iff₀ hc).mp hn

private theorem chiPowerBudget_pnat (b c B : ℝ) (hb : 1 < b) (hc : 0 < c) :
    ∀ᶠ d : ℕ+ in atTop, B ≤ b ^ d.val * c :=
  tendsto_PNat_val_atTop_atTop.eventually (chiPowerBudget_nat b c B hb hc)

public theorem chiPowerBudget : Parisi.chiPowerBudgetStatement := by
  intro b c B hb hc
  exact chiPowerBudget_pnat b c B hb hc

end Parisi.Susceptibility.Proofs
