module
public import Parisi.ProfileLimit.Statements.Uniform

namespace Parisi.ProfileLimit.Proofs

open Filter Topology

private lemma succPNat_val_cast_tendsto :
    Tendsto (fun k : ℕ => ((k.succPNat.val : ℕ) : ℝ)) atTop atTop := by
  have h : (fun k : ℕ => ((k.succPNat.val : ℕ) : ℝ)) = (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) := by
    funext k
    rw [Nat.succPNat_coe]
  rw [h]
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

public theorem plimThinLimit : Parisi.plimThinLimitStatement := by
  unfold Parisi.plimThinLimitStatement
  have h2 : Tendsto (fun k : ℕ => 2 * ((k.succPNat.val : ℕ) : ℝ)) atTop atTop :=
    succPNat_val_cast_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h3 : Tendsto (fun k : ℕ => (2 * ((k.succPNat.val : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    h2.inv_tendsto_atTop
  refine Tendsto.congr (fun k => ?_) h3
  simp only [one_div]

end Parisi.ProfileLimit.Proofs
