module
public import Parisi.StarGeometry.Statements.Rates

namespace Parisi.StarGeometry.Proofs

open Filter Topology

private lemma tendsto_pnat_real_atTop :
    Tendsto (fun d : ℕ+ => ((d.val : ℕ) : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop

private lemma tendsto_log_pnat_atTop :
    Tendsto (fun d : ℕ+ => Real.log ((d.val : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_pnat_real_atTop

private lemma tendsto_rpow_log_pnat_atTop :
    Tendsto (fun d : ℕ+ => Real.rpow (Real.log ((d.val : ℕ) : ℝ)) (1/10 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp tendsto_log_pnat_atTop

public theorem sgLogLarge : Parisi.sgLogLargeStatement := by
  intro C
  filter_upwards [tendsto_atTop.1 tendsto_log_pnat_atTop 1,
    tendsto_atTop.1 tendsto_rpow_log_pnat_atTop (6 * C)] with d h1 h2
  exact ⟨h1, h2⟩

end Parisi.StarGeometry.Proofs
