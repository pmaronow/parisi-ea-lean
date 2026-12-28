module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Filter Topology

public theorem StIpFatou : Parisi.StIpFatouStatement := by
  intro Ω _ ν U V A hU0 hU hV

  have hA : 0 ≤ A := by
    have h0 : 0 ≤ ∫ x, U 0 x ∂ν := integral_nonneg (fun x => hU0 0 x)
    exact le_trans h0 (hU 0).2

  have hVnn : ∀ᵐ x ∂ν, 0 ≤ V x := by
    filter_upwards [hV] with x hx
    exact ge_of_tendsto' hx (fun n => hU0 n x)

  have hVmeas : AEStronglyMeasurable V ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hU n).1.aestronglyMeasurable) hV

  have hlim : ∀ᵐ x ∂ν,
      Tendsto (fun n => ENNReal.ofReal (U n x)) atTop (𝓝 (ENNReal.ofReal (V x))) := by
    filter_upwards [hV] with x hx
    exact (ENNReal.continuous_ofReal.tendsto _).comp hx

  have hfin : ∫⁻ x, ENNReal.ofReal (V x) ∂ν ≤ ENNReal.ofReal A := by
    calc ∫⁻ x, ENNReal.ofReal (V x) ∂ν
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (U n x)) atTop ∂ν := by
          apply lintegral_congr_ae
          filter_upwards [hlim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (U n x) ∂ν) atTop :=
          lintegral_liminf_le' (fun n => (hU n).1.aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal A := by
          apply liminf_le_of_frequently_le'
          apply Frequently.of_forall
          intro n
          rw [← ofReal_integral_eq_lintegral_ofReal (hU n).1
            (Eventually.of_forall (fun x => hU0 n x))]
          exact ENNReal.ofReal_le_ofReal (hU n).2

  have hVint : Integrable V ν := by
    refine ⟨hVmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hVnn]
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  refine ⟨hVint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hA, ofReal_integral_eq_lintegral_ofReal hVint hVnn]
  exact hfin

end Parisi.SingleTransfer.Proofs
