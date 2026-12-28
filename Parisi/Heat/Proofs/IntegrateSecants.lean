module
public import Parisi.Heat.Statements.Product
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Parisi.Heat.Proofs

open MeasureTheory Filter Set Topology

public theorem IntegrateSecants : Parisi.Heat.IntegrateSecantsStatement := by
  unfold Parisi.Heat.IntegrateSecantsStatement
  intro X _ μ _ F G a ha hint hderiv hdom
  obtain ⟨B, hBint, hB⟩ := hdom

  have hupper : ∀ᶠ u in 𝓝[Ici 0 \ {a}] a, u ∈ Iio (a + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one a))
  have hF_meas : ∀ᶠ u in 𝓝[Ici 0 \ {a}] a,
      AEStronglyMeasurable (fun r => (u - a)⁻¹ • (F u r - F a r)) μ := by
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    exact ((hint u (Set.mem_Ici.mp hu.1)).1.aestronglyMeasurable.sub
      (hint a ha).1.aestronglyMeasurable).const_smul ((u - a)⁻¹ : ℝ)
  have h_bound : ∀ᶠ u in 𝓝[Ici 0 \ {a}] a, ∀ᵐ r ∂μ,
      ‖(u - a)⁻¹ • (F u r - F a r)‖ ≤ B r := by
    filter_upwards [eventually_mem_nhdsWithin, hupper] with u hu hu1
    have hu0 : 0 ≤ u := Set.mem_Ici.mp hu.1
    have hne : u ≠ a := hu.2
    have hpos : 0 < |u - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmem : u ∈ Icc 0 (a + 1) := ⟨hu0, (Set.mem_Iio.mp hu1).le⟩
    filter_upwards [hB] with r hr
    have hle := hr u hmem
    rw [norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |u - a|⁻¹ * |F u r - F a r| ≤ |u - a|⁻¹ * (B r * |u - a|) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = B r := by
          rw [mul_comm (B r), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

  have h_lim : ∀ᵐ r ∂μ, Tendsto (fun u => (u - a)⁻¹ • (F u r - F a r))
      (𝓝[Ici 0 \ {a}] a) (𝓝 (G a r / 2)) := by
    refine Filter.Eventually.of_forall fun r => ?_
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv r)
    exact Tendsto.congr (fun u => slope_def_module (fun x => F x r) a u) h
  have key : Tendsto (fun u => ∫ r, (u - a)⁻¹ • (F u r - F a r) ∂μ)
      (𝓝[Ici 0 \ {a}] a) (𝓝 (∫ r, G a r / 2 ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B hF_meas h_bound hBint h_lim
  rw [integral_div] at key

  have hEq : (fun u => ∫ r, (u - a)⁻¹ • (F u r - F a r) ∂μ) =ᶠ[𝓝[Ici 0 \ {a}] a]
      slope (fun x => ∫ r, F x r ∂μ) a := by
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    have hu0 : 0 ≤ u := Set.mem_Ici.mp hu.1
    rw [slope_def_module, integral_smul, integral_sub (hint u hu0).1 (hint a ha).1]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  exact Tendsto.congr' hEq key

end Parisi.Heat.Proofs
