module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private theorem abs_integral_le_of_bound {β : Type*} [MeasurableSpace β]
    (μ : Measure β) (F H : β → ℝ) (A : ℝ)
    (hF : Integrable F μ) (hH : Integrable H μ) (h : ∀ ω, |F ω| ≤ A * H ω) :
    |∫ ω, F ω ∂μ| ≤ A * ∫ ω, H ω ∂μ := by
  calc |∫ ω, F ω ∂μ| ≤ ∫ ω, |F ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, A * H ω ∂μ := integral_mono hF.abs (hH.const_mul A) (fun ω => h ω)
    _ = A * ∫ ω, H ω ∂μ := integral_const_mul A H

public theorem PsDAlong : Parisi.PsDAlongStatement := by
  intro hTest hAmb p d L i B x s θ n m U V A R hU hV hR hVU

  have hInner := fun G => abs_integral_le_of_bound _ V (fun σ => |U σ|) A
    ((hTest d L m V hV).2.2.1 G) ((hTest d L n (fun σ => |U σ|) hU).2.2.1 G) hVU

  have hIntV := (hAmb d L).2.2 p (Parisi.Spatial.swappedProfile x s θ)
    (Parisi.Spatial.amp d L i ∅) B m V hV
  have hIntU := (hAmb d L).2.2 p (Parisi.Spatial.swappedProfile x s θ)
    (Parisi.Spatial.amp d L i ∅) B n (fun σ => |U σ|) hU

  have hAlong := abs_integral_le_of_bound (Parisi.Spatial.ambient d L)
    (fun ω => Parisi.psEval ((Parisi.Spatial.auxSpin p (Parisi.Spatial.swappedProfile x s θ)
      (Parisi.Spatial.amp d L i ∅)).conditionPlus B ω) V)
    (fun ω => Parisi.psEval ((Parisi.Spatial.auxSpin p (Parisi.Spatial.swappedProfile x s θ)
      (Parisi.Spatial.amp d L i ∅)).conditionPlus B ω) (fun σ => |U σ|))
    A hIntV hIntU (fun ω => hInner _)

  rw [abs_mul, abs_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left hAlong hR

end Parisi.PinSeries.Proofs
