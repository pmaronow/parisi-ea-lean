module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open scoped Classical
open Parisi.Spatial

public theorem PCMomCut : Parisi.PCMomCutStatement := by
  intro d L B U g P μ hU _hg hgm hg1 hfac W hW hW0 k f
  unfold incidentWeight at hW
  obtain ⟨hWm, hWinc⟩ := hW

  have hS : MeasurableSet {z : Noise (Torus d L) | W z ≤ (k : ℝ)} :=
    measurableSet_le hWm measurable_const
  have hSE : MeasurableSet {e : Env d L | W e.1 ≤ (k : ℝ)} :=
    measurableSet_le (hWm.comp measurable_fst) measurable_const

  obtain ⟨Wk, hWk⟩ : ∃ Wk : Noise (Torus d L) → ℝ,
      Wk = {z : Noise (Torus d L) | W z ≤ (k : ℝ)}.indicator W := ⟨_, rfl⟩
  have hWkbd : ∀ z, 0 ≤ Wk z ∧ Wk z ≤ (k : ℝ) := by
    intro z
    rw [hWk]
    by_cases h : W z ≤ (k : ℝ)
    · rw [Set.indicator_of_mem (show z ∈ {z : Noise (Torus d L) | W z ≤ (k : ℝ)} from h)]
      exact ⟨hW0 z, h⟩
    · rw [Set.indicator_of_notMem (show z ∉ {z : Noise (Torus d L) | W z ≤ (k : ℝ)} from h)]
      exact ⟨le_rfl, Nat.cast_nonneg k⟩
  have hWkm : Measurable Wk := by
    rw [hWk]
    exact hWm.indicator hS
  have hWkabs : ∀ z, |Wk z| ≤ (k : ℝ) := by
    intro z
    rw [abs_of_nonneg (hWkbd z).1]
    exact (hWkbd z).2
  have hWkinc : ∀ z w : Noise (Torus d L), (∀ c ∈ incident B, z c = w c) → Wk z = Wk w := by
    intro z w h
    have hzw := hWinc z w h
    rw [hWk]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hzw]

  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hck : c * (k : ℝ) ≤ 1 := by
    rw [hc, inv_mul_eq_div, div_le_one (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
    linarith

  have hVinc : incidentWeight B (fun z => c * Wk z) := by
    unfold incidentWeight
    exact ⟨hWkm.const_mul c, fun z w h => by simp only [hWkinc z w h]⟩
  have hVbd : ∀ z, |c * Wk z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (mul_nonneg hcpos.le (hWkbd z).1)]
    exact le_trans (mul_le_mul_of_nonneg_left (hWkbd z).2 hcpos.le) hck

  have hfacV : ∫ e, U e * (c * Wk e.1) * g e ∂P = (∫ z, c * Wk z ∂μ) * ∫ e, g e ∂P :=
    hfac (fun z => c * Wk z) hVinc hVbd
  have hfunc : (fun e : Env d L => U e * (c * Wk e.1) * g e) =
      fun e => c * (U e * Wk e.1 * g e) := by
    funext e
    ring
  have hcW : ∫ e, U e * (c * Wk e.1) * g e ∂P = c * ∫ e, U e * Wk e.1 * g e ∂P := by
    rw [hfunc, integral_const_mul]
  have hcμ : ∫ z, c * Wk z ∂μ = c * ∫ z, Wk z ∂μ := integral_const_mul c _

  have hkey : ∫ e, U e * Wk e.1 * g e ∂P = (∫ z, Wk z ∂μ) * ∫ e, g e ∂P := by
    apply mul_left_cancel₀ hcpos.ne'
    rw [← hcW, hfacV, hcμ]
    ring

  have hbd : ∀ e : Env d L, ‖U e * Wk e.1 * g e‖ ≤ (k : ℝ) * |U e| := by
    intro e
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |U e| * |Wk e.1| * |g e| ≤ |U e| * |Wk e.1| * 1 :=
          mul_le_mul_of_nonneg_left (hg1 e) (by positivity)
      _ = |U e| * |Wk e.1| := mul_one _
      _ ≤ |U e| * (k : ℝ) := mul_le_mul_of_nonneg_left (hWkabs _) (abs_nonneg _)
      _ = (k : ℝ) * |U e| := mul_comm _ _
  have hint : Integrable (fun e : Env d L => U e * Wk e.1 * g e) P := by
    refine Integrable.mono' (hU.abs.const_mul (k : ℝ)) ?_ (ae_of_all P hbd)
    exact ((hU.aestronglyMeasurable.mul
      (hWkm.comp measurable_fst).aestronglyMeasurable)).mul hgm.aestronglyMeasurable

  have hpt : ∀ e : Env d L,
      {e : Env d L | W e.1 ≤ (k : ℝ)}.indicator f e = U e * Wk e.1 * g e := by
    intro e
    by_cases h : W e.1 ≤ (k : ℝ)
    · have h1 : e ∈ {e : Env d L | W e.1 ≤ (k : ℝ)} := h
      have h2 : e.1 ∈ {z : Noise (Torus d L) | W z ≤ (k : ℝ)} := h
      simp only [hWk, f, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : e ∉ {e : Env d L | W e.1 ≤ (k : ℝ)} := h
      have h2 : e.1 ∉ {z : Noise (Torus d L) | W z ≤ (k : ℝ)} := h
      simp only [hWk, f, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        mul_zero, zero_mul]
  have hfun : {e : Env d L | W e.1 ≤ (k : ℝ)}.indicator f =
      fun e => U e * Wk e.1 * g e := funext hpt
  have hIE : IntegrableOn f {e : Env d L | W e.1 ≤ (k : ℝ)} P := by
    rw [← integrable_indicator_iff hSE, hfun]
    exact hint
  refine ⟨hIE, ?_⟩
  calc ∫ e in {e : Env d L | W e.1 ≤ (k : ℝ)}, f e ∂P
      = ∫ e, {e : Env d L | W e.1 ≤ (k : ℝ)}.indicator f e ∂P :=
        (integral_indicator hSE).symm
    _ = ∫ e, U e * Wk e.1 * g e ∂P := integral_congr_ae (ae_of_all P hpt)
    _ = (∫ z, Wk z ∂μ) * ∫ e, g e ∂P := hkey
    _ = (∫ z in {z : Noise (Torus d L) | W z ≤ (k : ℝ)}, W z ∂μ) * ∫ e, g e ∂P := by
        rw [hWk, integral_indicator hS]

end Parisi.PinCoefficients.Proofs
