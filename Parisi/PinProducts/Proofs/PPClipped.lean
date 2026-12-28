module
public import Parisi.PinProducts.Statements.Likelihood

open MeasureTheory

namespace Parisi.PinProducts.Proofs

private theorem clipped_core {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (μ : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (U V : X → ℝ) (W : Y → ℝ) (r : ℝ) (hr : 0 < r)
    (hV : Measurable V) (hW : Measurable W) (hU : Integrable U P) (hWi : Integrable W μ)
    (hs : Parisi.PP.splitTests P μ U V (fun _ => 1) W) :
    Integrable (fun x => U x * min |V x| r) P ∧
      (∫ x, U x * min |V x| r ∂P) ≤ ∫ y, |W y| ∂μ := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun t => min |t| r / r := ⟨_, rfl⟩
  have hh_meas : Measurable h := by
    rw [hh]
    fun_prop
  have hh_bound : ∀ t, |h t| ≤ 1 := by
    intro t
    simp only [hh]
    have h0 : 0 ≤ min |t| r := le_min (abs_nonneg t) hr.le
    have h1 : min |t| r ≤ r := min_le_right _ _
    rw [abs_of_nonneg (div_nonneg h0 hr.le), div_le_iff₀ hr, one_mul]
    exact h1

  have hs' : ∫ x, U x * h (V x) ∂P = ∫ y, h (W y) ∂μ := by
    have := hs h hh_meas hh_bound
    simpa using this

  have hpt : ∀ x, U x * min |V x| r = r * (U x * h (V x)) := by
    intro x
    simp only [hh]
    field_simp
  have hmeas_clip : Measurable fun x => min |V x| r := by
    fun_prop
  have hmeas_clipW : Measurable fun y => min |W y| r := by
    fun_prop
  have hnonneg : ∀ t : ℝ, 0 ≤ min |t| r := fun t => le_min (abs_nonneg t) hr.le

  have hI1 : Integrable (fun x => U x * min |V x| r) P := by
    refine hU.mul_bdd (c := r) hmeas_clip.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg (V x))]
    exact min_le_right _ _

  have hI2 : Integrable (fun y => min |W y| r) μ := by
    refine hWi.abs.mono' hmeas_clipW.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg (W y))]
    exact min_le_left _ _
  have hint_eq : ∫ x, U x * min |V x| r ∂P = r * ∫ y, h (W y) ∂μ := by
    calc ∫ x, U x * min |V x| r ∂P
        = ∫ x, r * (U x * h (V x)) ∂P := by simp only [hpt]
      _ = r * ∫ x, U x * h (V x) ∂P := integral_const_mul r _
      _ = r * ∫ y, h (W y) ∂μ := by rw [hs']
  have hkey : r * ∫ y, h (W y) ∂μ = ∫ y, min |W y| r ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext y
    simp only [hh]
    field_simp
  refine ⟨hI1, ?_⟩
  rw [hint_eq, hkey]
  exact integral_mono hI2 hWi.abs (fun y => min_le_left _ _)

public theorem PPClipped : Parisi.PPClippedStatement := by
  intro X Y _ _ P μ _ _ U V W hV hW hU hWi hs n
  exact clipped_core P μ U V W ((n : ℝ) + 1) (by positivity) hV hW hU hWi hs

end Parisi.PinProducts.Proofs
