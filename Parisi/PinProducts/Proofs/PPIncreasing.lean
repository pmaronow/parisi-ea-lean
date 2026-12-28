module
public import Parisi.PinProducts.Statements.Likelihood

namespace Parisi.PinProducts.Proofs

open MeasureTheory

private lemma pp_trunc_eq {X : Type} (U V : X → ℝ) (hU0 : ∀ x, 0 ≤ U x) (x : X) :
    ⨆ n : ℕ, ENNReal.ofReal (U x * min |V x| ((n : ℝ) + 1)) = ENNReal.ofReal (U x * |V x|) := by
  apply le_antisymm
  · exact iSup_le fun n =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (hU0 x))
  · obtain ⟨n, hn⟩ := exists_nat_gt |V x|
    have hmin : min |V x| ((n : ℝ) + 1) = |V x| := min_eq_left (by linarith)
    refine le_iSup_of_le n ?_
    rw [hmin]

private lemma pp_meas_trunc {X : Type} [MeasurableSpace X] {U V : X → ℝ}
    (hU : Measurable U) (hV : Measurable V) (n : ℕ) :
    Measurable (fun x => ENNReal.ofReal (U x * min |V x| ((n : ℝ) + 1))) :=
  ENNReal.measurable_ofReal.comp
    (hU.mul ((continuous_abs.measurable.comp hV).min measurable_const))

private lemma pp_trunc_mono {X : Type} (U V : X → ℝ) (hU0 : ∀ x, 0 ≤ U x) :
    Monotone (fun (n : ℕ) (x : X) => ENNReal.ofReal (U x * min |V x| ((n : ℝ) + 1))) := by
  intro n m hnm x
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ (hU0 x)
  refine min_le_min_left _ ?_
  have : (n : ℝ) ≤ m := by exact_mod_cast hnm
  linarith

public theorem PPIncreasing : Parisi.PPIncreasingStatement := by
  intro X _ P U V M hU hU0 hV hM
  have hnn : ∀ n : ℕ, 0 ≤ᵐ[P] fun x => U x * min |V x| ((n : ℝ) + 1) := fun n =>
    ae_of_all _ fun x => mul_nonneg (hU0 x) (le_min (abs_nonneg _) (by positivity))
  have hle : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (U x * min |V x| ((n : ℝ) + 1)) ∂P
      ≤ ENNReal.ofReal M := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hM n).1 (hnn n)]
    exact ENNReal.ofReal_le_ofReal (hM n).2
  have key : ∫⁻ x, ENNReal.ofReal (U x * |V x|) ∂P ≤ ENNReal.ofReal M := by
    simp only [← pp_trunc_eq U V hU0]
    rw [lintegral_iSup (pp_meas_trunc hU hV) (pp_trunc_mono U V hU0)]
    exact iSup_le hle
  refine ⟨(hU.mul hV).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm : ∀ x, ‖U x * V x‖ = U x * |V x| := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hU0 x)]
  simp only [hnorm]
  exact lt_of_le_of_lt key ENNReal.ofReal_lt_top

end Parisi.PinProducts.Proofs
