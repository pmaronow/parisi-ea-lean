module
public import Parisi.PinProducts.Statements.Likelihood

namespace Parisi.PinProducts.Proofs

open MeasureTheory Filter Topology

private def clip (r t : ℝ) : ℝ := max (-r) (min r t)

private lemma measurable_clip (r : ℝ) : Measurable (clip r) := by
  unfold clip
  fun_prop

private lemma abs_clip_le_radius {r t : ℝ} (hr : 0 ≤ r) : |clip r t| ≤ r := by
  unfold clip
  rw [abs_le]
  constructor
  · linarith [le_max_left (-r) (min r t)]
  · exact max_le (by linarith) (min_le_left r t)

private lemma abs_clip_le_abs {r t : ℝ} (hr : 0 ≤ r) : |clip r t| ≤ |t| := by
  unfold clip
  rcases le_total 0 t with ht | ht
  · have h0 : 0 ≤ min r t := le_min hr ht
    rw [abs_of_nonneg ht, abs_le]
    constructor
    · linarith [le_max_right (-r) (min r t)]
    · exact max_le (by linarith) (min_le_right r t)
  · have h2 : min r t = t := min_eq_right (by linarith)
    rw [abs_of_nonpos ht, abs_le]
    constructor
    · linarith [le_max_right (-r) (min r t)]
    · exact max_le (by linarith) (by linarith [min_le_right r t])

private lemma clip_div_abs_le_one {r t : ℝ} (hr : 0 < r) : |clip r t / r| ≤ 1 := by
  rw [abs_div, abs_of_pos hr, div_le_one hr]
  exact abs_clip_le_radius hr.le

private lemma clip_eq_self {r t : ℝ} (h : |t| ≤ r) : clip r t = t := by
  unfold clip
  have h1 : t ≤ r := le_trans (le_abs_self t) h
  have h2 : -r ≤ t := by linarith [neg_abs_le t]
  rw [min_eq_right h1, max_eq_right h2]

private lemma clip_identity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (μ : Measure Y) (U V f : X → ℝ) (W : Y → ℝ)
    (hT : Parisi.PP.splitTests P μ U V f W) (r : ℝ) (hr : 0 < r) :
    (∫ x, U x * clip r (V x) * f x ∂P) = (∫ y, clip r (W y) ∂μ) * ∫ x, f x ∂P := by
  have h1 := hT (fun t => clip r t / r) ((measurable_clip r).div_const r)
    (fun t => clip_div_abs_le_one hr)
  have e1 : ∀ x, U x * (clip r (V x) / r) * f x = U x * clip r (V x) * f x / r := by
    intro x
    ring
  simp only [e1, integral_div] at h1
  have hr' : r ≠ 0 := hr.ne'
  calc (∫ x, U x * clip r (V x) * f x ∂P)
      = ((∫ x, U x * clip r (V x) * f x ∂P) / r) * r := by field_simp
    _ = (((∫ y, clip r (W y) ∂μ) / r) * ∫ x, f x ∂P) * r := by rw [h1]
    _ = (∫ y, clip r (W y) ∂μ) * ∫ x, f x ∂P := by field_simp

private lemma clip_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

private lemma clip_eventually_eq (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, clip ((n : ℝ) + 1) t = t := by
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  apply clip_eq_self
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

public theorem PPSignedLimit : Parisi.PPSignedLimitStatement := by
  intro X Y _ _ P μ _ _ U V f W hU hV hW hf hf1 hUV hWi hT
  have key : ∀ n : ℕ, (∫ x, U x * clip ((n : ℝ) + 1) (V x) * f x ∂P)
      = (∫ y, clip ((n : ℝ) + 1) (W y) ∂μ) * ∫ x, f x ∂P :=
    fun n => clip_identity P μ U V f W hT _ (clip_pos n)
  have hUVf : Measurable (fun x => U x * V x * f x) := (hU.mul hV).mul hf
  have hint : Integrable (fun x => U x * V x * f x) P := by
    refine Integrable.mono' hUV.abs hUVf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf1 x)
  have hAlim : Tendsto (fun n : ℕ => ∫ x, U x * clip ((n : ℝ) + 1) (V x) * f x ∂P) atTop
      (nhds (∫ x, U x * V x * f x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |U x * V x|) ?_ hUV.abs ?_ ?_
    · intro n
      exact ((hU.mul ((measurable_clip _).comp hV)).mul hf).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      simp only [Real.norm_eq_abs, abs_mul]
      have h1 : |clip ((n : ℝ) + 1) (V x)| * |f x| ≤ |V x| :=
        (mul_le_of_le_one_right (abs_nonneg _) (hf1 x)).trans
          (abs_clip_le_abs (r := (n : ℝ) + 1) (t := V x) (clip_pos n).le)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · refine ae_of_all _ fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [clip_eventually_eq (V x)] with n hn
      simp only [hn]
  have hBlim : Tendsto (fun n : ℕ => ∫ y, clip ((n : ℝ) + 1) (W y) ∂μ) atTop
      (nhds (∫ y, W y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |W y|) ?_ hWi.abs ?_ ?_
    · intro n
      exact ((measurable_clip _).comp hW).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun y => ?_
      simp only [Real.norm_eq_abs]
      exact abs_clip_le_abs (r := (n : ℝ) + 1) (t := W y) (clip_pos n).le
    · refine ae_of_all _ fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [clip_eventually_eq (W y)] with n hn
      simp only [hn]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x, U x * clip ((n : ℝ) + 1) (V x) * f x ∂P) atTop
      (nhds ((∫ y, W y ∂μ) * ∫ x, f x ∂P)) :=
    Tendsto.congr (fun n => (key n).symm) (hBlim.mul_const _)
  exact ⟨hint, tendsto_nhds_unique hAlim hlim2⟩

end Parisi.PinProducts.Proofs
