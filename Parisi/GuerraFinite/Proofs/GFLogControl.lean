module
public import Parisi.GuerraFinite.Statements.Exchange

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma abs_log_le_add_inv (z : ℝ) (hz : 0 ≤ z) :
    |Real.log z| ≤ z + z⁻¹ := by
  rcases hz.eq_or_lt with h | h
  · subst h
    simp
  · have hz' : 0 < z⁻¹ := inv_pos.mpr h
    have h1 : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos h
    have h2 : Real.log z⁻¹ ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos hz'
    rw [Real.log_inv] at h2
    rw [abs_le]
    constructor <;> linarith

private lemma gfExp_nonneg {X Ω : Type} [MeasurableSpace X] (ν : Measure X)
    (H : Ω → X → ℝ) (ω : Ω) : 0 ≤ Parisi.gfExp ν H ω :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private lemma gfExp_measurable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure X) [IsProbabilityMeasure ν] (H : Ω → X → ℝ)
    (hH : Measurable (Function.uncurry H)) :
    Measurable (Parisi.gfExp ν H) := by
  have hf : StronglyMeasurable (fun p : Ω × X => Real.exp (H p.1 p.2)) :=
    (Real.measurable_exp.comp hH).stronglyMeasurable
  have hsm : StronglyMeasurable (fun ω : Ω => ∫ x, Real.exp (H ω x) ∂ν) :=
    hf.integral_prod_right'
  exact hsm.measurable

public theorem GFLogControl : Parisi.GFLogControlStatement := by
  intro X Ω _ _ μ _ H d hM hE
  refine ⟨hM.1, 2 * Real.exp (d.toNNReal / (2 : ℝ)), ?_⟩
  intro ν _
  obtain ⟨hZ, hZinv, hZmean, hZinvmean⟩ := hE ν
  have hmeas : Measurable (Parisi.gfExp ν H) := gfExp_measurable ν H hM.1
  have hlogmeas : Measurable (fun ω => Real.log (Parisi.gfExp ν H ω)) :=
    Real.measurable_log.comp hmeas
  have hbound : ∀ ω, |Real.log (Parisi.gfExp ν H ω)| ≤
      Parisi.gfExp ν H ω + (Parisi.gfExp ν H ω)⁻¹ :=
    fun ω => abs_log_le_add_inv _ (gfExp_nonneg ν H ω)
  have hsum : Integrable (fun ω => Parisi.gfExp ν H ω + (Parisi.gfExp ν H ω)⁻¹) μ :=
    hZ.add hZinv
  have hlog : Integrable (fun ω => Real.log (Parisi.gfExp ν H ω)) μ := by
    refine Integrable.mono' hsum hlogmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    exact hbound ω
  refine ⟨hlog, ?_⟩
  calc ∫ ω, |Real.log (Parisi.gfExp ν H ω)| ∂μ
      ≤ ∫ ω, (Parisi.gfExp ν H ω + (Parisi.gfExp ν H ω)⁻¹) ∂μ :=
        integral_mono hlog.abs hsum (fun ω => hbound ω)
    _ = (∫ ω, Parisi.gfExp ν H ω ∂μ) + ∫ ω, (Parisi.gfExp ν H ω)⁻¹ ∂μ :=
        integral_add hZ hZinv
    _ ≤ 2 * Real.exp (d.toNNReal / (2 : ℝ)) := by linarith [hZmean, hZinvmean]

end Parisi.GuerraFinite.Proofs
