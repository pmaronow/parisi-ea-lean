module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.ST

private theorem absSection_measurable {d : Dim} {L : Side} (f : Obs d L)
    (hf : Measurable (Function.uncurry f)) (σ : X d L) :
    Measurable (fun w : W d L => |f w σ|) :=
  continuous_abs.measurable.comp (hf.comp (measurable_id.prodMk measurable_const))

private theorem mx_eq_sup' {d : Dim} {L : Side} (f : Obs d L) :
    ST.mx f = (Finset.univ : Finset (X d L)).sup' Finset.univ_nonempty
      (fun σ (w : W d L) => |f w σ|) := by
  funext w
  rw [Finset.sup'_apply]
  rfl

private theorem mx_measurable {d : Dim} {L : Side} (f : Obs d L)
    (hf : Measurable (Function.uncurry f)) : Measurable (ST.mx f) := by
  rw [mx_eq_sup']
  exact Finset.measurable_sup' Finset.univ_nonempty fun σ _ => absSection_measurable f hf σ

private theorem abs_le_mx {d : Dim} {L : Side} (f : Obs d L) (w : W d L) (σ : X d L) :
    |f w σ| ≤ ST.mx f w :=
  Finset.le_sup' (fun τ => |f w τ|) (Finset.mem_univ σ)

private theorem mx_nonneg {d : Dim} {L : Side} (f : Obs d L) (w : W d L) :
    0 ≤ ST.mx f w :=
  (abs_nonneg _).trans (abs_le_mx f w (Classical.arbitrary (X d L)))

private theorem mx_le_bound {d : Dim} {L : Side} (f : Obs d L) (B : ℝ)
    (hB : ∀ w σ, |f w σ| ≤ B) (w : W d L) : ST.mx f w ≤ B := by
  show (Finset.univ : Finset (X d L)).sup' Finset.univ_nonempty (fun σ => |f w σ|) ≤ B
  exact Finset.sup'_le _ _ fun σ _ => hB w σ

private instance muFinite (d : Dim) (L : Side) : IsFiniteMeasure (ST.μ d L) := by
  unfold ST.μ
  infer_instance

public theorem StSmMax : Parisi.StSmMaxStatement := by
  intro d L f hf hb
  obtain ⟨B, hB⟩ := hb
  have hmeas : Measurable (ST.mx f) := mx_measurable f hf
  have hsq : ∀ w, ST.mx f w ^ 2 ≤ B ^ 2 := fun w =>
    pow_le_pow_left₀ (mx_nonneg f w) (mx_le_bound f B hB w) 2
  refine ⟨hmeas, ⟨B ^ 2, hsq⟩, fun w σ => ?_, ?_⟩
  · have h := pow_le_pow_left₀ (abs_nonneg (f w σ)) (abs_le_mx f w σ) 2
    rwa [sq_abs] at h
  · refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq w

end Parisi.SingleTransfer.Proofs
