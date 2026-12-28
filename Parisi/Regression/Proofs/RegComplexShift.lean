module
public import Parisi.Regression.Statements.Comparison

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma scaled_integrable_of_bounded {V : Type} (v : V → ℝ)
    (f : (V → ℝ) → ℂ) (M : ℝ) (hf : Measurable f) (hM : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun z : V → ℝ => f (fun j => Real.sqrt (v j) * z j))
      (Parisi.iid V).toMeasure := by
  have hs : Measurable (fun z : V → ℝ => fun j => Real.sqrt (v j) * z j) := by
    fun_prop
  refine Integrable.of_bound (C := M) ?_ ?_
  · exact (hf.comp hs).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => hM _)

private lemma re_im_regScaled {V : Type} (v : V → ℝ) (f : (V → ℝ) → ℂ) (M : ℝ)
    (hf : Measurable f) (hM : ∀ x, ‖f x‖ ≤ M) :
    (Parisi.regScaled v f).re = Parisi.Local.scaledMean v (fun x => (f x).re) ∧
    (Parisi.regScaled v f).im = Parisi.Local.scaledMean v (fun x => (f x).im) := by
  have hi := scaled_integrable_of_bounded v f M hf hM
  constructor
  · unfold Parisi.regScaled Parisi.Local.scaledMean
    exact (integral_re hi).symm
  · unfold Parisi.regScaled Parisi.Local.scaledMean
    exact (integral_im hi).symm

public theorem RegComplexShift : Parisi.RegComplexShiftStatement := by
  unfold Parisi.RegComplexShiftStatement
  intro hS V hfin γ v hγ hv f M hb
  unfold Parisi.regBounded at hb
  obtain ⟨hfm, hM0, hfb⟩ := hb
  have hre : ∀ x, |(f x).re| ≤ M := fun x => (Complex.abs_re_le_norm (f x)).trans (hfb x)
  have him : ∀ x, |(f x).im| ≤ M := fun x => (Complex.abs_im_le_norm (f x)).trans (hfb x)
  have hmr : Measurable (fun x => (f x).re) := by fun_prop
  have hmi : Measurable (fun x => (f x).im) := by fun_prop
  have hR := (hS V γ v hγ hv).2 (fun x => (f x).re) M hmr hM0 hre
  have hI := (hS V γ v hγ hv).2 (fun x => (f x).im) M hmi hM0 him
  obtain ⟨er1, ei1⟩ := re_im_regScaled (fun j => γ + v j) f M hfm hfb
  obtain ⟨er0, ei0⟩ := re_im_regScaled (fun _ => γ) f M hfm hfb
  have key : ∀ s : ℝ, 2 * M / γ * s = M / γ * s + M / γ * s := fun s => by ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, er1, er0, ei1, ei0, key]
  linarith [hR, hI]

end Parisi.Regression.Proofs
