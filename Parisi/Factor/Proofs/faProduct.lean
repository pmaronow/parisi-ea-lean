module
public import Parisi.Factor.Statements.Transfer

namespace Parisi.Factor.Proofs

open MeasureTheory

private lemma faProduct_factor_measurable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (r : Ω → S) (f : S → ℝ) (c : ℝ) (hr : Measurable r) (hf : Measurable f) :
    Measurable (fun x => (↑(f (r x) - c) : ℂ)) := by
  have h1 : Measurable (fun x => f (r x) - c) := (hf.comp hr).sub measurable_const
  exact Complex.continuous_ofReal.measurable.comp h1

private lemma faProduct_abs_bound (y c B : ℝ) (hy : |y| ≤ B) :
    |y - c| ≤ B + |c| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  rw [abs_le]
  constructor
  · linarith [le_abs_self c]
  · linarith [le_abs_self (-c), abs_neg c]

private lemma faProduct_norm_bound {S : Type} (f : S → ℝ) (s : S) (c B : ℝ)
    (hB : |f s| ≤ B) :
    ‖(↑(f s - c) : ℂ)‖ ≤ B + |c| := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact faProduct_abs_bound (f s) c B hB

public theorem faProduct : Parisi.faProductStatement := by
  unfold Parisi.faProductStatement
  intro Ω S _ _ Q r f c g hr hfb hg
  obtain ⟨hf, B, hB⟩ := hfb
  have hmeas : Measurable (fun x => (↑(f (r x) - c) : ℂ)) :=
    faProduct_factor_measurable r f c hr hf
  have hbound : ∀ᵐ x ∂Q.toMeasure, ‖(↑(f (r x) - c) : ℂ)‖ ≤ B + |c| :=
    Filter.Eventually.of_forall fun x => faProduct_norm_bound f (r x) c B (hB (r x))
  exact hg.bdd_mul hmeas.aestronglyMeasurable hbound

end Parisi.Factor.Proofs
