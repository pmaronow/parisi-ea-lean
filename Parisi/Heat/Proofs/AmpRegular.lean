module
public import Parisi.Heat.Statements.Scalar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Parisi.Heat.Proofs

open MeasureTheory Filter Topology Set

private lemma cont_deriv_chain {g : ℝ → ℝ} (h : ContDiff ℝ 2 g) :
    Continuous g ∧ Continuous (deriv g) ∧ Continuous (deriv (deriv g)) := by
  have h1 : ContDiff ℝ 1 g := h.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (n := 1) h
  exact ⟨h.continuous, h1.continuous_deriv_one, hd.continuous_deriv_one⟩

private lemma integrable_section {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ}
    {B : ℝ → ℝ} (hB : Integrable B Parisi.standard)
    (hbd : ∀ z : ℝ, |f (t * z)| ≤ B z) :
    Integrable (fun z => f (t * z)) Parisi.standard := by
  have hc : Continuous fun z : ℝ => f (t * z) := hf.comp (by fun_prop)
  refine Integrable.mono' hB hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simpa [Real.norm_eq_abs] using hbd z

public theorem AmpRegular : Parisi.Heat.AmpRegularStatement := by
  intro g hg hc
  obtain ⟨hg0, hg1, hg2⟩ := cont_deriv_chain hg
  refine ⟨?_, fun t => ?_⟩
  ·
    show Continuous fun t : ℝ => ∫ z, deriv (deriv g) (t * z) ∂Parisi.standard
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    obtain ⟨B, hB, hbd⟩ := hc (|t₀| + 1) (by positivity)
    have hmem : {t : ℝ | |t| < |t₀| + 1} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by show |t₀| < |t₀| + 1; linarith)
    refine continuousAt_of_dominated (bound := B) ?_ ?_ hB ?_
    · filter_upwards [hmem] with t ht
      exact (hg2.comp (by fun_prop : Continuous fun z : ℝ => t * z)).aestronglyMeasurable
    · filter_upwards [hmem] with t ht
      refine ae_of_all _ fun z => ?_
      have hz := (hbd t (le_of_lt (show |t| < |t₀| + 1 from ht)) z).2.2.1
      simpa [Real.norm_eq_abs] using hz
    · exact ae_of_all _ fun z =>
        (hg2.comp (by fun_prop : Continuous fun t : ℝ => t * z)).continuousAt
  ·
    obtain ⟨B, hB, hbd⟩ := hc (|t| + 1) (by positivity)
    have hle : |t| ≤ |t| + 1 := by linarith
    exact ⟨integrable_section hg0 hB (fun z => (hbd t hle z).1),
      integrable_section hg1 hB (fun z => (hbd t hle z).2.1),
      integrable_section hg2 hB (fun z => (hbd t hle z).2.2.1)⟩

end Parisi.Heat.Proofs
