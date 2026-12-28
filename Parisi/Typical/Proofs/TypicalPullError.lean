module
public import Parisi.Typical.Statements.Regression

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma measurable_clip_pull (C : Parisi.Local.Radius) :
    Measurable (Parisi.Local.clip C) := by
  unfold Parisi.Local.clip
  exact continuous_projIcc.measurable

private lemma measurable_enclose_pull (C : Parisi.Local.Radius) :
    Measurable (Parisi.Local.enclose C) := by
  refine Measurable.of_eval fun i => ?_
  refine Measurable.of_eval fun j => ?_
  exact (measurable_clip_pull C).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))

private lemma integral_pull (C : Parisi.Local.Radius) (P : Parisi.Law Parisi.Arr)
    (f : Parisi.Overlaps C.val → ℂ) (hf : Continuous f) :
    ∫ R, f R ∂(P.map (Parisi.Local.enclose C)).toMeasure =
      ∫ R, f (Parisi.Local.enclose C R) ∂P.toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map]
  rw [integral_map (measurable_enclose_pull C).aemeasurable
    hf.measurable.aestronglyMeasurable]

private lemma wave_enclose_eq (C : Parisi.Local.Radius) (p : Parisi.Parameters) (n : ℕ)
    (ω : ℝ)
    (hEnt : ∀ R : Parisi.Arr, ∀ i j, (Parisi.Local.enclose C R i j).val = (R i j).val)
    (R : Parisi.Arr) :
    Parisi.Typical.wave (c := C.val) p n ω (Parisi.Local.enclose C R) =
      Parisi.Typical.contrast n (Parisi.Typical.character p ω) R := by
  have hsum : ∑ j ∈ Finset.Ico 1 n, Parisi.Local.fourier p ω (Parisi.Local.enclose C R 0 j).val =
      ∑ j ∈ Finset.Ico 1 n, Parisi.Local.fourier p ω (R 0 j).val :=
    Finset.sum_congr rfl fun j _ => by rw [hEnt R 0 j]
  unfold Parisi.Typical.wave Parisi.Typical.contrast
  rw [hEnt R 0 n, hsum]
  rfl

public theorem TypicalPullError : Parisi.TypicalPullErrorStatement := by
  unfold Parisi.TypicalPullErrorStatement
  intro p C P n g ω _ hEnt hOld hWave hOldEq hMean
  have hf : Continuous (fun R : Parisi.Overlaps C.val =>
      (↑(Parisi.Typical.old (c := C.val) g R -
          Parisi.Local.lawMean (P.map (Parisi.Local.enclose C)) (Parisi.Typical.extendTest g)) :
        ℂ) * Parisi.Typical.wave (c := C.val) p n ω R) :=
    (Complex.continuous_ofReal.comp (hOld.sub continuous_const)).mul hWave
  calc Parisi.Local.ggError p (P.map (Parisi.Local.enclose C)) (Parisi.Typical.extendTest g) ω
      = ∫ R, (↑(Parisi.Typical.old (c := C.val) g R -
          Parisi.Local.lawMean (P.map (Parisi.Local.enclose C)) (Parisi.Typical.extendTest g)) :
        ℂ) * Parisi.Typical.wave (c := C.val) p n ω R
          ∂(P.map (Parisi.Local.enclose C)).toMeasure := rfl
    _ = ∫ R, (↑(Parisi.Typical.old (c := C.val) g (Parisi.Local.enclose C R) -
          Parisi.Local.lawMean (P.map (Parisi.Local.enclose C)) (Parisi.Typical.extendTest g)) :
        ℂ) * Parisi.Typical.wave (c := C.val) p n ω (Parisi.Local.enclose C R)
          ∂P.toMeasure := integral_pull C P _ hf
    _ = ∫ R, (↑(g (Parisi.Typical.upper n R) - Parisi.Typical.upperMean P g) : ℂ) *
          Parisi.Typical.contrast n (Parisi.Typical.character p ω) R ∂P.toMeasure := by
        congr 1
        funext R
        rw [hOldEq R, hMean, wave_enclose_eq C p n ω hEnt R]
    _ = Parisi.Typical.centered P g (Parisi.Typical.character p ω) := rfl

end Parisi.Typical.Proofs
