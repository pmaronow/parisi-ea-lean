module
public import Parisi.DiracTests.Statements.Entry

namespace Parisi.DiracTests.Proofs

open MeasureTheory

private lemma marginal_eq_dirac (q : UnitQ) (Λ : Law Arr) (i j : ℕ)
    (he : Measurable embed)
    (hΛ : (Λ.map (fun R => R i j)).toMeasure = (onSigned (diracProba q)).toMeasure) :
    Measure.map (fun R : Arr => R i j) Λ.toMeasure = Measure.dirac (embed q) := by
  have h2 : (onSigned (diracProba q)).toMeasure = Measure.dirac (embed q) := by
    show ((diracProba q).map embed).toMeasure = Measure.dirac (embed q)
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_dirac' he q
  calc Measure.map (fun R : Arr => R i j) Λ.toMeasure
      = (Λ.map (fun R => R i j)).toMeasure := (ProbabilityMeasure.toMeasure_map Λ).symm
    _ = (onSigned (diracProba q)).toMeasure := hΛ
    _ = Measure.dirac (embed q) := h2

private lemma integrable_entry (q : UnitQ) (Λ : Law Arr) (i j : ℕ)
    (hg : Measurable (fun R : Arr => R i j))
    (hmap : Measure.map (fun R : Arr => R i j) Λ.toMeasure = Measure.dirac (embed q))
    (f : C(Signed, ℝ)) :
    Integrable (fun R : Arr => f (R i j)) Λ.toMeasure := by
  have hint : Integrable (fun y : Signed => f y)
      (Measure.map (fun R : Arr => R i j) Λ.toMeasure) := by
    rw [hmap]
    exact integrable_dirac enorm_lt_top
  exact hint.comp_measurable hg

public theorem DiracAtom : Parisi.DiracAtomStatement := by
  unfold Parisi.DiracAtomStatement
  intro q Λ i j hg he hΛ f
  have hmap := marginal_eq_dirac q Λ i j he hΛ
  have hfm : AEStronglyMeasurable (fun y : Signed => f y)
      (Measure.map (fun R : Arr => R i j) Λ.toMeasure) :=
    f.continuous.aestronglyMeasurable
  have hI : ∫ R, f (R i j) ∂Λ.toMeasure
      = ∫ y, f y ∂(Measure.map (fun R : Arr => R i j) Λ.toMeasure) :=
    (integral_map hg.aemeasurable hfm).symm
  refine ⟨integrable_entry q Λ i j hg hmap f, ?_⟩
  rw [hI, hmap]
  exact integral_dirac _ _

end Parisi.DiracTests.Proofs
