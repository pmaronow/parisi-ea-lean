module
public import Parisi.Typical.Statements.Tests

namespace Parisi.Typical.Proofs

open MeasureTheory

private def reindex (e : Equiv.Perm ℕ) (R : Arr) : Arr := fun i j => R (e i) (e j)

private lemma reindex_continuous (e : Equiv.Perm ℕ) : Continuous (reindex e) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e j)).comp (continuous_apply (e i))

private lemma integral_reindex (P : Law Arr) (hP : GramLaw P) (e : Equiv.Perm ℕ)
    (h : Arr → ℝ) (hh : Continuous h) :
    ∫ R, h (reindex e R) ∂P.toMeasure = ∫ R, h R ∂P.toMeasure := by
  have hmap : P.toMeasure.map (reindex e) = P.toMeasure := by
    have h1 := congrArg ProbabilityMeasure.toMeasure (hP.2 e)
    rw [ProbabilityMeasure.toMeasure_map] at h1
    exact h1
  have hm : Measurable (reindex e) := (reindex_continuous e).measurable
  calc ∫ R, h (reindex e R) ∂P.toMeasure
      = ∫ y, h y ∂(P.toMeasure.map (reindex e)) :=
        (integral_map hm.aemeasurable hh.measurable.aestronglyMeasurable).symm
    _ = ∫ R, h R ∂P.toMeasure := by rw [hmap]

public theorem TypicalPairEntry : Parisi.TypicalPairEntryStatement := by
  intro P hP f j hj
  have hcont : Continuous (fun R : Arr => f (R 0 1)) :=
    f.continuous.comp ((continuous_apply 1).comp (continuous_apply 0))
  have key := integral_reindex P hP (Equiv.swap 1 j) (fun R : Arr => f (R 0 1)) hcont
  have h0 : Equiv.swap 1 j 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h1 : Equiv.swap 1 j 1 = j := Equiv.swap_apply_left 1 j
  have hpt : ∀ R : Arr, f ((reindex (Equiv.swap 1 j) R) 0 1) = f (R 0 j) := by
    intro R
    show f (R (Equiv.swap 1 j 0) (Equiv.swap 1 j 1)) = f (R 0 j)
    rw [h0, h1]
  have hint : (∫ R, f (R 0 j) ∂P.toMeasure) =
      ∫ R, f ((reindex (Equiv.swap 1 j) R) 0 1) ∂P.toMeasure := by
    simp only [hpt]
  rw [hint]
  exact key

end Parisi.Typical.Proofs
