module
public import Parisi.Directing.Statements.Selection
import Mathlib.Algebra.BigOperators.Fin

public section
open MeasureTheory Filter
namespace Parisi

theorem dirRepresented_of_mixed (hc : DirCoordinatesStatement) (hs : DirSamplingStatement)
    (hf : DirFixedStatement) (hm : DirMixedStatement) (he : DirEvalStatement) :
    DirRepresentedStatement := by
  intro hr hw E _ _ _ _ _ P D hd n f
  let := (hw.1 Signed).1
  have ht : Measurable (dirMoment f) :=
    (he (Law Signed) n f (fun _ => id) (fun _ => measurable_id)).1
  have hq := (hs hr E).1
  have ha := (hc.2.2 E).1
  change (∫ q, dirMoment f q ∂D.toMeasure.map (dirPairLaw dirInner)) = _
  rw [integral_map hq.aemeasurable ht.aestronglyMeasurable]
  refine Eq.trans ?_ (hm hr E P D hd n f)
  exact integral_congr_ae (Eventually.of_forall fun G => (hf hr E dirInner ha G n f).symm)

theorem dirMean_of_pairMoments : DirMeanStatement := by
  intro ν P Q hc h g
  have hm : Measurable (fun R : Arr => R 0 1) :=
    (measurable_pi_apply 1).comp (measurable_pi_apply 0)
  rw [← hc.2.2.2, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  simpa only [Fin.prod_univ_one, Fin.val_zero, Nat.mul_zero, Nat.zero_add] using
    h 1 (fun _ => g)

theorem dirHilbertSpace_of_basis : DirHilbertSpaceStatement := by
  refine ⟨?_, ⟨rfl⟩⟩
  let b : HilbertBasis ℕ ℝ Hilbert := default
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  let := hd.isSeparable_iff.mp ((Set.countable_range b).isSeparable.span (R := ℝ))
  exact UniformSpace.secondCountable_of_separable Hilbert

theorem dirWitness_of_represented (he : DirHilbertSpaceStatement)
    (hp : DirRepresentedStatement) : DirWitnessStatement := by
  intro hh hc hr hw ν
  have h := (hc.1 ν).1
  obtain ⟨D, hd⟩ := hh (rpc ν) h.1 h.2.1
  let := he.1
  let := he.2
  exact ⟨D, hd, hp hr hw Hilbert (rpc ν) D hd⟩

theorem dirSelected_of_unique : DirSelectedStatement := by
  intro ν h
  have hq : PairMoments (rpc ν) (qLaw ν) := by
    unfold qLaw
    exact Classical.epsilon_spec h.exists
  exact ⟨hq, fun _ h' => h.unique h' hq⟩

end Parisi
