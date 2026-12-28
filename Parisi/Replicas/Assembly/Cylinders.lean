module
public import Parisi.Replicas.Statements.Cylinders
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

public section
open MeasureTheory
namespace Parisi

theorem repPolynomial_of_atoms (sites : RepSitesStatement) (atom : RepAtomStatement) :
    RepPolynomialStatement := by
  intro V _ _ A n F G
  obtain ⟨_, hm, hs⟩ := sites V A
  have hi : Integrable F (Measure.pi (fun _ : Fin n => (G.map (repSites A)).toMeasure)) :=
    Integrable.of_finite
  rw [integral_fintype hi]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [atom V A hm (fun a => (hs a).1) G n s, smul_eq_mul, mul_comm]

theorem repCylinderEval_of_laws (sites : RepSitesStatement) (law : RepSitesLawStatement)
    (sample : RepSampleLawStatement) (poly : RepPolynomialStatement) :
    RepCylinderEvalStatement := by
  intro V _ _ A n F G
  have hp := (law V A (sites V A).2.1 G n).comp (sample _ G n Fin.val Fin.val_injective)
  have hi : Integrable F (Measure.pi (fun _ : Fin n => (G.map (repSites A)).toMeasure)) :=
    Integrable.of_finite
  exact ⟨hp.integrable_comp_of_integrable hi,
    (poly V A n F G).trans (hp.hasLaw.integral_comp hi.aestronglyMeasurable).symm⟩

theorem repFiniteSpin_of_prefix (sites : RepSitesStatement) (test : RepCylinderTestStatement)
    (ev : RepCylinderEvalStatement) (hpre : RepPrefixStatement) : RepFiniteSpinStatement := by
  intro V _ _ A n F
  have eqn := fun G => (ev V A n F G).2
  refine ⟨?_, eqn⟩
  rw [funext eqn]
  exact hpre V n _ (test V A (sites V A).1 n F)

theorem repFiniteSpin_of_parts (sites : RepSitesStatement) (law : RepSitesLawStatement)
    (atom : RepAtomStatement) (test : RepCylinderTestStatement)
    (sample : RepSampleLawStatement) (hpre : RepPrefixStatement) : RepFiniteSpinStatement :=
  repFiniteSpin_of_prefix sites test
    (repCylinderEval_of_laws sites law sample (repPolynomial_of_atoms sites atom)) hpre

end Parisi
