module
public import Parisi.Gaussian.Statements.Transform
public import Parisi.Gaussian.Statements.Joint
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

public section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

theorem gaussianLinSymmetry : GaussianLinSymmetryStatement := by
  intro I _ a b
  exact Finset.sum_congr rfl fun i _ => mul_comm (a i) (b i)

theorem gaussianGramVariance_of_compose (hc : GaussianLinComposeStatement)
    (hs : GaussianLinSymmetryStatement) : GaussianGramVarianceStatement := by
  intro I K _ _ A u
  let c := fun i => lin u (fun k => A k i)
  have hp (z : I → ℝ) : lin c z = lin u (fun k => lin (A k) z) :=
    (congrFun (hc I K A u) z).symm
  calc
    sqNorm c = lin c c := by simp only [sqNorm, lin, pow_two]
    _ = lin u (fun k => lin (A k) c) := hp c
    _ = _ := by
      apply congrArg (lin u)
      funext k
      exact (hs I (A k) c).trans (hp (A k))

theorem gaussianVectorMeasurable_of_rows (hm : GaussianLinMeasurableStatement) :
    GaussianVectorMeasurableStatement :=
  fun I _ _ A => Measurable.of_eval (fun k => hm I (A k))

theorem gaussianProjectedLaw_of_image (hi : GaussianRealImageStatement)
    (hm : GaussianVectorMeasurableStatement) (hc : GaussianLinComposeStatement)
    (hg : GaussianGramVarianceStatement) : GaussianProjectedLawStatement := by
  intro I K _ _ A
  refine ⟨hm I K A, fun u => ⟨(hi K u).1, ?_⟩⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (hi K u).1 (hm I K A),
    hc I K A u, (hi I _).2, hg I K A u]

theorem gaussianLawExt_of_dualRows (hd : GaussianDualRowsStatement) :
    GaussianLawExtStatement := by
  intro K _ P Q h
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨u, hu⟩ := hd K L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hu, (h u).2]

theorem gaussianJointImage_of_projections (hp : GaussianProjectedLawStatement)
    (he : GaussianLawExtStatement) : GaussianJointImageStatement := by
  intro I J K _ _ _ A B h
  obtain ⟨ha, pa⟩ := hp I K A
  obtain ⟨hb, pb⟩ := hp J K B
  refine ⟨ha, hb, he K _ _ fun u => ⟨(pa u).1, ?_⟩⟩
  rw [(pa u).2, (pb u).2]
  simp_rw [h]

end Parisi
