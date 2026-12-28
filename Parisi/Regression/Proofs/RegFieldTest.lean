module
public import Parisi.Regression.Statements.Comparison

namespace Parisi.Regression.Proofs

open MeasureTheory Parisi Parisi.Local

private theorem regField_joint_measurable {C : Radius} (p : Parameters) (s : RegSite C)
    (T : RegSample s.U → ℂ) (M : ℝ) (hP : Measurable (regPhysical p s))
    (hT : regBounded (regTestAt T) M) :
    Measurable fun x : (s.U → ℝ) × (Edge s.U → ℝ) =>
      regTestAt T (regPhysical p s (x.2, x.1, (0 : s.U → ℝ))) := by
  obtain ⟨hTm, _, _⟩ := hT
  have hmap : Measurable fun x : (s.U → ℝ) × (Edge s.U → ℝ) =>
      ((x.2, x.1, (0 : s.U → ℝ)) : RegEnv s.U) :=
    measurable_snd.prodMk (measurable_fst.prodMk measurable_const)
  exact hTm.comp (hP.comp hmap)

private theorem regField_measurable {C : Radius} (p : Parameters) (s : RegSite C)
    (T : RegSample s.U → ℂ) (M : ℝ) (hP : Measurable (regPhysical p s))
    (hT : regBounded (regTestAt T) M) :
    Measurable (regFieldTest p s T) := by
  have hF := regField_joint_measurable p s T M hP hT
  have hS : StronglyMeasurable fun h : s.U → ℝ =>
      ∫ d, regTestAt T (regPhysical p s (d, h, (0 : s.U → ℝ)))
        ∂(iid (Edge s.U)).toMeasure :=
    StronglyMeasurable.integral_prod_right'
      (f := fun x : (s.U → ℝ) × (Edge s.U → ℝ) =>
        regTestAt T (regPhysical p s (x.2, x.1, (0 : s.U → ℝ))))
      hF.stronglyMeasurable
  exact hS.measurable

private theorem regField_bound {C : Radius} (p : Parameters) (s : RegSite C)
    (T : RegSample s.U → ℂ) (M : ℝ) (hT : regBounded (regTestAt T) M)
    (h : s.U → ℝ) :
    ‖regFieldTest p s T h‖ ≤ M := by
  obtain ⟨_, _, hTb⟩ := hT
  have hbd : ∀ᵐ d ∂(iid (Edge s.U)).toMeasure,
      ‖regTestAt T (regPhysical p s (d, h, (0 : s.U → ℝ)))‖ ≤ M :=
    Filter.Eventually.of_forall fun d => hTb _
  have hn := norm_integral_le_of_norm_le_const
    (f := fun d => regTestAt T (regPhysical p s (d, h, (0 : s.U → ℝ)))) hbd
  rw [probReal_univ, mul_one] at hn
  exact hn

public theorem RegFieldTest : Parisi.RegFieldTestStatement := by
  intro p C s T M hP hT
  exact ⟨regField_measurable p s T M hP hT, hT.2.1,
    fun h => regField_bound p s T M hT h⟩

end Parisi.Regression.Proofs
