module
public import Parisi.Brascamp.Statements.Moments

namespace Parisi.Brascamp.Proofs

open MeasureTheory

private lemma sqNorm_continuous' (I : Type) [Fintype I] :
    Continuous (fun x : I → ℝ => Parisi.Local.sqNorm x) := by
  unfold Parisi.Local.sqNorm
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

private lemma sqNorm_nonneg' (I : Type) [Fintype I] (x : I → ℝ) :
    0 ≤ Parisi.Local.sqNorm x := by
  unfold Parisi.Local.sqNorm
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

private lemma weight_bound' (I : Type) [Fintype I] (U : (I → ℝ) → ℝ) (a C Z : ℝ)
    (hZ : 0 < Z) (hlow : ∀ x, a * Parisi.Local.sqNorm x - C ≤ U x) (x : I → ℝ) :
    Parisi.Local.sqNorm x * (Real.exp (-U x) / Z) ≤
      Real.exp C / Z * (Parisi.Local.sqNorm x * Real.exp (-a * Parisi.Local.sqNorm x)) := by
  have hs : 0 ≤ Parisi.Local.sqNorm x := sqNorm_nonneg' I x
  have h1 : Real.exp (-U x) ≤ Real.exp C * Real.exp (-a * Parisi.Local.sqNorm x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hlow x]
  have key : Parisi.Local.sqNorm x * Real.exp (-U x) ≤
      Parisi.Local.sqNorm x * (Real.exp C * Real.exp (-a * Parisi.Local.sqNorm x)) :=
    mul_le_mul_of_nonneg_left h1 hs
  have e1 : Parisi.Local.sqNorm x * (Real.exp (-U x) / Z)
      = (Parisi.Local.sqNorm x * Real.exp (-U x)) / Z := by ring
  have e2 : Real.exp C / Z * (Parisi.Local.sqNorm x * Real.exp (-a * Parisi.Local.sqNorm x))
      = (Parisi.Local.sqNorm x * (Real.exp C * Real.exp (-a * Parisi.Local.sqNorm x))) / Z := by
    ring
  rw [e1, e2]
  exact (div_le_div_iff_of_pos_right hZ).mpr key

public theorem blWeight : Parisi.blWeightStatement := by
  intro I _inst P U a C hU hd hlow hG
  obtain ⟨Z, hZ, hP⟩ := hd
  have hcont : Continuous (fun x : I → ℝ => Real.exp (-U x) / Z) :=
    (Real.continuous_exp.comp hU.neg).div_const Z
  have hmeas : Measurable (fun x : I → ℝ => ENNReal.ofReal (Real.exp (-U x) / Z)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hfin : ∀ᵐ x ∂(volume : Measure (I → ℝ)),
      ENNReal.ofReal (Real.exp (-U x) / Z) < ⊤ :=
    ae_of_all _ (fun x => ENNReal.ofReal_lt_top)
  have hP' : P.toMeasure =
      (volume : Measure (I → ℝ)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-U x) / Z)) := by
    rw [hP, Measure.restrict_univ]
  rw [hP', integrable_withDensity_iff hmeas hfin]
  have hsq : Measurable (fun x : I → ℝ => Parisi.Local.sqNorm x) :=
    (sqNorm_continuous' I).measurable
  have hbound : Integrable
      (fun x : I → ℝ => (Real.exp C / Z) * (Parisi.Local.sqNorm x *
        Real.exp (-a * Parisi.Local.sqNorm x))) volume :=
    hG.const_mul _
  refine hbound.mono' ?_ ?_
  · exact (hsq.mul (ENNReal.measurable_toReal.comp hmeas)).aestronglyMeasurable
  · refine ae_of_all _ (fun x => ?_)
    have hnn : 0 ≤ Real.exp (-U x) / Z := div_nonneg (Real.exp_pos _).le hZ.le
    rw [ENNReal.toReal_ofReal hnn]
    rw [Real.norm_of_nonneg (mul_nonneg (sqNorm_nonneg' I x) hnn)]
    exact weight_bound' I U a C Z hZ hlow x

end Parisi.Brascamp.Proofs
