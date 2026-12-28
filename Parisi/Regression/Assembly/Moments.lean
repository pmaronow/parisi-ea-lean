module
public import Parisi.Regression.Statements.Moments

public section
open MeasureTheory
namespace Parisi
open Local

theorem RegSectionBound_of_inverse (sample : RegSampleSiteStatement) (one : RegOneStatement)
    (rows : RegRowsStatement) (mgf : RegRealMGFStatement) (pair : RegPairMGFStatement)
    (ratio : RegTiltRatioStatement) (inv : RegInverseStatement) (major : RegTiltMajorantStatement)
    (avg : RegDoubleAverageStatement) (meas : RegExpMeasurableStatement) :
    RegSectionBoundStatement := by
  intro gauss rep p C s q a z
  have hw : ∀ σ, 0 ≤ regW p s z σ := fun _ => measureReal_nonneg
  have hsum := (ratio p C s z 0).1
  have h := avg _ _ (iid s.U).toMeasure (regW p s z) (regDouble p s q) (regCost p C q)
    hw hsum (pair p C s (rows p C s) (mgf gauss s.U) q)
  have upper := fun g => major p C s q a z g (one s.U) (ratio p C s z g).2.1
    (ratio p C s z g).2.2 (inv _ _ (incident p s.D.K s.i g) hw hsum)
  have hm := (meas p C s (sample rep p C s).1 q a).2.1
  have hi : Integrable (fun g => regSection p s q a (z,g)) (iid s.U).toMeasure := by
    apply h.1.mono' (hm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    refine ae_of_all _ fun g => ?_
    have nn : 0 ≤ regSection p s q a (z,g) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg nn]
    exact upper g
  exact ⟨hi, (integral_mono hi h.1 upper).trans h.2⟩

theorem RegExpMean_of_lift (lift : RegLiftStatement) (sample : RegSampleSiteStatement)
    (one : RegOneStatement) (mgf : RegRealMGFStatement) (meas : RegExpMeasurableStatement)
    (sec : RegSectionBoundStatement) (nested : RegNestedExpStatement)
    (decomp : RegResidualSumStatement) (jensen : RegResidualJensenStatement) :
    RegExpMeanStatement := by
  intro gauss rep shift p C s q a
  obtain ⟨hf,hm,hx⟩ := meas p C s (sample rep p C s).1 q a
  have b := nested p C s q a (one s.U) hm (sec gauss rep p C s q a)
  have h := lift rep shift p C s ℝ _ hf b.1
  have hj := jensen p C s (mgf gauss s.U) (decomp p C s) q a
  have hi : Integrable (fun x => Real.exp (q * regM p s a x)) (regLaw p s) := by
    apply h.2.1.mono' (hx.const_mul q).exp.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hj x
  exact ⟨hi, (integral_mono hi h.2.1 hj).trans (h.2.2.symm.le.trans b.2)⟩

theorem RegMoments_of_exponentials (fluc : RegFluctuationStatement) (exp : RegExpMeanStatement)
    (tails : RegTailsStatement) : RegMomentsStatement := by
  intro gauss rep shift gauge bl p C s
  exact tails p C s (fluc rep gauge bl p C s) (exp gauss rep shift p C s)

end Parisi
