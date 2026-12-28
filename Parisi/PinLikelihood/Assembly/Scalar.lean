module
public import Parisi.PinLikelihood.Statements.Scalar

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi

theorem plIid : plIidStatement := by
  intro I _
  exact Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

theorem plAffineScalar_of_eval (cancel : plDensityCancelStatement)
    (ev : plAffineEvalStatement) : plAffineScalarStatement := by
  intro a b ha
  have h := ev cancel a b ha
  refine ⟨Integrable.of_integral_ne_zero ?_, h⟩
  have hone := h (fun _ => 1) measurable_const (by simp)
  have : IsProbabilityMeasure standard := by unfold standard; infer_instance
  have hn : (∫ x, plAffine a b x ∂standard) = 1 := by simpa using hone
  simp [hn]

theorem plPairLink_of_standardize : plPairLinkStatement := by
  intro st g v hg hv h k
  rw [st g v hg hv, plRadius, Real.sqrt_div hv, div_mul_eq_mul_div]

theorem plPairMoment_of_axes
    (gram : plGramStatement) (scales : plScalesStatement) (st : plStandardizeStatement)
    (axes : plAxesStatement) (orth : plOrthogonalStatement) (diag : plDiagonalStatement)
    (powId : plPowerIdentityStatement) (sep : plSeparatedMomentStatement)
    (sq : plSquareStatement) : plPairMomentStatement := by
  intro g v q hg hv hq hqr
  let a := plSlope g v
  let r := plRadius g v
  obtain ⟨ha, hr, hlt, hs, _⟩ := scales g v hg hv
  obtain ⟨hcs, hd, hp⟩ := axes a r ha hr hlt hs
  have hm : MeasurePreserving (plRotate r) (standard.prod standard) (standard.prod standard) :=
    orth gram plIid _ _ hcs
  obtain ⟨hfm, hfi, hfe⟩ := sep sq q r hq hr hqr
  have iden : (fun z : ℝ × ℝ => Real.rpow (plSite g v z.1 (Real.sqrt v * z.2)) q) =
      plSeparated q r ∘ plRotate r := by
    funext z
    rw [plPairLink_of_standardize st g v hg hv]
    exact powId diag a r ha hs hcs hd hp q z
  dsimp only
  rw [iden]
  refine ⟨hm.integrable_comp_of_integrable hfi, ?_⟩
  have hmap := integral_map (μ := standard.prod standard) hm.measurable.aemeasurable
    (f := plSeparated q r) hfm.aestronglyMeasurable
  rw [hm.map_eq] at hmap
  exact hmap.symm.trans hfe

end Parisi
