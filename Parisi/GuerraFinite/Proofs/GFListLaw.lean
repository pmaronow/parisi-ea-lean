module
public import Parisi.GuerraFinite.Statements.Cuts

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory Parisi

private theorem gfRowMap_measurable {I J : Type} [Fintype J] (a : I → J → ℝ) :
    Measurable (fun z : J → ℝ => fun i : I => ∑ j, a i j * z j) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))

private theorem gfLogSum_measurable {I : Type} [Fintype I] (w : I → ℝ) :
    Measurable (fun y : I → ℝ => Real.log (∑ i, w i * Real.exp (y i))) := by
  refine Measurable.log ?_
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply i)))

private theorem gfCoord_measurable {I : Type} :
    Measurable (fun y : EuclideanSpace ℝ I => fun i : I => y i) :=
  measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _))

private theorem gfLogSum_transport {Ω I J : Type} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J]
    (μ : Measure Ω) (u : Ω → J → ℝ) (hu : Measurable u) (hmap : μ.map u = (iid J).toMeasure)
    (a : I → J → ℝ) (A : Matrix I I ℝ) (w : I → ℝ)
    (hreal : (iid J).toMeasure.map (fun z : J → ℝ => fun i : I => ∑ j, a i j * z j) =
      (multivariateGaussian 0 A).map (fun y : EuclideanSpace ℝ I => fun i : I => y i)) :
    ∫ ω, Real.log (∑ i, w i * Real.exp (∑ j, a i j * u ω j)) ∂μ =
      ∫ y : EuclideanSpace ℝ I, Real.log (∑ i, w i * Real.exp (y i)) ∂(multivariateGaussian 0 A) := by
  have hR := gfRowMap_measurable (I := I) a
  have hF := gfLogSum_measurable w
  have hC := gfCoord_measurable (I := I)
  have e1 : ∫ ω, Real.log (∑ i, w i * Real.exp (∑ j, a i j * u ω j)) ∂μ =
      ∫ z, Real.log (∑ i, w i * Real.exp (∑ j, a i j * z j)) ∂(μ.map u) :=
    (integral_map hu.aemeasurable (hF.comp hR).aestronglyMeasurable).symm
  have e2 : ∫ z, Real.log (∑ i, w i * Real.exp (∑ j, a i j * z j)) ∂(μ.map u) =
      ∫ z, Real.log (∑ i, w i * Real.exp (∑ j, a i j * z j)) ∂(iid J).toMeasure := by
    rw [hmap]
  have e3 : ∫ z, Real.log (∑ i, w i * Real.exp (∑ j, a i j * z j)) ∂(iid J).toMeasure =
      ∫ y, Real.log (∑ i, w i * Real.exp (y i))
        ∂((iid J).toMeasure.map (fun z : J → ℝ => fun i : I => ∑ j, a i j * z j)) :=
    (integral_map hR.aemeasurable hF.aestronglyMeasurable).symm
  have e4 : ∫ y, Real.log (∑ i, w i * Real.exp (y i))
        ∂((iid J).toMeasure.map (fun z : J → ℝ => fun i : I => ∑ j, a i j * z j)) =
      ∫ y, Real.log (∑ i, w i * Real.exp (y i))
        ∂((multivariateGaussian 0 A).map (fun y : EuclideanSpace ℝ I => fun i : I => y i)) := by
    rw [hreal]
  have e5 : ∫ y, Real.log (∑ i, w i * Real.exp (y i))
        ∂((multivariateGaussian 0 A).map (fun y : EuclideanSpace ℝ I => fun i : I => y i)) =
      ∫ y : EuclideanSpace ℝ I, Real.log (∑ i, w i * Real.exp (y i))
        ∂(multivariateGaussian 0 A) :=
    integral_map hC.aemeasurable hF.aestronglyMeasurable
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

public theorem GFListLaw : Parisi.GFListLawStatement := by
  unfold Parisi.GFListLawStatement
  intro hN X Ω I hMS hFI hDE μ H C hG x
  unfold Parisi.GFImage at hG
  obtain ⟨J, hJ, u, a, hu, hmap, hrow, hgram⟩ := hG I x
  have hgram' : ∀ i k, ∑ j, a i j * a k j = Parisi.gfMatrix C x i k :=
    fun i k => hgram i k
  unfold Parisi.Contracts.NormalRealizationStatement at hN
  obtain ⟨_, hreal⟩ := hN I
  have hR := hreal J (Parisi.gfMatrix C x) a hgram'
  refine ⟨hR.1, fun w => ?_⟩
  unfold Parisi.gfListLog Parisi.Cascade.weightedLog
  have hH : ∀ ω i, H ω (x i) = ∑ j, a i j * u ω j := fun ω i => hrow ω i
  have hint : ∫ ω, Real.log (∑ i, w i * Real.exp (H ω (x i))) ∂μ =
      ∫ ω, Real.log (∑ i, w i * Real.exp (∑ j, a i j * u ω j)) ∂μ := by
    congr 1
    funext ω
    simp only [hH]
  rw [hint]
  exact gfLogSum_transport μ u hu hmap a (Parisi.gfMatrix C x) w hR.2

end Parisi.GuerraFinite.Proofs
