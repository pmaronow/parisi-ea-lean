module
public import Parisi.Heat.Assembly.Scalar
public import Parisi.Heat.Assembly.Product
public import Parisi.Heat.Statements.Path
public import Parisi.Packages.Interface

public section
open MeasureTheory Set
namespace Parisi.Heat
open Parisi.Local Parisi.Contracts

theorem moments_of_gaussian (hg : GaussianStatement) : MomentsStatement :=
  hg.2.1

theorem heat_of_coordinate (ha : AffineStatement) (hp : ProductControlStatement)
    (hc : CoordinateStatement) : HeatStatement := by
  intro I _ _ v w f hv hw hf hdom
  obtain ⟨hr, h₂⟩ := hp I f hf hdom
  have he (s : ℝ) : heatPoint (mix v w s) (mix v w s) 0 = heatPoint v w s := by
    funext z i
    simp only [heatPoint, mix, sub_zero, one_mul, zero_mul, add_zero]
  have hm : (fun s => averaged f (mix v w s)) = heatMean v w f := by
    funext s
    unfold averaged heatMean
    rw [he]
  have hd : (fun s => ∑ i, (w i - v i) * coeff f (mix v w s) i) = heatRate v w f := by
    funext s
    apply Finset.sum_congr rfl
    intro i _
    unfold coeff averaged heatMean pureSecond
    rw [he, ← mul_div_assoc, div_mul_eq_mul_div]
  have hcoeff (i : I) : Continuous (fun q => coeff f q i) :=
    (h₂ i).1.1.div_const 2
  have hmix : Continuous (mix v w) := by
    apply continuous_pi
    intro i
    unfold mix
    exact (continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)
  constructor
  · rw [← hd]
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((hcoeff i).comp hmix)).continuousOn
  intro s hs
  have hval := hr.2 (mix v w s)
  rw [he] at hval
  refine ⟨hval, fun i => ?_, ?_⟩
  · have hjet := (h₂ i).1.2 (mix v w s)
    rw [he] at hjet
    exact hjet
  · have h := ha I (averaged f) (coeff f) (hc I f hf hdom) hcoeff v w hv hw s hs
    rw [← hm, ← hd]
    exact h

theorem package_of_leaves
    (hbounded : BoundedHeatStatement) (hparts : ScaledPartsStatement)
    (hzero : RootZeroStatement) (hpos : RootPositiveStatement)
    (hscalarBound : ScalarBoundStatement) (hregular : AmpRegularStatement)
    (hdiff : AmpDifferentiateStatement) (hcutoff : CutoffStatement)
    (hgrowth : CutoffGrowthStatement) (hadd : RecombineStatement)
    (hbox : BoxEstimateStatement) (hcont : BoxContinuityStatement)
    (hsplit : SplitStatement) (hupdate : UpdatePointStatement)
    (hline : LineStatement) (hcalc : SliceCalculusStatement)
    (hslice : SliceBoundStatement) (hupdatedBox : UpdatedBoxStatement)
    (hsecant : SecantBoundStatement) (hintegrate : IntegrateSecantsStatement)
    (haffine : AffineStatement) : HeatPackageStatement := by
  intro hgaussian
  have hc := ampControl_of_bound hscalarBound
  have hi := jetIntegrable_of_control hc hregular
  have hs := signedHeat_of_parts hc hregular hdiff hparts
  have hscalar := scalar_of_cutoff hbounded hzero hpos hs hi hcutoff hgrowth hadd
  have hprod := productControl_of_boxes (moments_of_gaussian hgaussian) hbox hcont
  have hcond := conditional_of_scalar hscalar hline hcalc hslice
  have hdis := disintegrate_of_split hsplit hupdate
  have hbound := outerBound_of_split hsplit hupdate hupdatedBox
  have houter := outerDerivative_of_secants hsecant hintegrate
  have hcoord := coordinate_of_conditional hprod hdis hcond hbound houter
  exact heat_of_coordinate haffine hprod hcoord

end Parisi.Heat
