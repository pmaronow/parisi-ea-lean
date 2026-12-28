module
public import Parisi.Lower.Statements.Goals
public import Parisi.Lower.Statements.Field
public import Parisi.Lower.Statements.Tests
public import Parisi.Lower.Statements.Blocks
public import Parisi.Lower.Statements.Topology
public import Parisi.Cascade.Interface
public import Parisi.Core.Interface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade Contracts

theorem lowerCavityBounds_of_evaluation (evaluation : CavityEvaluationStatement)
    (term : LowerTerminalStatement) : LowerCavityBoundsStatement := by
  intro p C hC P hP
  have facts := (evaluation.1 p C hC).2 P hP
  refine ⟨lipschitzWith_of_nnnorm_deriv_le facts.2.2.2.2.1 ?_, ?_⟩
  · simpa using! facts.2.2.2.2.2.1
  · intro h
    obtain ⟨lo, hi⟩ := facts.2.2.1 h
    rw [Real.norm_eq_abs, abs_of_nonneg ((term h).1.le.trans lo)]
    exact hi.trans (add_le_add (term h).2 le_rfl)

theorem lowerMeanLip_of_bound (bound : LowerMeanBoundStatement) : LowerMeanLipStatement := by
  intro V _ _ f hf
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have he : mean (fun i => f i x) - mean (fun i => f i y) =
      mean (fun i => f i x - f i y) := by
    simp only [mean, Finset.sum_sub_distrib, sub_div]
  rw [he]
  apply bound
  intro i
  rw [← dist_eq_norm]
  exact (hf i).dist_le_mul x y

theorem lowerBarBounds_of_site (site : LowerDeletedSiteStatement)
    (cavity : LowerCavityBoundsStatement) (bound : LowerMeanBoundStatement)
    (lip : LowerMeanLipStatement) : LowerBarBoundsStatement := by
  intro p C S hS
  have hi (i : S.V) : LipschitzWith 1 (siteI p S.K i) ∧
      ∀ h, ‖siteI p S.K i h‖ ≤ lowerEnvelope p C.val h := by
    rw [(site p C S hS i).2]
    exact cavity p C.val C.property _ (site p C S hS i).1
  exact ⟨lip S.V (siteI p S.K) (fun i => (hi i).1),
    fun h => bound S.V _ _ (fun i => (hi i).2 h)⟩

theorem lowerEnvelopeIntegral_of_gaussian : LowerEnvelopeIntegralStatement := by
  intro p C
  have hi : Integrable (fun h : ℝ => h) (gaussianReal 0 p.γ.toNNReal) :=
    IsGaussian.integrable_fun_id
  exact ((integrable_const (Real.log 2)).add hi.abs).add (integrable_const (p.t * C / 2))

theorem lowerFieldLimit_of_pointwise (point : LowerPointwiseStatement)
    (bar : LowerBarBoundsStatement) (env : LowerEnvelopeIntegralStatement)
    (net : LowerCompactNetStatement) (dom : LowerDominatedStatement) :
    LowerFieldLimitStatement := by
  intro p C D hD Y hY
  have hlim := point p C D hD Y hY
  have hb := fun n => bar p C (D n) (hD.1 n)
  exact ⟨net _ _ (fun n => (hb n).1) hlim, (dom p C _ _ (env p C.val) hb hlim).2⟩

theorem lowerTrialRegular_of_cavity (weak : WeakLawsStatement)
    (recursion : FiniteRecursionStatement) (gram : LowerEnclosedGramStatement)
    (bounds : LowerCavityBoundsStatement) (orderInt : LowerOrderIntegralStatement) :
    LowerTrialRegularStatement := by
  intro p
  have : BorelSpace OrderLaw := (weak.1 UnitQ).1
  have hb (ν : OrderLaw) :
      LipschitzWith 1 (phi p ν) ∧ ∀ h, ‖phi p ν h‖ ≤ lowerEnvelope p 1 h := by
    have he : cavityI p (rpc ν) = phi p ν := funext fun h => ((recursion.2 p).2 ν h).1
    rw [← he]
    exact bounds p 1 le_rfl _ (gram ⟨1, le_rfl⟩ ν).1
  have hcont := (recursion.1 p).1.1
  have hj : Continuous (Function.uncurry (phi p)) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun ν => (hb ν).1) hcont
  exact ⟨hj.measurable, fun ν => (hb ν).2, (recursion.1 p).2.2,
    fun h Y => orderInt Y _ (hcont h)⟩

theorem lowerJointIntegral_of_envelope (trial : LowerTrialRegularStatement)
    (env : LowerEnvelopeIntegralStatement) : LowerJointIntegralStatement := by
  intro p Y
  exact ((env p 1).comp_snd Y.toMeasure).mono' (trial p).1.aestronglyMeasurable
    (ae_of_all _ fun x => (trial p).2.1 x.1 x.2)

theorem lowerInterchange_of_joint (joint : LowerJointIntegralStatement) :
    LowerInterchangeStatement := by
  intro p Y
  have hj := joint p Y
  exact ⟨hj.integral_prod_left, hj.integral_prod_right, integral_integral_swap hj⟩

theorem lowerValue_of_interchange (swap : LowerInterchangeStatement)
    (momentInt : LowerMomentIntegralStatement) (penalty : LowerIntegratePenaltyStatement) :
    LowerValueStatement := by
  intro p Y
  have hs := swap p Y
  have ha := penalty Y _ _ (p.t / 4) hs.1 (momentInt Y)
  exact ⟨ha.1, ha.2.trans (congrArg (fun b => b - p.t / 4 *
    (1 - ∫ ν, moment ν 2 ∂Y.toMeasure)) hs.2.2)⟩

end Parisi
