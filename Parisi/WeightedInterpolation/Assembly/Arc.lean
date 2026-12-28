module
public import Parisi.WeightedInterpolation.Statements.Arc
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Parisi.WeightedInterpolation

theorem sampleDerivative_of_calculus (hd : LogDerivativeStatement) (ha : ArcCalculusStatement) :
    SampleDerivativeStatement := by
  intro S _ w hw n U V z u hu
  let x := fun a : ℝ => mix U V (Real.sqrt a) (Real.sqrt (1-a)) z
  obtain ⟨hx, hv⟩ := ha S (field U z.1) (field V z.2) u hu
  have h := hd S w hw x _ u hx
  rw [hv] at h
  exact h

theorem arcContinuity_of_bounds (hc : SampleContinuousStatement) (hb : SampleBoundStatement)
    (hi : BudgetIntegralStatement) : ArcContinuityStatement := by
  intro S _ w hw n U V
  have hm (u : ℝ) : AEStronglyMeasurable (path w U V u) (joint n) :=
    (hc S w hw n U V (Real.sqrt u) (Real.sqrt (1-u))).1.aestronglyMeasurable
  have hdom : Integrable (fun z => |logZ w 0| + budget U V z) (joint n) :=
    (integrable_const _).add (hi S n U V)
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ z ∂joint n, ‖path w U V u z‖ ≤ |logZ w 0| + budget U V z := by
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    apply (hb S w hw n U V (Real.sqrt u) (Real.sqrt (1-u)) z).2.2
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact hu.2
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact sub_le_self _ hu.1
  refine ⟨continuousOn_of_dominated (F := path w U V) (fun u _ => hm u) he hdom ?_,
    fun u hu => hdom.mono' (hm u) (he u hu)⟩
  exact ae_of_all _ fun z => ((hc S w hw n U V 0 0).2.2.2.2 z).continuousOn

theorem arcDerivative_of_domination (hc : SampleContinuousStatement) (hb : SampleBoundStatement)
    (hi : BudgetIntegralStatement) (hlog : ArcContinuityStatement)
    (hd : SampleDerivativeStatement) (hs : SpeedBoundStatement) : ArcDerivativeStatement := by
  intro S _ w hw n U V u hu
  obtain ⟨K, J, hJ, hj, hk⟩ := hs u hu
  obtain ⟨_, hL, hR, _⟩ := hc S w hw n U V (Real.sqrt u) (Real.sqrt (1-u))
  have hv : Continuous (velocity w U V u) :=
    (continuous_const.mul hL).sub (continuous_const.mul hR)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := path w U V) (F' := velocity w U V) (μ := joint n) (bound := fun z => K * budget U V z)
    hJ (Eventually.of_forall fun a =>
      (hc S w hw n U V (Real.sqrt a) (Real.sqrt (1-a))).1.aestronglyMeasurable)
    ((hlog S w hw n U V).2 u (Ioo_subset_Icc_self hu)) hv.aestronglyMeasurable
    ?_ ((hi S n U V).const_mul K) ?_
  · refine ae_of_all _ fun z a ha => ?_
    have h := hb S w hw n U V (Real.sqrt a) (Real.sqrt (1-a)) z
    rw [Real.norm_eq_abs]
    exact hk a ha _ _ _ h.1 h.2.1
  · exact ae_of_all _ fun z a ha => hd S w hw n U V z a (hj ha)

end Parisi.WeightedInterpolation
