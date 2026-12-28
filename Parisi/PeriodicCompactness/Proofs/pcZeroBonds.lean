module
public import Parisi.PeriodicCompactness.Statements.Lift

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory ProbabilityTheory

private lemma ae_eval_zero_of_dirac {ι : Type} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (h : μ i = Measure.dirac 0) :
    ∀ᵐ ω ∂Measure.infinitePi μ, ω i = 0 := by
  have hm : Measurable (fun ω : ι → ℝ => ω i) := measurable_pi_apply i
  have hset : MeasurableSet {x : ℝ | x = 0} := measurableSet_eq_fun measurable_id measurable_const
  have hmap : (Measure.infinitePi μ).map (fun ω : ι → ℝ => ω i) = Measure.dirac 0 := by
    rw [Measure.infinitePi_map_eval, h]
  refine (ae_map_iff hm.aemeasurable hset).1 ?_
  rw [hmap]
  exact (ae_dirac_iff hset).2 rfl

private lemma ae_bond_zero {α : Type} [AddGroup α] (K : α → ℝ) (t γ : ℝ)
    (e : SpinGlass.Bond α) (hK : K (e.val.out.2 - e.val.out.1) = 0) :
    ∀ᵐ ω ∂SpinGlass.disorderLaw K t γ, ω (Sum.inl e) = 0 := by
  unfold SpinGlass.disorderLaw
  refine ae_eval_zero_of_dirac _ (Sum.inl e) ?_
  show gaussianReal 0 (Real.toNNReal (t * K (e.val.out.2 - e.val.out.1))) = _
  rw [hK, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var]

public theorem pcZeroBonds : Parisi.pcZeroBondsStatement := by
  unfold Parisi.pcZeroBondsStatement
  intro p V _ _ K
  classical
  refine ae_all_iff.2 fun e => ?_
  by_cases hK : K (e.val.out.2 - e.val.out.1) = 0
  · filter_upwards [ae_bond_zero K p.t p.γ e hK] with ω hω
    intro _
    exact hω
  · filter_upwards with ω
    intro h
    exact absurd h hK

end Parisi.PeriodicCompactness.Proofs
