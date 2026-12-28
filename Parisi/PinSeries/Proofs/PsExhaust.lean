module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open MeasureTheory Filter Topology
open scoped Classical

private lemma indicator_finset_eq_sum {X : Type} (S : Finset X) (g : X → ℝ) :
    (↑S : Set X).indicator g = fun x => ∑ α ∈ S, ({α} : Set X).indicator g x := by
  funext x
  simp [Set.indicator_apply]

private lemma integral_finset_indicator {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (S : Finset X) (g : X → ℝ)
    (hg : Integrable g μ) :
    ∫ x, (↑S : Set X).indicator g x ∂μ = ∑ α ∈ S, μ.real {α} * g α := by
  rw [indicator_finset_eq_sum S g, integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_indicator (measurableSet_singleton α), integral_singleton, smul_eq_mul]
  · intro α _
    exact hg.indicator (measurableSet_singleton α)

private lemma mem_psBox_of_sum_le {d : Dim} (x : Parisi.Spatial.Leaves d) (r : ℕ)
    (hr : ∑ j, x j ≤ r) : x ∈ Parisi.psBox d r := by
  unfold Parisi.psBox
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have h1 : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (f := fun j => x j) (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  omega

public theorem PsExhaust : Parisi.PsExhaustStatement := by
  unfold Parisi.PsExhaustStatement
  intro d w f hf
  have hsum : ∀ r : ℕ, ∑ α : Parisi.PsLeaf d r, w.toMeasure.real {α.val} * f α.val
      = ∫ x, (↑(Parisi.psBox d r) : Set _).indicator f x ∂w.toMeasure := by
    intro r
    rw [integral_finset_indicator w.toMeasure (Parisi.psBox d r) f hf,
      Finset.sum_coe_sort (Parisi.psBox d r) (fun a => w.toMeasure.real {a} * f a)]
  refine (tendsto_congr hsum).mpr ?_
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun r => hf.aestronglyMeasurable.indicator (Finset.measurableSet _))
    hf.norm (fun r => Filter.Eventually.of_forall fun x => norm_indicator_le_norm_self f x) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨∑ j, x j, fun r hr => ?_⟩
  exact (Set.indicator_of_mem (Finset.mem_coe.2 (mem_psBox_of_sum_le x r hr)) f).symm

end Parisi.PinSeries.Proofs
