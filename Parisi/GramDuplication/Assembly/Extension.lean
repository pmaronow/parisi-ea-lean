module
public import Parisi.GramDuplication.Statements.Extension
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

public section
open MeasureTheory
namespace Parisi.GramDuplication

theorem finiteMeasures : FiniteStatement := by
  intro P n
  unfold fresh mixture separate joint
  constructor <;> infer_instance

theorem evaluation_of_tests (hj : JointTestStatement) (hs : SeparateTestStatement) :
    EvaluationStatement := by
  intro P n F f hF hf
  have h (j : ℕ) := hj P n j F f hF hf
  obtain ⟨_, _, _, _, hi, he⟩ := hs P n F f hF hf
  have hsum : Integrable (fun z => F z.1 * f z.2) (∑ j ∈ Finset.Ico 1 n, joint P n j) :=
    integrable_finsetSum_measure.mpr fun j _ => (h j).2.1
  refine ⟨integrable_finsetSum_measure.mpr (fun _ _ => (h n).2.1), hi.add_measure hsum, ?_, ?_⟩
  · unfold fresh
    rw [integral_finsetSum_measure (fun _ _ => (h n).2.1)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, (h n).2.2.2]
  · unfold mixture
    rw [integral_add_measure hi hsum, he, integral_finsetSum_measure (fun j _ => (h j).2.1)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (h j).2.2.2)

theorem balance_of_evaluation (ev : EvaluationStatement) : BalanceStatement := by
  intro P hgg n hn
  obtain ⟨hl, hr⟩ := finiteMeasures P n
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro F f
  have hF : test F := ⟨F.continuous.measurable, ‖F‖, fun x => F.norm_coe_le_norm x⟩
  have hf : test f := ⟨f.continuous.measurable, ‖f‖, fun x => f.norm_coe_le_norm x⟩
  obtain ⟨_, _, h₁, h₂⟩ := ev P n F f hF hf
  rw [h₁, h₂]
  exact hgg n hn F.toContinuousMap f.toContinuousMap

theorem extend_of_balance (ev : EvaluationStatement) (bal : BalanceStatement) :
    ExtendStatement := by
  intro P hgg n hn F f mF mf bF bf
  obtain ⟨_, _, h₁, h₂⟩ := ev P n F f ⟨mF, bF⟩ ⟨mf, bf⟩
  rw [← h₁, ← h₂, bal P hgg n hn]

end Parisi.GramDuplication
