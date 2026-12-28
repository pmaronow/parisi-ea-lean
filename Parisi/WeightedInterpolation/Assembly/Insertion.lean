module
public import Parisi.WeightedInterpolation.Statements.Insertion
public import Parisi.WeightedInterpolation.Assembly.Finite

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.WeightedInterpolation
open OAI.IsingPerceptron

theorem productLaw : ProductLawStatement := by
  intro n
  exact Measure.infinitePi_eq_pi _

variable {S : Type} {n : ℕ}

theorem tilt_eq_ip [Fintype S] (w b : S → ℝ) (U : Factor S n) (s : ℝ) (g : Draw n) (i : S) :
    tilt w b U s g i = gaussianGibbs w b (fun j k => s * U j k) g i := by
  simp only [gaussianGibbs, linearGaussian_scale]
  rfl

theorem cross_eq_scaled (U : Factor S n) (s : ℝ) (i j : S) :
    gaussianCross U (fun a k => s * U a k) i j = s * gram U i j :=
  gaussianCross_scale U s i j

theorem rawRow_of_product (law : ProductLawStatement) : RawRowStatement := by
  intro I _ w hw b m U s i
  rw [law m]
  simp_rw [tilt_eq_ip, mul_comm (gaussianGibbs _ _ _ _ _)]
  exact integrable_linearGaussian_mul_gibbs (toReference hw) b U _ i i

theorem insertion_of_rows (raw : RawRowStatement) (bound : CostRowStatement)
    (insert : InsertRowStatement) : InsertionStatement := by
  intro I _ w hw b m U s hs
  have hf := raw I w hw b m U s
  have hk := bound I w hw b m U s hs
  refine ⟨integrable_finsetSum _ (fun i _ => hf i),
    integrable_finsetSum _ (fun i _ => hk i), ?_⟩
  unfold avg cost
  rw [integral_finsetSum _ (fun i _ => hf i), integral_finsetSum _ (fun i _ => hk i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => insert I w hw b m U s hs i (hf i) (hk i)

end Parisi.WeightedInterpolation
