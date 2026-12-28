module
public import Parisi.WeightedInterpolation.Statements.Insertion
public import Parisi.WeightedInterpolation.Assembly.Insertion

namespace Parisi.WeightedInterpolation.Proofs

open MeasureTheory ProbabilityTheory

private theorem scale_identity {S : Type} [Fintype S] (G : S → ℝ) (M : Matrix S S ℝ)
    (s : ℝ) (i : S) :
    G i * (s * M i i - ∑ z, G z * (s * M i z)) = s * (G i * (M i i - ∑ z, G z * M i z)) := by
  have h : ∑ z, G z * (s * M i z) = s * ∑ z, G z * M i z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h]
  ring

private theorem pointwise_insert {S : Type} [Fintype S] (w b : S → ℝ) {n : ℕ}
    (U : Factor S n) (s : ℝ) (i : S) (g : Draw n) :
    OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g i *
      (OAI.IsingPerceptron.gaussianCross U (fun j k => s * U j k) i i -
        ∑ z, OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g z *
          OAI.IsingPerceptron.gaussianCross U (fun j k => s * U j k) i z) =
      s * row (tilt w b U s g) (gram U) i := by
  simp only [row, tilt_eq_ip, cross_eq_scaled]
  exact scale_identity (fun z => OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g z)
    (gram U) s i

private theorem insert_row_pi {S : Type} [Fintype S] (w b : S → ℝ) (hw : Weights w)
    {n : ℕ} (U : Factor S n) (s : ℝ) (i : S) :
    (∫ g, tilt w b U s g i * field U g i ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) =
      s * ∫ g, row (tilt w b U s g) (gram U) i
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  have hins := OAI.IsingPerceptron.gaussian_gibbs_insertion (toReference hw) b U
    (fun j k => s * U j k) i
  have p1 : ∀ g : Draw n, tilt w b U s g i * field U g i =
      OAI.IsingPerceptron.linearGaussian U g i *
        OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g i := by
    intro g
    rw [tilt_eq_ip]
    exact mul_comm _ _
  have e1 : (∫ g, tilt w b U s g i * field U g i
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) =
      ∫ g, OAI.IsingPerceptron.linearGaussian U g i *
        OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g i
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) :=
    integral_congr_ae (ae_of_all _ p1)
  have e3 : (∫ g, OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g i *
        (OAI.IsingPerceptron.gaussianCross U (fun j k => s * U j k) i i -
          ∑ z, OAI.IsingPerceptron.gaussianGibbs w b (fun j k => s * U j k) g z *
            OAI.IsingPerceptron.gaussianCross U (fun j k => s * U j k) i z)
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) =
      ∫ g, s * row (tilt w b U s g) (gram U) i
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) :=
    integral_congr_ae (ae_of_all _ (pointwise_insert w b U s i))
  exact e1.trans (hins.trans (e3.trans (integral_const_mul s _)))

public theorem InsertRow : Parisi.WeightedInterpolation.InsertRowStatement := by
  intro S _ w hw b n U s _ i _ _
  rw [productLaw n]
  exact insert_row_pi w b hw U s i

end Parisi.WeightedInterpolation.Proofs
