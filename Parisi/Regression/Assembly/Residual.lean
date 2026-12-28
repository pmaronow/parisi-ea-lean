module
public import Parisi.Regression.Statements.Residual

public section
open MeasureTheory
namespace Parisi
open Local Contracts

theorem RegSecondMoments_of_rows (rows : RegRowsStatement)
    (scalar : RegScalarVarianceStatement) (slope : RegSlopeStatement)
    (cov : RegCovarianceStatement) : RegSecondMomentsStatement := by
  intro p C s
  have r := rows p C s
  have h := fun j => scalar p.γ (regV p s j) p.hγ (r.1 j)
  have b := slope p C s r (fun j => ⟨(h j).1, (h j).2.1⟩)
  exact ⟨r, b, cov p C s r (fun j => (h j).1) b⟩

theorem RegResidualSum_of_scalar (rows : RegRowsStatement)
    (scalar : RegScalarVarianceStatement) (dec : RegDecomposeStatement) :
    RegResidualSumStatement := by
  intro p C s
  exact dec p C s fun j => (scalar _ _ p.hγ ((rows p C s).1 j)).2.2

theorem RegConditional_of_sum (decomp : RegResidualSumStatement)
    (bil : RegBilinearStatement) (splitProd : RegProductSplitStatement) :
    RegConditionalStatement := by
  intro gauss p C s ω a x
  have h := gauss.2.2.1 s.U (regCoeff p s ω a x.2)
  have eq := funext (splitProd p C s ω a x (decomp p C s x))
  dsimp only
  rw [eq]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2, bil p C s ω a x.2, ← Complex.exp_add]
  unfold regZ
  rw [add_assoc]

end Parisi
