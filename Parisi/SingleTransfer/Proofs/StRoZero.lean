module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem rot_zero_eq_fst {d : Dim} {L : Side} (Z : Finset (Parisi.ST.Col d L))
    (w y : Parisi.ST.W d L) : Parisi.ST.rot Z 0 w y = w := by
  funext i
  unfold Parisi.ST.rot
  split_ifs <;> simp

private theorem roSwap_zero_fst {d : Dim} {L : Side} (Z : Finset (Parisi.ST.Col d L))
    (x : Parisi.ST.RoPair d L) : (Parisi.ST.roSwap Z 0 x).1 = x.1 := by
  show Parisi.ST.rot Z 0 x.1 x.2 = x.1
  exact rot_zero_eq_fst Z x.1 x.2

private theorem roValue_zero_eq {d : Dim} {L : Side} (Z : Finset (Parisi.ST.Col d L))
    (P f : Parisi.ST.Obs d L) (x : Parisi.ST.RoPair d L) :
    Parisi.ST.roValue Z P f 0 x = Parisi.ST.roMean (P x.1) (f x.1) := by
  unfold Parisi.ST.roValue
  rw [roSwap_zero_fst]

private theorem μ_isProbabilityMeasure (d : Dim) (L : Side) :
    IsProbabilityMeasure (Parisi.ST.μ d L) := by
  unfold Parisi.ST.μ
  infer_instance

private theorem integral_fst_prod_eq {d : Dim} {L : Side} (g : Parisi.ST.W d L → ℝ) :
    ∫ x, g x.1 ∂(Parisi.ST.μ d L).prod (Parisi.ST.μ d L) = ∫ w, g w ∂Parisi.ST.μ d L := by
  have := μ_isProbabilityMeasure d L
  rw [integral_fun_fst, probReal_univ, one_smul]

public theorem StRoZero : Parisi.StRoZeroStatement := by
  unfold Parisi.StRoZeroStatement
  intro d L Z P f _ _ _
  unfold Parisi.ST.roAvg Parisi.ST.roLaw Parisi.ST.roFixed
  simp only [roValue_zero_eq]
  exact integral_fst_prod_eq (fun w => Parisi.ST.roMean (P w) (f w))

end Parisi.SingleTransfer.Proofs
