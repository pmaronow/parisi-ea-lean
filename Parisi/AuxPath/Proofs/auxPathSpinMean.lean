module
public import Parisi.AuxPath.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.AuxPath.Proofs

private theorem cube_countable (d : Dim) (L : Side) :
    Countable (Parisi.AuxPath.Cube d L) := by
  infer_instance

private theorem abs_le_abs_sum (d : Dim) (L : Side) (B : Parisi.AuxPath.Cube d L → ℝ)
    (σ : Parisi.AuxPath.Cube d L) : |B σ| ≤ ∑ τ, |B τ| :=
  Finset.single_le_sum (f := fun τ => |B τ|) (fun τ _ => abs_nonneg (B τ))
    (Finset.mem_univ σ)

private theorem const_allowed (d : Dim) (L : Side) (j : ℕ)
    (B : Parisi.AuxPath.Cube d L → ℝ) :
    Parisi.AuxPath.allowed (d := d) (L := L) (j := j) (fun _ => B) (∑ σ, |B σ|) := by
  refine ⟨Finset.sum_nonneg (fun σ _ => abs_nonneg (B σ)), ?_, fun _ σ => abs_le_abs_sum d L B σ⟩
  have := cube_countable d L
  exact (measurable_of_countable B).comp measurable_snd

public theorem auxPathSpinMean : Parisi.auxPathSpinMeanStatement := by
  intro hWalk hSpin d L hA H B j hj x
  have hG : Parisi.AuxPath.goodCurve H 1 j := hWalk d L hA H 1 j hj
  have hline : Parisi.AuxPath.spinLine H B j x =
      Parisi.AuxPath.curve H 1 x (fun _ => B) := hSpin hWalk d L hA H B j hj x
  have key : deriv (Parisi.AuxPath.curve H 1 x (fun _ => B)) 0 =
      Parisi.AuxPath.walk H 1 j x (fun _ => B) :=
    (hG x (fun _ => B) (∑ σ, |B σ|) (const_allowed d L j B)).2.2
  unfold Parisi.AuxPath.dOne
  rw [hline]
  exact key

end Parisi.AuxPath.Proofs
