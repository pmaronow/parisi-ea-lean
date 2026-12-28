module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private theorem branchWeight_partition_pos {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) : 0 < partition H := by
  unfold partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos (H σ))
    ⟨fun _ => true, Finset.mem_univ _⟩

private theorem branchWeight_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) (τ : Spin V) : 0 ≤ bw H τ :=
  div_nonneg (Real.exp_pos _).le (branchWeight_partition_pos H).le

private theorem branchWeight_sum {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) : ∑ τ, bw H τ = 1 := by
  have hZ : 0 < partition H := branchWeight_partition_pos H
  have key : ∑ τ, Real.exp (H τ) / partition H
      = (∑ τ, Real.exp (H τ)) / partition H :=
    (Finset.sum_div _ _ _).symm
  show ∑ τ, Real.exp (H τ) / partition H = 1
  rw [key]
  exact div_self hZ.ne'

public theorem BranchWeight : Parisi.BranchWeightStatement := by
  unfold Parisi.BranchWeightStatement
  intro V _ _ H
  unfold prob
  exact ⟨fun τ => branchWeight_nonneg H τ, branchWeight_sum H⟩

end Parisi.Branch.Proofs
