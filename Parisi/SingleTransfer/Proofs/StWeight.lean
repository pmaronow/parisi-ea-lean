module
public import Parisi.SingleTransfer.Statements.Basic

namespace Parisi.SingleTransfer.Proofs

open Parisi

private lemma partition_pos_spin {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) : 0 < partition H := by
  unfold partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos (H σ)) ⟨fun _ => true, Finset.mem_univ _⟩

private lemma weight_generic {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) :
    (∀ σ, 0 < Real.exp (H σ) / partition H) ∧
      ∑ σ, Real.exp (H σ) / partition H = 1 := by
  have hZ : partition H ≠ 0 := ne_of_gt (partition_pos_spin H)
  refine ⟨fun σ => div_pos (Real.exp_pos (H σ)) (partition_pos_spin H), ?_⟩
  rw [← Finset.sum_div]
  show (∑ σ, Real.exp (H σ)) / partition H = 1
  exact div_self hZ

public theorem StWeight : Parisi.StWeightStatement := by
  intro p d L s e
  simp only [Parisi.ST.wt]
  exact weight_generic _

end Parisi.SingleTransfer.Proofs
