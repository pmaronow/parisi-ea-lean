module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

open Parisi

variable {U W V : Type}

private def spinSplit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) : Spin V ≃ Spin U × Spin W :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow U W Bool)

private theorem partition_split [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ)
    (G : Spin W → ℝ) (h : nfEnergySplit e H F G) :
    partition H = partition F * partition G := by
  unfold partition
  calc ∑ σ : Spin V, Real.exp (H σ)
      = ∑ p : Spin U × Spin W, Real.exp (F p.1 + G p.2) :=
        Fintype.sum_equiv (spinSplit e) _ _ (fun σ => congrArg Real.exp (h σ))
    _ = ∑ a : Spin U, ∑ b : Spin W, Real.exp (F a) * Real.exp (G b) := by
        rw [Fintype.sum_prod_type]
        simp only [Real.exp_add]
    _ = (∑ a : Spin U, Real.exp (F a)) * ∑ b : Spin W, Real.exp (G b) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]

public theorem nfPartition : Parisi.nfPartitionStatement := by
  intro U W V _ _ _ _ _ _ e H F G h
  exact partition_split e H F G h

end Parisi.NearFull.Proofs
