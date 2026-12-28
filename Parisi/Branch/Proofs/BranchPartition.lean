module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

private theorem sum_extend {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (hb : Function.Bijective (Parisi.Branch.extend i)) (F : Parisi.Spin V → ℝ) :
    ∑ σ, F σ =
      ∑ τ : Parisi.Spin (Parisi.Local.Outside i),
        (F (Parisi.Branch.extend i (τ, true)) + F (Parisi.Branch.extend i (τ, false))) := by
  have key : ∑ y : Parisi.Spin (Parisi.Local.Outside i) × Bool, F (Parisi.Branch.extend i y)
      = ∑ σ, F σ :=
    Fintype.sum_bijective (Parisi.Branch.extend i) hb _ _ (fun _ => rfl)
  rw [← key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  exact Fintype.sum_bool (fun b => F (Parisi.Branch.extend i (τ, b)))

private theorem partition_split {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (hb : Function.Bijective (Parisi.Branch.extend i))
    (E : Parisi.Spin V → ℝ) (H0 s : ℝ)
    (P : Parisi.Spin (Parisi.Local.Outside i) → ℝ)
    (M : Parisi.Spin (Parisi.Local.Outside i) → ℝ)
    (h : ∀ (τ : Parisi.Spin (Parisi.Local.Outside i)) (b : Bool),
      Real.exp (E (Parisi.Branch.extend i (τ, b))) =
        Real.exp H0 * Real.exp (P τ) * (if b then 1 else s * M τ)) :
    Parisi.partition E =
      Real.exp H0 * Parisi.partition P *
        (1 + s * Parisi.Branch.avg (Parisi.Branch.bw P) M) := by
  have hZ : 0 < Parisi.partition P :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ' : Parisi.partition P ≠ 0 := hZ.ne'
  have hdef : Parisi.partition P = ∑ τ, Real.exp (P τ) := rfl
  have hsplit : Parisi.partition E =
      ∑ τ, Real.exp H0 * Real.exp (P τ) * (1 + s * M τ) := by
    show ∑ σ, Real.exp (E σ) = _
    rw [sum_extend i hb (fun σ => Real.exp (E σ))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [h τ true, h τ false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hA : ∑ τ, Real.exp (P τ) * M τ =
      Parisi.partition P * Parisi.Branch.avg (Parisi.Branch.bw P) M := by
    show ∑ τ, Real.exp (P τ) * M τ =
      Parisi.partition P * ∑ x, (Real.exp (P x) / Parisi.partition P) * M x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    field_simp
  rw [hsplit]
  calc ∑ τ, Real.exp H0 * Real.exp (P τ) * (1 + s * M τ)
      = ∑ τ, Real.exp H0 * (Real.exp (P τ) + s * (Real.exp (P τ) * M τ)) :=
        Finset.sum_congr rfl (fun τ _ => by ring)
    _ = Real.exp H0 * ∑ τ, (Real.exp (P τ) + s * (Real.exp (P τ) * M τ)) := by
        rw [Finset.mul_sum]
    _ = Real.exp H0 * (∑ τ, Real.exp (P τ) + s * ∑ τ, Real.exp (P τ) * M τ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = Real.exp H0 * (Parisi.partition P +
          s * (Parisi.partition P * Parisi.Branch.avg (Parisi.Branch.bw P) M)) := by
        rw [hA, ← hdef]
    _ = Real.exp H0 * Parisi.partition P *
          (1 + s * Parisi.Branch.avg (Parisi.Branch.bw P) M) := by
        ring

public theorem BranchPartition : Parisi.BranchPartitionStatement := by
  intro n x z a g hb _hp hexp
  exact partition_split x.i hb (x.energy z) (x.H z) (x.s z) (x.plus a g) (x.M g) hexp

end Parisi.Branch.Proofs
