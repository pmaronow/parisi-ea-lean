module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private lemma joint_hasDerivAt {U : Type} [Fintype U] (p : ℝ → U → ℝ) (g : U → ℝ)
    (hp : ∀ u, HasDerivAt (fun s => p s u) (p 0 u * (g u - av (p 0) g)) 0)
    {n : ℕ} (t : Fin n → U) :
    HasDerivAt (fun s => joint (p s) t) (joint (p 0) t * slope (p 0) g t) 0 := by
  have h : HasDerivAt (fun s => ∏ a : Fin n, p s (t a))
      (∑ i ∈ (Finset.univ : Finset (Fin n)),
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, p 0 (t j)) •
          (p 0 (t i) * (g (t i) - av (p 0) g))) 0 :=
    HasDerivAt.fun_finsetProd (f := fun a s => p s (t a))
      (f' := fun a => p 0 (t a) * (g (t a) - av (p 0) g)) (fun a _ => hp (t a))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, p 0 (t j)) •
          (p 0 (t i) * (g (t i) - av (p 0) g))
        = joint (p 0) t * (g (t i) - av (p 0) g) := by
    intro i _
    have e : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, p 0 (t j)) * p 0 (t i)
        = joint (p 0) t :=
      Finset.prod_erase_mul _ (fun j => p 0 (t j)) (Finset.mem_univ i)
    rw [smul_eq_mul, ← mul_assoc, e]
  have hval : (∑ i ∈ (Finset.univ : Finset (Fin n)),
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, p 0 (t j)) •
          (p 0 (t i) * (g (t i) - av (p 0) g)))
      = joint (p 0) t * slope (p 0) g t := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, slope, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hval] at h
  exact h

public theorem pinRemovalProduct : Parisi.pinRemovalProductStatement := by
  unfold Parisi.pinRemovalProductStatement
  intro U _ p g hp n t
  exact joint_hasDerivAt p g hp t

end Parisi.PinRemoval.Proofs
