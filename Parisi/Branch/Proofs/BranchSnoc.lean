module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

private def snocE (X : Type) (n : ℕ) : (Fin n → X) × X ≃ (Fin (n+1) → X) where
  toFun v := Fin.snoc v.1 v.2
  invFun u := (Fin.init u, u (Fin.last n))
  left_inv v := by simp
  right_inv u := by simp

private theorem snocE_apply {X : Type} {n : ℕ} (v : (Fin n → X) × X) :
    snocE X n v = Fin.snoc v.1 v.2 := rfl

private theorem mass_snoc {X : Type} [Fintype X] {n : ℕ} (w : X → ℝ) (v : (Fin n → X) × X) :
    mass w (Fin.snoc v.1 v.2) = mass w v.1 * w v.2 := by
  unfold mass
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem cavg_snoc {X : Type} [Fintype X] {n : ℕ} (w : X → ℝ)
    (f : (Fin (n+1) → X) → ℂ) :
    cavg (mass w) f = cavg (joint w n) (f ∘ oldLast) := by
  unfold cavg
  symm
  apply Fintype.sum_equiv (snocE X n)
  intro v
  simp only [joint, oldLast, Function.comp_apply, snocE_apply, mass_snoc]

private theorem avg_snoc {X : Type} [Fintype X] {n : ℕ} (w : X → ℝ)
    (f : (Fin (n+1) → X) → ℝ) :
    avg (mass w) f = avg (joint w n) (f ∘ oldLast) := by
  unfold avg
  symm
  apply Fintype.sum_equiv (snocE X n)
  intro v
  simp only [joint, oldLast, Function.comp_apply, snocE_apply, mass_snoc]

public theorem BranchSnoc : Parisi.BranchSnocStatement := by
  unfold Parisi.BranchSnocStatement
  intro X _ w n
  unfold Parisi.Branch.splitLast
  exact ⟨fun f => cavg_snoc w f, fun f => avg_snoc w f⟩

end Parisi.Branch.Proofs
