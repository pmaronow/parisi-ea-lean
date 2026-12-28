module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

open Parisi

private theorem sign_sum_bool_exp (a : ℝ) :
    ∑ b : Bool, Real.exp (a * sign b) = 2 * Real.cosh a := by
  have h1 : sign true = 1 := by simp [sign]
  have h2 : sign false = -1 := by simp [sign]
  rw [Real.cosh_eq]
  simp only [Fintype.sum_bool, h1, h2, mul_one, mul_neg]
  ring

private theorem sum_spin_exp_eq_prod {W : Type} [Fintype W] [DecidableEq W] (a : W → ℝ) :
    ∑ σ : W → Bool, Real.exp (∑ j, a j * sign (σ j)) = ∏ j, 2 * Real.cosh (a j) := by
  calc ∑ σ : W → Bool, Real.exp (∑ j, a j * sign (σ j))
      = ∑ x : W → Bool, ∏ j, Real.exp (a j * sign (x j)) := by
        simp only [Real.exp_sum]
    _ = ∏ j, ∑ b : Bool, Real.exp (a j * sign b) :=
        (Fintype.prod_sum (fun j (b : Bool) => Real.exp (a j * sign b))).symm
    _ = ∏ j, 2 * Real.cosh (a j) :=
        Finset.prod_congr rfl fun j _ => sign_sum_bool_exp (a j)

public theorem nfIsolates : Parisi.nfIsolatesStatement := by
  unfold Parisi.nfIsolatesStatement
  intro hK p W _ _ z hE
  unfold Parisi.nfIsolates
  intro τ
  unfold Parisi.Contracts.SpinKernelStatement at hK
  obtain ⟨hS, -⟩ := hK
  have hfield : ∀ σ : W → Bool, profileEnergy p (0 : Profile W) z σ =
      ∑ j, Real.sqrt p.γ * z (.inl j) * sign (σ j) :=
    fun σ => congrFun hE σ
  have hpart : partition (profileEnergy p (0 : Profile W) z) =
      ∏ j, 2 * Real.cosh (Real.sqrt p.γ * z (.inl j)) := by
    unfold partition
    simp only [hfield]
    exact sum_spin_exp_eq_prod (fun j => Real.sqrt p.γ * z (.inl j))
  have hB := (hS W (profileEnergy p (0 : Profile W) z)).2.2.1 τ
  rw [hB, hpart, hfield τ, Real.exp_sum, Finset.prod_div_distrib]

end Parisi.NearFull.Proofs
