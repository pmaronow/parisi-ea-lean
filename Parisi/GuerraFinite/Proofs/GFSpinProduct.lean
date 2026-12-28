module
public import Parisi.GuerraFinite.Statements.Sections

namespace Parisi.GuerraFinite.Proofs

private lemma exp_terminal_eq (t : ℝ) :
    Real.exp (Parisi.Cascade.terminal t) = Real.exp t + Real.exp (-t) := by
  unfold Parisi.Cascade.terminal
  rw [Real.exp_log (mul_pos two_pos (Real.cosh_pos t)), Real.cosh_eq]
  ring

private lemma site_sum (t : ℝ) :
    ∑ b : Bool, Real.exp (t * Parisi.sign b) = Real.exp (Parisi.Cascade.terminal t) := by
  have h1 : Parisi.sign true = 1 := by simp [Parisi.sign]
  have h2 : Parisi.sign false = -1 := by simp [Parisi.sign]
  rw [Fintype.sum_bool, h1, h2, mul_one, mul_neg_one, exp_terminal_eq]

private lemma exp_gfField {V : Type} [Fintype V] (x : V → ℝ) (σ : Parisi.Spin V) :
    Real.exp (Parisi.gfField x σ) = ∏ i, Real.exp (x i * Parisi.sign (σ i)) := by
  unfold Parisi.gfField
  exact Real.exp_sum _ _

public theorem GFSpinProduct : Parisi.GFSpinProductStatement := by
  unfold Parisi.GFSpinProductStatement
  intro V _ _ x
  unfold Parisi.partition
  calc ∑ σ : Parisi.Spin V, Real.exp (Parisi.gfField x σ)
      = ∑ σ : Parisi.Spin V, ∏ i, Real.exp (x i * Parisi.sign (σ i)) :=
        Finset.sum_congr rfl (fun σ _ => exp_gfField x σ)
    _ = ∏ i, ∑ b : Bool, Real.exp (x i * Parisi.sign b) :=
        (Fintype.prod_sum (fun i b => Real.exp (x i * Parisi.sign b))).symm
    _ = ∏ i, Real.exp (Parisi.Cascade.terminal (x i)) :=
        Finset.prod_congr rfl (fun i _ => site_sum (x i))
    _ = Real.exp (∑ i, Parisi.Cascade.terminal (x i)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (Parisi.gfSiteSum Parisi.Cascade.terminal x) := rfl

end Parisi.GuerraFinite.Proofs
