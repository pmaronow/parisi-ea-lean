module
public import Parisi.SwapRemainder.Statements.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Parisi.SwapRemainder.Proofs

open Set

private lemma srw_iteratedDerivWithin_weighted_sum {X : Type} [Fintype X] (j : ℕ) (c : X → ℝ)
    (g : X → ℝ → ℝ) (hg : ∀ z, ∀ j : ℕ, ContDiffOn ℝ j (g z) (Icc 0 1)) :
    iteratedDerivWithin j (fun θ => ∑ z, g z θ * c z) (Icc 0 1) 0 =
      ∑ z, iteratedDerivWithin j (g z) (Icc 0 1) 0 * c z := by
  have hx : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hcont : ∀ z ∈ (Finset.univ : Finset X),
      ContDiffWithinAt ℝ j (fun θ => g z θ * c z) (Icc 0 1) 0 := fun z _ =>
    (hg z j 0 hx).mul contDiffWithinAt_const
  rw [iteratedDerivWithin_fun_sum (I := Finset.univ) (f := fun z θ => g z θ * c z)
    hx uniqueDiffOn_Icc_zero_one hcont]
  exact Finset.sum_congr rfl (fun z _ => iteratedDerivWithin_mul_const_field (g z) (c z))

private lemma srw_sum_div_swap {X : Type} [Fintype X] (N : ℕ) (c : X → ℝ)
    (G : ℕ → X → ℝ) :
    ∑ j ∈ Finset.range N, (∑ z, G j z * c z) / (j.factorial : ℝ) =
      ∑ z, (∑ j ∈ Finset.range N, G j z / (j.factorial : ℝ)) * c z := by
  simp only [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

public theorem SRWeightedTaylor : Parisi.SRWeightedTaylorStatement := by
  unfold Parisi.SRWeightedTaylorStatement
  intro X _ m c g f hf hg
  have hD : ∀ j : ℕ, iteratedDerivWithin j f (Icc 0 1) 0 =
      ∑ z, iteratedDerivWithin j (g z) (Icc 0 1) 0 * c z := by
    intro j
    have hfeq : f = fun θ => ∑ z, g z θ * c z := funext hf
    rw [hfeq]
    exact srw_iteratedDerivWithin_weighted_sum j c g hg
  have hf1 : f 1 = ∑ z, g z 1 * c z := hf 1
  simp only [hD]
  rw [hf1, srw_sum_div_swap]
  simp only [sub_mul, Finset.sum_sub_distrib]

end Parisi.SwapRemainder.Proofs
