module
public import Parisi.PinLikelihood.Statements.Pin

namespace Parisi.PinLikelihood.Proofs

private lemma exp_shift_ratio {V : Type} [Fintype V] [DecidableEq V]
    (H K : Spin V → ℝ) (c : ℝ) (h : ∀ σ, H σ = K σ + c) (σ : Spin V) :
    Real.exp (H σ) / ∑ τ, Real.exp (H τ) = Real.exp (K σ) / ∑ τ, Real.exp (K τ) := by
  have hH : ∀ τ, Real.exp (H τ) = Real.exp (K τ) * Real.exp c := fun τ => by
    rw [h τ, Real.exp_add]
  have hsum : ∑ τ, Real.exp (H τ) = (∑ τ, Real.exp (K τ)) * Real.exp c := by
    simp only [hH, Finset.sum_mul]
  rw [hH σ, hsum, mul_div_mul_right _ _ (Real.exp_pos c).ne']

private lemma boltzmann_congr_of_ratio {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (H K : X → ℝ)
    (h : ∀ x, Real.exp (H x) / ∑ y, Real.exp (H y) = Real.exp (K x) / ∑ y, Real.exp (K y)) :
    boltzmann H = boltzmann K := by
  have hfun : ∀ x, ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)) =
      ENNReal.ofReal (Real.exp (K x) / ∑ y, Real.exp (K y)) := fun x => by
    rw [h x]
  simp only [boltzmann, hfun]

public theorem plBoltzmannShift : Parisi.plBoltzmannShiftStatement := by
  unfold Parisi.plBoltzmannShiftStatement
  intro _ V _ _ H K c hshift
  exact boltzmann_congr_of_ratio H K (fun σ => exp_shift_ratio H K c hshift σ)

end Parisi.PinLikelihood.Proofs
