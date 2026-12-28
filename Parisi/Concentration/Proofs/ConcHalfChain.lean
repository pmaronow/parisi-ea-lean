module
public import Parisi.Concentration.Statements.Entropy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Parisi.Concentration.Proofs

open Parisi Parisi.Local

private theorem halfChain_sq {n : ℕ} (Z : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) :
    Real.exp (a / 2 * Z x) ^ 2 = Real.exp (a * Z x) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem halfChain_hasFDerivAt {n : ℕ} (Z : (Fin n → ℝ) → ℝ)
    (hZ : Differentiable ℝ Z) (b : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (concTilt b Z) (Real.exp (b * Z x) • (b • fderiv ℝ Z x)) x := by
  have h1 : HasFDerivAt (fun y => b * Z y) (b • fderiv ℝ Z x) x :=
    ((hZ x).hasFDerivAt).const_mul b
  exact h1.exp

private theorem halfChain_energy {n : ℕ} (Z : (Fin n → ℝ) → ℝ)
    (hZ : Differentiable ℝ Z) (a : ℝ) (x : Fin n → ℝ) :
    energyGrad (concTilt (a / 2) Z) x = a ^ 2 / 4 * concTilt a Z x * energyGrad Z x := by
  unfold energyGrad
  rw [(halfChain_hasFDerivAt Z hZ (a / 2) x).fderiv]
  unfold concTilt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_apply, smul_eq_mul]
  rw [← halfChain_sq Z a x]
  ring

public theorem ConcHalfChain : Parisi.ConcHalfChainStatement := by
  intro n Z hZ a
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (halfChain_hasFDerivAt Z hZ (a / 2) x).differentiableAt
  · funext x
    exact halfChain_sq Z a x
  · intro x
    exact halfChain_energy Z hZ a x

end Parisi.Concentration.Proofs
