module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open scoped Classical
open Parisi Parisi.Spatial Parisi.PC

variable {d : Dim} {L : Side}

private lemma numerator_mul_expZ (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (e : Env d L) (A : Finset (Torus d L))
    (hZ : expZ p i B e ≠ 0) :
    numerator p i B F e A * expZ p i B e =
      ∑ σ, if expNeg B σ = A then F σ * Real.exp (expH0 p i B e σ) else 0 := by
  show (∑ σ, if expNeg B σ = A then F σ * Real.exp (expH0 p i B e σ) else 0) /
      expZ p i B e * expZ p i B e = _
  exact div_mul_cancel₀ _ hZ

private lemma expNeg_mem (B : Finset (Torus d L)) (σ : Spin (Torus d L)) :
    expNeg B σ ∈ B.powerset :=
  Finset.mem_powerset.2 (Finset.filter_subset _ _)

private lemma regroup (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (s : B → ℝ) (r : ℝ) (e : Env d L)
    (w : Spin (Torus d L) → ℝ)
    (hw : ∀ σ, w σ = r * Real.exp (expH0 p i B e σ) * expPart B s (expNeg B σ)) :
    ∑ σ, F σ * w σ = ∑ A ∈ B.powerset,
      ∑ σ, if expNeg B σ = A then r * (F σ * Real.exp (expH0 p i B e σ)) * expPart B s A
        else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hw σ, Finset.sum_ite_eq]
  simp only [expNeg_mem B σ, ↓reduceIte]
  ring

public theorem PCExpFiber : Parisi.PCExpFiberStatement := by
  intro p d L B i e s r w hZ hw F
  have hZne : expZ p i B e ≠ 0 := hZ.ne'
  have hA : ∀ A : Finset (Torus d L),
      ∑ σ, (if expNeg B σ = A then r * (F σ * Real.exp (expH0 p i B e σ)) * expPart B s A
        else 0) =
      r * expZ p i B e * (numerator p i B F e A * expPart B s A) := by
    intro A
    have h1 : ∀ σ : Spin (Torus d L),
        (if expNeg B σ = A then r * (F σ * Real.exp (expH0 p i B e σ)) * expPart B s A
          else 0) =
        (r * expPart B s A) *
          (if expNeg B σ = A then F σ * Real.exp (expH0 p i B e σ) else 0) := by
      intro σ
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun σ _ => h1 σ), ← Finset.mul_sum,
      ← numerator_mul_expZ p i B F e A hZne]
    ring
  rw [regroup p i B F s r e w hw, Finset.sum_congr rfl (fun A _ => hA A), ← Finset.mul_sum]
  rfl

end Parisi.PinCoefficients.Proofs
