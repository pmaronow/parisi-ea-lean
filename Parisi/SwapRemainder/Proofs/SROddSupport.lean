module
public import Parisi.SwapRemainder.Statements.OddTail

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem first_mul {n : ℕ} {F G : Spatial.Test d L}
    (hF : Spatial.First n F) (hG : Spatial.First n G) :
    Spatial.First n (fun σ => F σ * G σ) := by
  intro σ τ h
  show F σ * G σ = F τ * G τ
  rw [hF σ τ h, hG σ τ h]

private theorem first_neg {n : ℕ} {F : Spatial.Test d L}
    (hF : Spatial.First n F) : Spatial.First n (fun σ => -F σ) := by
  intro σ τ h
  show -F σ = -F τ
  rw [hF σ τ h]

private theorem first_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Spatial.Test d L}
    (hf : ∀ i, Spatial.First n (f i)) :
    Spatial.First n (fun σ => ∑ i ∈ s, f i σ) := by
  intro σ τ h
  show ∑ i ∈ s, f i σ = ∑ i ∈ s, f i τ
  exact Finset.sum_congr rfl (fun i _ => hf i σ τ h)

private theorem first_swap {n : ℕ} {F : Spatial.Test d L} (x y : Torus d L)
    (hF : Spatial.First n F) : Spatial.First n (Spatial.swapTest x y F) := by
  intro σ τ h
  show F (fun i => σ i ∘ Equiv.swap x y) = F (fun i => τ i ∘ Equiv.swap x y)
  exact hF (fun i => σ i ∘ Equiv.swap x y) (fun i => τ i ∘ Equiv.swap x y)
    (fun i hi => congrArg (· ∘ Equiv.swap x y) (h i hi))

public theorem SROddSupport : Parisi.SROddSupportStatement := by
  unfold Parisi.SROddSupportStatement
  intro d L n N F b s hF hI hM
  have hInt : ∀ x y, Spatial.First n (Spatial.interaction N F x y) := by
    intro x y
    exact first_mul (first_mul (hF x) (hM x y)) (hI y)
  refine ⟨hInt, ?_, ?_⟩
  · intro y
    show Spatial.First n (fun σ => ∑ x, Spatial.interaction N F x y σ)
    exact first_sum Finset.univ (fun x => hInt x y)
  · intro y
    have hSw : ∀ z, Spatial.First n
        (fun σ => Spatial.oneSwap b s y (fun τ => Spatial.matrix N.chain τ false z y) σ) :=
      fun z => first_swap (y + b) (y + b + s) (hM z y)
    have hSum : Spatial.First n (fun σ => ∑ z, Spatial.oneSwap b s y
        (fun τ => Spatial.matrix N.chain τ false z y) σ * F σ z) :=
      first_sum Finset.univ (f := fun z σ => Spatial.oneSwap b s y
        (fun τ => Spatial.matrix N.chain τ false z y) σ * F σ z)
        (fun z => first_mul (hSw z) (hF z))
    have hNeg : Spatial.First n (fun σ => -N.input.value σ y) := first_neg (hI y)
    exact first_mul hNeg hSum

end Parisi.SwapRemainder.Proofs
