module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open scoped Classical

variable {d : Dim} {L : Side}

private theorem pin_inr (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) (β : B → ℕ)
    (b : Parisi.Edge (Parisi.Torus d L)) :
    Parisi.PC.pinVec p B β (Sum.inr b) = 0 := rfl

private theorem pin_inl (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) (β : B → ℕ)
    (x : Parisi.Torus d L) :
    Parisi.PC.pinVec p B β (Sum.inl x) =
      if h : x ∈ B then -2 * Real.sqrt p.γ * (β ⟨x, h⟩ : ℝ) else 0 := rfl

private theorem sum_features (f : Parisi.Features (Parisi.Torus d L) → ℝ)
    (hf : ∀ b : Parisi.Edge (Parisi.Torus d L), f (Sum.inr b) = 0) :
    ∑ c, f c = ∑ x, f (Sum.inl x) := by
  rw [Fintype.sum_sum_type]
  simp only [hf, Finset.sum_const_zero, add_zero]

private theorem sum_subset_B (B : Finset (Parisi.Torus d L)) (g : Parisi.Torus d L → ℝ)
    (hg : ∀ x, x ∉ B → g x = 0) : ∑ x, g x = ∑ x : B, g x.1 := by
  calc ∑ x, g x = ∑ x ∈ B, g x :=
        (Finset.sum_subset (Finset.subset_univ B) fun x _ hx => hg x hx).symm
    _ = ∑ x : B, g x.1 := (Finset.sum_coe_sort B g).symm

private theorem pin_linear (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) (β : B → ℕ)
    (z : Parisi.Noise (Parisi.Torus d L)) :
    ∑ c, Parisi.PC.pinVec p B β c * z c =
      ∑ x : B, (β x : ℝ) * (-2 * Real.sqrt p.γ * z (Sum.inl x.1)) := by
  rw [sum_features (fun c => Parisi.PC.pinVec p B β c * z c)
    (fun b => by simp [pin_inr])]
  rw [sum_subset_B B (fun x => Parisi.PC.pinVec p B β (Sum.inl x) * z (Sum.inl x))
    (fun x hx => by simp [pin_inl, hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pin_inl, x.2, reduceDIte, Subtype.coe_eta]
  ring

private theorem pin_sq (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) (β : B → ℕ) :
    ∑ c, Parisi.PC.pinVec p B β c ^ 2 = 4 * p.γ * ∑ x : B, (β x : ℝ) ^ 2 := by
  rw [sum_features (fun c => Parisi.PC.pinVec p B β c ^ 2) (fun b => by simp [pin_inr])]
  rw [sum_subset_B B (fun x => Parisi.PC.pinVec p B β (Sum.inl x) ^ 2)
    (fun x hx => by simp [pin_inl, hx]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pin_inl, x.2, reduceDIte, Subtype.coe_eta]
  linear_combination (4 * (β x : ℝ) ^ 2) * Real.sq_sqrt p.hγ.le

private theorem prod_field (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) (β : B → ℕ)
    (z : Parisi.Noise (Parisi.Torus d L)) :
    ∏ x : B, Real.exp (-2 * Real.sqrt p.γ * z (Sum.inl x.1)) ^ β x =
      Real.exp (∑ x : B, (β x : ℝ) * (-2 * Real.sqrt p.γ * z (Sum.inl x.1))) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun x _ => (Real.exp_nat_mul _ _).symm

public theorem PCFieldDensity : Parisi.PCFieldDensityStatement := by
  intro p d L B β e
  simp only [Parisi.PC.mono, Parisi.PC.field, Parisi.PC.mgf, Parisi.PC.density]
  rw [prod_field p B β e.1, pin_linear p B β e.1, pin_sq p B β, ← Real.exp_add]
  congr 1
  ring

end Parisi.PinCoefficients.Proofs
