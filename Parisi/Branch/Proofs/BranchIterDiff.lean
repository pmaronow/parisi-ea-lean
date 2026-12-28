module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open MeasureTheory Parisi Parisi.Branch

private lemma inner_sub_norm_le {n : ℕ} (x : Parisi.Branch.Site n) (f u : x.A → x.G → ℂ)
    (C : ℝ) (hf : ∀ a, Integrable (f a) x.μG) (hu : ∀ a, Integrable (u a) x.μG)
    (hC : ∀ a g, ‖f a g - u a g‖ ≤ C) (a : x.A) :
    ‖(∫ g, f a g ∂x.μG) - ∫ g, u a g ∂x.μG‖ ≤ C := by
  have hsplit : (∫ g, f a g ∂x.μG) - ∫ g, u a g ∂x.μG
      = ∫ g, (f a g - u a g) ∂x.μG :=
    (integral_sub (hf a) (hu a)).symm
  have hbound := norm_integral_le_of_norm_le_const (μ := x.μG)
    (f := fun g => f a g - u a g) (C := C) (Filter.Eventually.of_forall (fun g => hC a g))
  rw [probReal_univ, mul_one] at hbound
  rw [hsplit]
  exact hbound

public theorem BranchIterDiff : Parisi.BranchIterDiffStatement := by
  intro n x f u C hfs hus hC
  obtain ⟨hf1, hf2⟩ : (∀ a, Integrable (f a) x.μG) ∧
      Integrable (fun a => ∫ g, f a g ∂x.μG) x.μA := hfs
  obtain ⟨hu1, hu2⟩ : (∀ a, Integrable (u a) x.μG) ∧
      Integrable (fun a => ∫ g, u a g ∂x.μG) x.μA := hus
  have hsplit : x.iter f - x.iter u
      = ∫ a, ((∫ g, f a g ∂x.μG) - ∫ g, u a g ∂x.μG) ∂x.μA :=
    (integral_sub hf2 hu2).symm
  have hbound := norm_integral_le_of_norm_le_const (μ := x.μA)
    (f := fun a => (∫ g, f a g ∂x.μG) - ∫ g, u a g ∂x.μG) (C := C)
    (Filter.Eventually.of_forall (inner_sub_norm_le x f u C hf1 hu1 hC))
  rw [probReal_univ, mul_one] at hbound
  rw [hsplit]
  exact hbound

end Parisi.Branch.Proofs
