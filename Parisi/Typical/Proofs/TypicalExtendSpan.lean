module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

open Parisi Parisi.Local Parisi.Typical

private theorem extendSpan_zero_of_rule (B : C(Signed, ℂ) → ℂ)
    (hB : ∀ (a : ℂ) (h k : C(Signed, ℂ)), B (a • h + k) = a * B h + B k) :
    B 0 = 0 := by
  have h := hB 1 0 0
  rw [one_smul, add_zero, one_mul] at h
  linear_combination -h

private theorem extendSpan_eqOn_span (u : ℝ → C(Signed, ℂ)) (B : C(Signed, ℂ) → ℂ)
    (hB : ∀ (a : ℂ) (h k : C(Signed, ℂ)), B (a • h + k) = a * B h + B k)
    (hgen : ∀ ω, B (u ω) = 0) :
    ∀ x ∈ Submodule.span ℂ (Set.range u), B x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨ω, rfl⟩ := hy
      exact hgen ω
  | zero => exact extendSpan_zero_of_rule B hB
  | add x y _ _ hx hy =>
      have h := hB 1 x y
      rw [one_smul, one_mul, hx, hy, add_zero] at h
      exact h
  | smul a x _ hx =>
      have h := hB a x 0
      rw [add_zero, hx, extendSpan_zero_of_rule B hB, mul_zero, add_zero] at h
      exact h

public theorem TypicalExtendSpan : Parisi.TypicalExtendSpanStatement := by
  unfold Parisi.TypicalExtendSpanStatement
  intro u B hdense hcont hB hgen h
  have hsub : (Submodule.span ℂ (Set.range u) : Set C(Signed, ℂ)) ⊆ {x | B x = 0} :=
    fun x hx => extendSpan_eqOn_span u B hB hgen x hx
  have hclosed : IsClosed {x : C(Signed, ℂ) | B x = 0} :=
    isClosed_eq hcont continuous_const
  have hcl := closure_minimal hsub hclosed
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ h)

end Parisi.Typical.Proofs
