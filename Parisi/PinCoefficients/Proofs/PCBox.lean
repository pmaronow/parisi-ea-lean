module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

public theorem PCBox : Parisi.PCBoxStatement := by
  intro ι _ α b hb
  refine ⟨?_, ?_, ?_⟩
  ·
    have hs : ∀ x, α x ≤ ∑ y, α y := fun x =>
      Finset.single_le_sum (f := α) (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ x)
    simp only [Parisi.PC.box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun x => Nat.lt_succ_of_le (hs x), le_refl _⟩
  ·
    intro ν hν x
    have hs : α x ≤ ∑ y, α y :=
      Finset.single_le_sum (f := α) (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ x)
    simp only [Parisi.PC.grid, Fintype.mem_piFinset, Finset.mem_range] at hν
    have hx : ν x < α x + 1 := hν x
    have hnb : ν x ≤ b := by omega
    have hnbR : (ν x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
    show (1 : ℝ) ≤ 1 + (ν x : ℝ) ∧ 1 + (ν x : ℝ) ≤ (b : ℝ) + 1
    constructor
    · have h0 : (0 : ℝ) ≤ (ν x : ℝ) := Nat.cast_nonneg _
      linarith
    · linarith
  ·
    intro β hβ hne
    simp only [Parisi.PC.box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hβ
    obtain ⟨_, hsum⟩ := hβ
    by_contra hcon
    have hdom : ∀ x, α x ≤ β x := fun x => not_lt.mp fun h => hcon ⟨x, h⟩
    have hne' : ∃ x, α x ≠ β x := by
      by_contra h
      exact hne (funext fun x => Classical.byContradiction fun hx => h ⟨x, fun e => hx e.symm⟩)
    obtain ⟨x0, hx0⟩ := hne'
    have hlt : ∑ x, α x < ∑ x, β x :=
      Finset.sum_lt_sum (fun i _ => hdom i)
        ⟨x0, Finset.mem_univ _, lt_of_le_of_ne (hdom x0) hx0⟩
    omega

end Parisi.PinCoefficients.Proofs
