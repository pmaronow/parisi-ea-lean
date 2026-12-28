module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open MeasureTheory
open scoped Classical

variable {V : Type}

private lemma pin_comp_mem [DecidableEq V] (π : Equiv.Perm V) (B : Finset V) (t : Spin V) :
    t ∘ π.symm ∈ pinEvent (B.image π) ↔ t ∈ pinEvent B := by
  simp only [pinEvent, Set.mem_ofPred_eq, Finset.mem_image]
  constructor
  · intro h y hy
    simpa using h (π y) ⟨y, hy, rfl⟩
  · rintro h x ⟨y, hy, rfl⟩
    simpa using h y hy

private lemma ham_comp (π : Equiv.Perm V) (H H' : Spin V → ℝ)
    (hH : ∀ σ, H' (σ ∘ π) = H σ) (t : Spin V) : H (t ∘ π.symm) = H' t := by
  rw [← hH (t ∘ π.symm)]
  congr 1
  funext x
  simp

private lemma denom_eq [Fintype V] [DecidableEq V] (π : Equiv.Perm V) (B : Finset V)
    (H H' : Spin V → ℝ) (hH : ∀ σ, H' (σ ∘ π) = H σ) :
    (∑ s : Spin V, if s ∈ pinEvent (B.image π) then Real.exp (H s) else 0) =
      ∑ t : Spin V, if t ∈ pinEvent B then Real.exp (H' t) else 0 := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl Bool)) _ _ (fun t => ?_)
  have he : Equiv.arrowCongr π (Equiv.refl Bool) t = t ∘ π.symm := by
    funext x
    rfl
  rw [he]
  simp only [pin_comp_mem π B, ham_comp π H H' hH]

public theorem AKPinMap : Parisi.AKPinMapStatement := by
  intro V _ _ π B H H' hH hpin
  refine ⟨measurable_of_countable _, ?_⟩
  refine (ext_iff_measureReal_singleton).2 (fun τ => ?_)
  rw [map_measureReal_apply (measurable_of_countable (fun σ : Spin V => σ ∘ π))
    (measurableSet_singleton τ)]
  have hpre : (fun σ : Spin V => σ ∘ π) ⁻¹' {τ} = {τ ∘ π.symm} := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h]
      funext x
      simp
    · rintro rfl
      funext x
      simp
  rw [hpre, hpin H (B.image π) (τ ∘ π.symm), hpin H' B τ, denom_eq π B H H' hH]
  simp only [pin_comp_mem π B, ham_comp π H H' hH]

end Parisi.AuxKernel.Proofs
