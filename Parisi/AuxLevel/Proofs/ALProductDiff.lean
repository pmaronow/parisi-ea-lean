module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi

private theorem slice_of_parts {I : Type} [DecidableEq I] (i : I)
    (l f a b g : (I → ℝ) → ℝ)
    (hl : ∀ z : I → ℝ, ContDiff ℝ 1 (fun t => l (Function.update z i t)) ∧
      ∀ t, HasDerivAt (fun u => l (Function.update z i u)) (a (Function.update z i t)) t)
    (hf : ∀ z : I → ℝ, ContDiff ℝ 1 (fun t => f (Function.update z i t)) ∧
      ∀ t, HasDerivAt (fun u => f (Function.update z i u)) (b (Function.update z i t)) t)
    (hg : ∀ w, g w = b w + f w * a w) :
    Parisi.alSlice i l f g := by
  unfold Parisi.alSlice
  intro z
  dsimp only
  refine ⟨?_, ?_⟩
  · exact (hl z).1.exp.mul (hf z).1
  · intro t
    have h := ((hl z).2 t).exp.mul ((hf z).2 t)
    refine h.congr_deriv ?_
    rw [hg]
    ring

public theorem ALProductDiff : Parisi.ALProductDiffStatement := by
  intro p d L hlog hfield j hj i σ x
  exact slice_of_parts (Parisi.alIndex i x) (Parisi.alLog p σ) (Parisi.alF p j σ x)
    (Parisi.alScore p (i.val+1) σ x) (Parisi.alFDer p j (i.val+1) σ x)
    (Parisi.alMultiplier p j (i.val+1) σ x)
    (fun z => hlog z i x σ) (fun z => hfield z i x σ j hj) (fun _ => rfl)

end Parisi.AuxLevel.Proofs
