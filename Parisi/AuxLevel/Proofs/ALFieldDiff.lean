module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma alF_eq_sum {d : Dim} {L : Side} (p : Parameters) (j : ℕ) (σ : ALSpin d L)
    (x : Torus d L) (w : ALInput d L) :
    alF p j σ x w =
      ∑ y, (sign (σ x) * (centered d L x y * sign (σ y))) * levelGradient p w j y := by
  simp only [alF, psiLevel, act, signedVec]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

private lemma alFDer_eq_sum {d : Dim} {L : Side} (p : Parameters) (j b : ℕ)
    (σ : ALSpin d L) (x : Torus d L) (w : ALInput d L) :
    (∑ y, (sign (σ x) * (centered d L x y * sign (σ y))) *
      (if b ≤ j then Real.sqrt (delta d) * levelHessian p w j y x else 0)) =
      alFDer p j b σ x w := by
  by_cases h : b ≤ j
  · simp only [alFDer, alRowH, h, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  · simp only [alFDer, h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private lemma alFieldDiff_of_gradDiff {d : Dim} {L : Side} (p : Parameters)
    (hG : alGradDiff p d L) : alFieldDiff p d L := by
  unfold alFieldDiff
  intro z i x σ j hj
  have hfun : (fun t => alF p j σ x (alAt z i x t)) =
      fun t => ∑ y, (sign (σ x) * (centered d L x y * sign (σ y))) *
        levelGradient p (alAt z i x t) j y := by
    funext t
    exact alF_eq_sum p j σ x (alAt z i x t)
  constructor
  · rw [hfun]
    exact ContDiff.sum (fun y _ => contDiff_const.mul (hG z i x j hj y).1)
  · intro t
    rw [hfun]
    have h : HasDerivAt
        (fun u => ∑ y, (sign (σ x) * (centered d L x y * sign (σ y))) *
          levelGradient p (alAt z i x u) j y)
        (∑ y, (sign (σ x) * (centered d L x y * sign (σ y))) *
          (if i.val + 1 ≤ j then Real.sqrt (delta d) * levelHessian p (alAt z i x t) j y x
            else 0)) t :=
      HasDerivAt.fun_sum (fun y _ =>
        HasDerivAt.const_mul (sign (σ x) * (centered d L x y * sign (σ y)))
          ((hG z i x j hj y).2 t))
    rw [← alFDer_eq_sum p j (i.val + 1) σ x (alAt z i x t)]
    exact h

public theorem ALFieldDiff : Parisi.ALFieldDiffStatement := by
  unfold Parisi.ALFieldDiffStatement
  intro p d L hG
  exact alFieldDiff_of_gradDiff p hG

end Parisi.AuxLevel.Proofs
