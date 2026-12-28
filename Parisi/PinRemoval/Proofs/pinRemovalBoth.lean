module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private theorem testSum_first {U : Type} [Fintype U] {n : ℕ} (p : ℝ → U → ℝ) (g : U → ℝ)
    (f : (Fin n → U) → ℝ)
    (hJ : ∀ t : Fin n → U,
      HasDerivAt (fun s => joint (p s) t) (joint (p 0) t * slope (p 0) g t) 0) :
    HasDerivAt (fun s => testSum (p s) f)
      (testSum (p 0) (fun t => f t * slope (p 0) g t)) 0 := by
  unfold testSum
  refine (HasDerivAt.fun_sum (fun t _ => (hJ t).mul_const (f t))).congr_deriv ?_
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem testSum_second {U : Type} [Fintype U] {n : ℕ} (p : ℝ → U → ℝ) (g : U → ℝ)
    (f : (Fin n → U) → ℝ)
    (hJ : ∀ t : Fin n → U,
      HasDerivAt (fun s => joint (p s) t) (joint (p 0) t * slope (p 0) g t) 0)
    (hA : HasDerivAt (fun s => av (p s) g)
      (av (p 0) (fun u => g u ^ 2) - av (p 0) g ^ 2) 0) :
    HasDerivAt (fun s => testSum (p s) (fun t => f t * slope (p s) g t))
      (testSum (p 0) (fun t => f t * diagCoef (p 0) g t)) 0 := by
  have key : ∀ t ∈ (Finset.univ : Finset (Fin n → U)),
      HasDerivAt (fun s => joint (p s) t * (f t * slope (p s) g t))
        (joint (p 0) t * (f t * diagCoef (p 0) g t)) 0 := by
    intro t _
    have hg : HasDerivAt (fun s => f t * slope (p s) g t)
        (f t * (-((n : ℝ) * (av (p 0) (fun u => g u ^ 2) - av (p 0) g ^ 2)))) 0 :=
      ((hA.const_mul (n : ℝ)).const_sub (∑ a, g (t a))).const_mul (f t)
    have hm : HasDerivAt (fun s => joint (p s) t * (f t * slope (p s) g t))
        (joint (p 0) t * slope (p 0) g t * (f t * slope (p 0) g t) +
          joint (p 0) t * (f t * (-((n : ℝ) * (av (p 0) (fun u => g u ^ 2) - av (p 0) g ^ 2)))))
        0 :=
      (hJ t).mul hg
    refine hm.congr_deriv ?_
    simp only [diagCoef, slope]
    ring
  unfold testSum
  exact HasDerivAt.fun_sum key

public theorem pinRemovalBoth : Parisi.pinRemovalBothStatement := by
  intro U _ p g n f hJ hA
  exact ⟨testSum_first p g f hJ, testSum_second p g f hJ hA⟩

end Parisi.PinRemoval.Proofs
