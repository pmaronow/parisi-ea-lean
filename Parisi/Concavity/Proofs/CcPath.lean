module
public import Parisi.Concavity.Statements.Calculus

namespace Parisi.Concavity.Proofs

private theorem ccPath_affine_eq (V : Type) (h : V → ℝ) (s w : Parisi.Edge V → ℝ) (u : ℝ) :
    SpinGlass.affineVariances (Sum.elim h s) (Parisi.ccDirection s w) u =
      Sum.elim h (fun e => (1 - u) * s e + u * w e) := by
  funext i
  cases i with
  | inl i =>
    simp only [SpinGlass.affineVariances, Parisi.ccDirection, Sum.elim_inl, mul_zero, add_zero]
  | inr e =>
    simp only [SpinGlass.affineVariances, Parisi.ccDirection, Sum.elim_inr]
    ring

private theorem ccPath_mem (V : Type) (h : V → ℝ) (s w : Parisi.Edge V → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hs : ∀ e, 0 ≤ s e) (hw : ∀ e, 0 ≤ w e)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Sum.elim h (fun e => (1 - u) * s e + u * w e) ∈
      SpinGlass.varianceDomain (Parisi.Features V) := by
  show ∀ i, 0 ≤ Sum.elim h (fun e => (1 - u) * s e + u * w e) i
  intro i
  cases i with
  | inl i => exact hh i
  | inr e =>
    show 0 ≤ (1 - u) * s e + u * w e
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (hs e)) (mul_nonneg hu.1 (hw e))

public theorem CcPath : Parisi.CcPathStatement := by
  unfold Parisi.CcPathStatement
  intro V h s w
  refine ⟨fun u => ccPath_affine_eq V h s w u, ?_⟩
  intro hh hs hw u hu
  rw [ccPath_affine_eq V h s w u]
  exact ccPath_mem V h s w hh hs hw u hu

end Parisi.Concavity.Proofs
