module
public import Parisi.WeakLaws.Statements.Moments

namespace Parisi.WeakLaws.Proofs

open Parisi

private lemma evalProduct_append {k n l : ℕ} (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ))
    (j' : Fin l → Fin k) (g : Fin l → C(Signed, ℝ)) (M : Fin k → Law Signed) :
    Parisi.evalProduct (Fin.append j j') (Fin.append f g) M =
      Parisi.evalProduct j f M * Parisi.evalProduct j' g M := by
  unfold Parisi.evalProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

public theorem wlMomentMul : Parisi.wlMomentMulStatement := by
  unfold Parisi.wlMomentMulStatement
  intro k u hu v hv
  have hu' : ∃ (n : ℕ) (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
      ∀ M, u M = Parisi.evalProduct j f M := hu
  have hv' : ∃ (l : ℕ) (j' : Fin l → Fin k) (g : Fin l → C(Signed, ℝ)),
      ∀ M, v M = Parisi.evalProduct j' g M := hv
  obtain ⟨n, j, f, hu''⟩ := hu'
  obtain ⟨l, j', g, hv''⟩ := hv'
  show ∃ (m : ℕ) (j : Fin m → Fin k) (f : Fin m → C(Signed, ℝ)),
      ∀ M, (u * v) M = Parisi.evalProduct j f M
  refine ⟨n + l, Fin.append j j', Fin.append f g, ?_⟩
  intro M
  rw [ContinuousMap.mul_apply, hu'' M, hv'' M]
  exact (evalProduct_append j f j' g M).symm

end Parisi.WeakLaws.Proofs
