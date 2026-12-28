module
public import Parisi.PinLikelihood.Statements.Images

namespace Parisi.PinLikelihood.Proofs

open Parisi Parisi.Local
open scoped Classical

public theorem plPairGram : Parisi.plPairGramStatement := by
  intro hLin hGram hNonneg p d L B i j

  have hU : ∀ (I : Type) [Fintype I] (k : I) (x : I → ℝ), lin (plUnit k) x = x k :=
    fun I _ k x => (hLin I k x x x 0).1
  have hUR : ∀ (I : Type) [Fintype I] (k : I) (x : I → ℝ), lin x (plUnit k) = x k :=
    fun I _ k x => (hLin I k x x x 0).2.1
  rcases i with y | y <;> rcases j with w | w
  ·
    simp only [plJointRows, plFreshRows, Sum.elim_inl, hU]
    simp [plUnit]
  ·
    simp only [plJointRows, plFreshRows, Sum.elim_inl, Sum.elim_inr, hU]
    simp [plRow, plUnit]
  ·
    simp only [plJointRows, plFreshRows, Sum.elim_inl, Sum.elim_inr, hUR]
    simp [plRow, plUnit]
  ·
    simp only [plJointRows, plFreshRows, Sum.elim_inr]
    rw [hGram p d L B y w]
    have h0 := hNonneg p d L B y
    have hSL : ∀ (a : ℝ) (x z : plTwin (Torus d L) → ℝ), lin (a • x) z = a * lin x z :=
      fun a x z => (hLin (plTwin (Torus d L)) (Sum.inr y) x x z a).2.2.2.2.1
    have hSR : ∀ (a : ℝ) (x z : plTwin (Torus d L) → ℝ), lin z (a • x) = a * lin z x :=
      fun a x z => (hLin (plTwin (Torus d L)) (Sum.inr y) x x z a).2.2.2.2.2
    simp only [hSL, hSR, hU]
    by_cases hyw : y = w
    · subst hyw
      simp [plUnit, Real.mul_self_sqrt h0]
    · simp [plUnit, hyw]

end Parisi.PinLikelihood.Proofs
