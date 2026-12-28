module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open Parisi

private lemma sensQ_partition_pos {V : Type} [Fintype V] [DecidableEq V] (H : Spin V → ℝ) :
    0 < partition H :=
  Finset.sum_pos (fun σ _ => Real.exp_pos (H σ)) ⟨fun _ => true, Finset.mem_univ _⟩

private lemma sensQ_numer_hasDeriv {V : Type} [Fintype V] [DecidableEq V]
    (H : ℝ → Spin V → ℝ) (X G : Spin V → ℝ) (s : ℝ)
    (hH : ∀ σ, HasDerivAt (fun r => H r σ) (X σ) s) :
    HasDerivAt (fun r => ∑ σ, Real.exp (H r σ) * G σ)
      (∑ σ, Real.exp (H s σ) * X σ * G σ) s :=
  HasDerivAt.fun_sum fun σ _ => ((hH σ).exp).mul_const (G σ)

private lemma sensQ_T_eq {V : Type} [Fintype V] [DecidableEq V]
    (h : Spin V → ℝ) (g : Spin V → ℝ) :
    ∑ σ, (Real.exp (h σ) / partition h) * g σ =
      (∑ σ, Real.exp (h σ) * g σ) / partition h := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

public theorem SensQuotient : Parisi.SensQuotientStatement := by
  intro V _ _ H X F s hH
  dsimp only
  simp only [sensQ_T_eq]
  have hp : partition (H s) ≠ 0 := (sensQ_partition_pos (H s)).ne'
  have hP : HasDerivAt (fun r => partition (H r)) (∑ σ, Real.exp (H s σ) * X σ) s := by
    have h1 := sensQ_numer_hasDeriv H X (fun _ => 1) s hH
    simp only [mul_one] at h1
    exact h1
  have hQ := (sensQ_numer_hasDeriv H X F s hH).fun_div hP hp
  convert hQ using 1
  have e1 : ∑ σ, Real.exp (H s σ) * X σ * F σ =
      ∑ σ, Real.exp (H s σ) * (F σ * X σ) :=
    Finset.sum_congr rfl fun σ _ => by ring
  rw [e1]
  field_simp

end Parisi.Sensitivity.Proofs
