module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private lemma norm_cavg_le_sum {α : Type} [Fintype α] (w : α → ℝ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) : ‖cavg w f‖ ≤ ∑ x, w x * ‖f x‖ := by
  unfold cavg
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x)]

private lemma norm_response_le {α : Type} [Fintype α] {n : ℕ} (w M : α → ℝ)
    (E : (Fin n → α) → ℂ) (B s : ℝ) (hB : 0 ≤ B) (hE : ∀ u, ‖E u‖ ≤ B)
    (hf : facts w M n) (hs : 0 ≤ s) : ‖response w M E s‖ ≤ B := by
  obtain ⟨hprob, hm, _, hdens⟩ := hf
  obtain ⟨hpos, htot⟩ := hdens s hs
  have key : ∀ u : Fin n → α,
      ‖E u * (dens M (avg w M) s u : ℂ)‖ ≤ B * dens M (avg w M) s u := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos u)]
    exact mul_le_mul_of_nonneg_right (hE u) (hpos u)
  have h1 : 1 ≤ 1 + s * avg w M := by linarith [mul_nonneg hs hm]
  have h2 : 1 / (1 + s * avg w M) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h1
  calc ‖response w M E s‖
      ≤ ∑ u, mass w u * ‖E u * (dens M (avg w M) s u : ℂ)‖ :=
        norm_cavg_le_sum _ _ hprob.1
    _ ≤ ∑ u, mass w u * (B * dens M (avg w M) s u) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (key u) (hprob.1 u)
    _ = B * avg (mass w) (dens M (avg w M) s) := by
        unfold avg
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ = B * (1 / (1 + s * avg w M)) := by rw [htot]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left h2 hB
    _ = B := mul_one B

private lemma residual_eq {α : Type} [Fintype α] {n : ℕ} (w M : α → ℝ)
    (E : (Fin n → α) → ℂ) (s : ℝ) :
    response w M E s - coeff w M E false - (s : ℂ) * coeff w M E true =
      cavg (mass (n := n) w) (fun u => E u * ((rem M (avg w M) s u : ℝ) : ℂ)) := by
  unfold response coeff cavg
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, mul_one, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold rem
  push_cast
  ring

private lemma norm_residual_le {α : Type} [Fintype α] {n : ℕ} (w M : α → ℝ)
    (E : (Fin n → α) → ℂ) (B s : ℝ) (hB : 0 ≤ B) (hE : ∀ u, ‖E u‖ ≤ B)
    (hf : facts w M n) (hsmall : smallError w M n) (hs : 0 ≤ s) :
    ‖cavg (mass (n := n) w) (fun u => E u * ((rem M (avg w M) s u : ℝ) : ℂ))‖ ≤
      B * errorFactor n * (s * avg w M) ^ 2 := by
  have hprob := hf.1
  have key : ∀ u : Fin n → α,
      ‖E u * ((rem M (avg w M) s u : ℝ) : ℂ)‖ ≤ B * |rem M (avg w M) s u| := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hE u) (abs_nonneg _)
  calc ‖cavg (mass (n := n) w) (fun u => E u * ((rem M (avg w M) s u : ℝ) : ℂ))‖
      ≤ ∑ u, mass w u * ‖E u * ((rem M (avg w M) s u : ℝ) : ℂ)‖ :=
        norm_cavg_le_sum _ _ hprob.1
    _ ≤ ∑ u, mass w u * (B * |rem M (avg w M) s u|) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (key u) (hprob.1 u)
    _ = B * avg (mass w) (fun u => |rem M (avg w M) s u|) := by
        unfold avg
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ B * (errorFactor n * (s * avg w M) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsmall s hs) hB
    _ = B * errorFactor n * (s * avg w M) ^ 2 := by ring

public theorem BranchTransfer : Parisi.BranchTransferStatement := by
  intro X inst n w M E B hB hE hfacts hsmall
  unfold taylor
  intro s hs
  refine ⟨norm_response_le w M E B s hB hE hfacts hs, ?_⟩
  rw [residual_eq]
  exact norm_residual_le w M E B s hB hE hfacts hsmall hs

end Parisi.Branch.Proofs
