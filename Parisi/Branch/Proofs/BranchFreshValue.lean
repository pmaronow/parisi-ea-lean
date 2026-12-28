module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private lemma fresh_oldLast {X : Type} [Fintype X] {n : ℕ} (M : X → ℝ)
    (E : (Fin n → X) → ℂ) (b : Bool) (u : Fin n → X) (x : X) :
    fresh M E b (oldLast (u, x)) =
      E u * (↑(if b then tail M u - (n : ℝ) * M x else 1) : ℂ) := by
  cases b <;> simp [fresh, oldLast, slope, Fin.init_snoc, Fin.snoc_last]

private lemma sum_mul_real {X : Type} [Fintype X] (w g : X → ℝ) (r : ℝ) (e : ℂ) :
    ∑ x, ((r * w x : ℝ) : ℂ) * (e * (g x : ℂ)) =
      (r : ℂ) * e * ((∑ x, w x * g x : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

private lemma sum_slope {X : Type} [Fintype X] (w M : X → ℝ) (t : ℝ) (n : ℝ)
    (hsum : ∑ x, w x = 1) :
    ∑ x, w x * (t - n * M x) = t - n * avg w M := by
  have h : ∑ x, w x * (t - n * M x) = t * ∑ x, w x - n * ∑ x, w x * M x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h, hsum]
  unfold avg
  ring

public theorem BranchFreshValue : Parisi.BranchFreshValueStatement := by
  intro X _ n w M E b hp hs
  obtain ⟨-, hsum⟩ := hp
  obtain ⟨h1, -⟩ := hs
  rw [h1 (fresh M E b)]
  simp only [cavg, joint, Fintype.sum_prod_type, Function.comp_apply, fresh_oldLast, coeff,
    slope]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, mul_one]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, hsum, mul_one]
  · simp only [↓reduceIte]
    have key : ∑ x, ((mass w a * w x : ℝ) : ℂ) *
        (E a * ((tail M a - (n : ℝ) * M x : ℝ) : ℂ)) =
        (mass w a : ℂ) * E a *
          ((∑ x, w x * (tail M a - (n : ℝ) * M x) : ℝ) : ℂ) :=
      sum_mul_real w (fun x => tail M a - (n : ℝ) * M x) (mass w a) (E a)
    rw [key, sum_slope w M (tail M a) (n : ℝ) hsum]
    ring
