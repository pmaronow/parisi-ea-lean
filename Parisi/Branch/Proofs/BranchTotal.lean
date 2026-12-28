module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi.Branch

private def tiltF {X : Type} {n : ℕ} (M : X → ℝ) (s : ℝ) (j : Fin n) (x : X) : ℝ :=
  if j.val = 0 then 1 else 1 + s * M x

private lemma other_nonneg {X : Type} {n : ℕ} (M : X → ℝ) (hM : ∀ x, 0 ≤ M x)
    (u : Fin n → X) (j : Fin n) : 0 ≤ other M u j := by
  unfold other
  split_ifs
  · exact le_refl 0
  · exact hM _

private lemma prod_other_eq_tiltF {X : Type} {n : ℕ} (M : X → ℝ) (s : ℝ) (u : Fin n → X) :
    ∏ j, (1 + s * other M u j) = ∏ j, tiltF M s j (u j) := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j.val = 0 <;> simp [other, tiltF, h]

private lemma avg_tiltF {X : Type} [Fintype X] {n : ℕ} (w M : X → ℝ) (hw1 : ∑ x, w x = 1)
    (s : ℝ) (j : Fin n) :
    avg w (tiltF M s j) = if j.val = 0 then 1 else 1 + s * avg w M := by
  by_cases h : j.val = 0
  · simp [avg, tiltF, h, hw1]
  · have e : ∀ x, w x * (1 + s * M x) = w x + s * (w x * M x) := fun x => by ring
    simp only [avg, tiltF, h, ↓reduceIte, e, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw1]

public theorem BranchTotal : Parisi.BranchTotalStatement := by
  intro X inst n w M hn hw hM hprod
  obtain ⟨hw0, hw1⟩ := hw
  have hm : 0 ≤ avg w M := Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (hM x)
  refine ⟨hm, fun s hs => ?_⟩
  have hc : 0 < 1 + s * avg w M := by
    have := mul_nonneg hs hm
    linarith
  refine ⟨fun u => ?_, ?_⟩
  · apply div_nonneg
    · apply Finset.prod_nonneg
      intro j _
      have := mul_nonneg hs (other_nonneg M hM u j)
      linarith
    · exact pow_nonneg hc.le _
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show ∑ u, mass w u * dens M (avg w M) s u = 1 / (1 + s * avg w M)
    have hterm : ∀ u : Fin (k + 1) → X,
        mass w u * dens M (avg w M) s u
          = (mass w u * ∏ j, tiltF M s j (u j)) / (1 + s * avg w M) ^ (k + 1) := by
      intro u
      unfold dens
      rw [prod_other_eq_tiltF M s u]
      ring
    have hid : ∑ u : Fin (k + 1) → X, mass w u * ∏ j, tiltF M s j (u j)
        = ∏ j : Fin (k + 1), avg w (tiltF M s j) :=
      hprod (tiltF M s)
    have hprodavg : ∏ j : Fin (k + 1), avg w (tiltF M s j) = (1 + s * avg w M) ^ k := by
      rw [Fin.prod_univ_succ]
      simp [avg_tiltF w M hw1 s]
    simp only [hterm]
    rw [← Finset.sum_div, hid, hprodavg, pow_succ]
    have hck : (1 + s * avg w M) ^ k ≠ 0 := pow_ne_zero _ hc.ne'
    field_simp

end Parisi.Branch.Proofs
