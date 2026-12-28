module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

open Parisi

private theorem faBond_sq_eq {V : Type} [Fintype V] [DecidableEq V] (x : Noise V) (i j : V) :
    faBond x i j ^ 2 =
      ∑ e : Edge V, (if s(i, j) = e.val then (1 : ℝ) else 0) * x (Sum.inr e) ^ 2 := by
  unfold faBond
  split_ifs with h
  · have hd : ¬ (s(i, j) : Sym2 V).IsDiag := by
      rw [Sym2.mk_isDiag_iff]
      exact fun h' => h h'.symm
    rw [Finset.sum_eq_single (⟨s(i, j), hd⟩ : Edge V)]
    · simp
    · intro b _ hb
      have hne : s(i, j) ≠ b.val := fun hs => hb (Subtype.ext hs.symm)
      simp [hne]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · have hji : j = i := not_not.mp h
    have hne : ∀ e : Edge V, s(i, j) ≠ e.val := by
      intro e hs
      apply e.property
      rw [← hs, hji]
      exact Sym2.mk_isDiag_iff.mpr rfl
    rw [zero_pow two_ne_zero]
    symm
    refine Finset.sum_eq_zero (fun e _ => ?_)
    simp [hne e]

public theorem faIncidence : Parisi.faIncidenceStatement := by
  intro V _ _ x hfiber
  calc ∑ i, ∑ j, faBond x i j ^ 2
      = ∑ i, ∑ j, ∑ e : Edge V, (if s(i, j) = e.val then (1 : ℝ) else 0) * x (Sum.inr e) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => faBond_sq_eq x i j
    _ = ∑ i, ∑ e : Edge V, ∑ j, (if s(i, j) = e.val then (1 : ℝ) else 0) * x (Sum.inr e) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ e : Edge V, ∑ i, ∑ j, (if s(i, j) = e.val then (1 : ℝ) else 0) * x (Sum.inr e) ^ 2 :=
        Finset.sum_comm
    _ = ∑ e : Edge V, (∑ i, ∑ j, (if s(i, j) = e.val then (1 : ℝ) else 0)) * x (Sum.inr e) ^ 2 :=
        Finset.sum_congr rfl fun e _ => by simp only [Finset.sum_mul]
    _ = ∑ e : Edge V, 2 * x (Sum.inr e) ^ 2 :=
        Finset.sum_congr rfl fun e _ => by rw [hfiber e]
    _ = 2 * ∑ e : Edge V, x (Sum.inr e) ^ 2 := by
        rw [Finset.mul_sum]

end Parisi.Factor.Proofs
