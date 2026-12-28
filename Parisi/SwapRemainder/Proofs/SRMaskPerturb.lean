module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

private lemma srPerturb_scalar (z r : ℝ) : 3 * (z + r) ^ 2 ≤ 4 * r ^ 2 + 12 * z ^ 2 := by
  nlinarith [sq_nonneg (r - 3 * z)]

private lemma srPerturb_sizeSq_nonneg {d : Dim} {L : Side} (v : Vec d L) : 0 ≤ sizeSq v :=
  Finset.sum_nonneg fun x _ => sq_nonneg (v x)

private lemma srPerturb_split {d : Dim} {L : Side} (D M : Mat d L) (f : Vec d L) (u : Vec d L)
    (x : Torus d L) :
    act D u x = act (fun x y => D x y - f x * M x y) u x + f x * act M u x := by
  have h : ∑ y, (D x y - f x * M x y) * u y + f x * ∑ y, M x y * u y = ∑ y, D x y * u y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  unfold act
  linarith

private lemma srPerturb_factor_le {d : Dim} {L : Side} (M : Mat d L) (f : Vec d L) (u : Vec d L)
    (hf : ∀ x, |f x| ≤ 1) :
    ∑ x, (f x * act M u x) ^ 2 ≤ sizeSq (act M u) := by
  unfold sizeSq
  apply Finset.sum_le_sum
  intro x _
  have h1 : |f x| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (f x), hf x]
  rw [sq_abs] at h1
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) h1

public theorem SRMaskPerturb : Parisi.SRMaskPerturbStatement := by
  intro d L M D f a t hM ha3 hf hE
  obtain ⟨ha0, hMop⟩ := hM
  obtain ⟨ht0, hEop⟩ := hE
  refine ⟨by linarith, fun u => ?_⟩
  have hS : 0 ≤ sizeSq u := srPerturb_sizeSq_nonneg u

  have hpt : ∀ x, 3 * (act D u x) ^ 2 ≤
      4 * (f x * act M u x) ^ 2 + 12 * (act (fun x y => D x y - f x * M x y) u x) ^ 2 := by
    intro x
    rw [srPerturb_split D M f u x]
    exact srPerturb_scalar _ _
  have hsum : ∑ x, 3 * (act D u x) ^ 2 ≤
      ∑ x, (4 * (f x * act M u x) ^ 2 + 12 * (act (fun x y => D x y - f x * M x y) u x) ^ 2) :=
    Finset.sum_le_sum fun x _ => hpt x
  have e1 : ∑ x, 3 * (act D u x) ^ 2 = 3 * sizeSq (act D u) := by
    unfold sizeSq
    rw [Finset.mul_sum]
  have e2 : ∑ x, (4 * (f x * act M u x) ^ 2 +
      12 * (act (fun x y => D x y - f x * M x y) u x) ^ 2) =
      4 * ∑ x, (f x * act M u x) ^ 2 +
        12 * sizeSq (act (fun x y => D x y - f x * M x y) u) := by
    unfold sizeSq
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

  have hA : ∑ x, (f x * act M u x) ^ 2 ≤ 9 * t ^ 2 * sizeSq u := by
    have h1 := srPerturb_factor_le M f u hf
    have h2 : sizeSq (act M u) ≤ a ^ 2 * sizeSq u := hMop u
    have h3t : 0 ≤ 3 * t := le_trans ha0 ha3
    have ha2 : a ^ 2 ≤ 9 * t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha3) (add_nonneg h3t ha0)]
    have h4 : a ^ 2 * sizeSq u ≤ 9 * t ^ 2 * sizeSq u :=
      mul_le_mul_of_nonneg_right ha2 hS
    linarith

  have hB : sizeSq (act (fun x y => D x y - f x * M x y) u) ≤ t ^ 2 * sizeSq u := hEop u
  have hfin : 3 * sizeSq (act D u) ≤ 48 * (t ^ 2 * sizeSq u) := by
    linarith [hsum, e1, e2, hA, hB]
  have hscale : (4 * t) ^ 2 * sizeSq u = 16 * (t ^ 2 * sizeSq u) := by ring
  rw [hscale]
  linarith [hfin]

end Parisi.SwapRemainder.Proofs
