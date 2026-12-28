module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

open Parisi.Branch

private lemma avg_joint_eq {X : Type} [Fintype X] {n : ℕ} (w : X → ℝ)
    (g : (Fin n → X) → X → ℝ) :
    avg (joint w n) (fun v => g v.1 v.2) = ∑ p, mass (n := n) w p * ∑ x, w x * g p x := by
  simp only [avg, joint, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma avg_mass_eq {X : Type} [Fintype X] {n : ℕ} (w : X → ℝ)
    (F : (Fin (n+1) → X) → ℝ) (h : splitLast w n) :
    avg (mass (n := n+1) w) F = ∑ p, mass (n := n) w p * ∑ x, w x * F (Fin.snoc p x) := by
  rw [h.2 F]
  exact avg_joint_eq w (fun p x => F (Fin.snoc p x))

private lemma tail_nonneg {X : Type} {n : ℕ} (M : X → ℝ) (hM : ∀ x, 0 ≤ M x)
    (p : Fin n → X) : 0 ≤ tail M p := by
  unfold tail
  refine Finset.sum_nonneg fun j _ => ?_
  unfold other
  split_ifs
  · exact le_refl 0
  · exact hM _

private lemma fresh_false_le {X : Type} {n : ℕ} (M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ)
    (hE : ∀ u, ‖E u‖ ≤ B) (p : Fin n → X) (x : X) :
    ‖fresh M E false (Fin.snoc p x)‖ ≤ B := by
  have hinit : Fin.init (Fin.snoc p x : Fin (n+1) → X) = p := by simp
  change ‖E (Fin.init (Fin.snoc p x : Fin (n+1) → X)) * ((1:ℝ):ℂ)‖ ≤ B
  rw [hinit]
  simpa using hE p

private lemma fresh_true_le {X : Type} {n : ℕ} (M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ)
    (hM : ∀ x, 0 ≤ M x) (hE : ∀ u, ‖E u‖ ≤ B) (p : Fin n → X) (x : X) :
    ‖fresh M E true (Fin.snoc p x)‖ ≤ B * (tail M p + (n:ℝ) * M x) := by
  have hinit : Fin.init (Fin.snoc p x : Fin (n+1) → X) = p := by simp
  have hlast : (Fin.snoc p x : Fin (n+1) → X) (Fin.last n) = x := by simp
  change ‖E (Fin.init (Fin.snoc p x : Fin (n+1) → X) : Fin n → X) *
      ((slope M (M ((Fin.snoc p x : Fin (n+1) → X) (Fin.last n))) (Fin.init (Fin.snoc p x : Fin (n+1) → X) : Fin n → X) : ℝ) : ℂ)‖ ≤ _
  rw [hinit, hlast]
  unfold slope
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hE p
  have hT := tail_nonneg M hM p
  have hnx : 0 ≤ (n:ℝ) * M x := mul_nonneg (Nat.cast_nonneg n) (hM x)
  have habs : |tail M p - (n:ℝ) * M x| ≤ tail M p + (n:ℝ) * M x := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  exact mul_le_mul h1 habs (abs_nonneg _) ((norm_nonneg _).trans h1)

public theorem BranchFreshNorm : Parisi.BranchFreshNormStatement := by
  intro X _ n w M E B b hw hM hB0 hE hfacts hsplit
  obtain ⟨hw0, hw1⟩ := hw
  obtain ⟨⟨hpn0, hpn⟩, hm, ht, -⟩ := hfacts
  have ht' : ∑ p : Fin n → X, mass (n := n) w p * tail M p = ((n:ℝ) - 1) * avg w M := ht
  cases b
  · change _ ≤ B
    refine (avg_mass_eq w (fun u => ‖fresh M E false u‖) hsplit).trans_le ?_
    have h1 : ∑ p, mass (n := n) w p * ∑ x, w x * ‖fresh M E false (Fin.snoc p x)‖
        ≤ ∑ p, mass (n := n) w p * ∑ x, w x * B := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hpn0 p)
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (fresh_false_le M E B hE p x) (hw0 x)
    have hx : ∑ x, w x * B = B := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have h2 : ∑ p, mass (n := n) w p * ∑ x, w x * B = B := by
      simp only [hx]
      rw [← Finset.sum_mul, hpn, one_mul]
    exact h1.trans_eq h2
  · change _ ≤ 2 * B * n * avg w M
    refine (avg_mass_eq w (fun u => ‖fresh M E true u‖) hsplit).trans_le ?_
    have hx : ∀ p : Fin n → X,
        ∑ x, w x * (B * (tail M p + (n:ℝ) * M x)) = B * (tail M p + (n:ℝ) * avg w M) := by
      intro p
      have e : ∀ x, w x * (B * (tail M p + (n:ℝ) * M x))
          = B * tail M p * w x + B * n * (w x * M x) := fun x => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
      unfold avg
      ring
    have h1 : ∑ p, mass (n := n) w p * ∑ x, w x * ‖fresh M E true (Fin.snoc p x)‖
        ≤ ∑ p, mass (n := n) w p * (B * (tail M p + (n:ℝ) * avg w M)) := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hpn0 p)
      exact (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (fresh_true_le M E B hM hE p x) (hw0 x)).trans_eq (hx p)
    have e2 : ∀ p : Fin n → X, mass (n := n) w p * (B * (tail M p + (n:ℝ) * avg w M))
        = B * (mass (n := n) w p * tail M p) + (B * n * avg w M) * mass (n := n) w p :=
      fun p => by ring
    have h2 : ∑ p, mass (n := n) w p * (B * (tail M p + (n:ℝ) * avg w M))
        = B * (((n:ℝ) - 1) * avg w M) + B * n * avg w M := by
      simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, ht', hpn, mul_one]
    have hBm : 0 ≤ B * avg w M := mul_nonneg hB0 hm
    have h3 : B * (((n:ℝ) - 1) * avg w M) + B * n * avg w M
        ≤ 2 * B * n * avg w M := by
      nlinarith [hBm]
    exact h1.trans (h2.le.trans h3)

end Parisi.Branch.Proofs
