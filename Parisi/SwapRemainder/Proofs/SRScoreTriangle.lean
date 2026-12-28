module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private lemma srT_abs_sum_le_two {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hfg : ∀ i ∈ s, |f i| ≤ 2 * g i) :
    |∑ i ∈ s, f i| ≤ 2 * ∑ i ∈ s, g i := by
  refine (Finset.abs_sum_le_sum_abs f s).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hfg

private lemma srT_abs_three_add (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

private lemma srT_mul_sum_swap {A ι : Type*} [Fintype A] (s : Finset ι) (w : A → ℝ)
    (g : A → ι → ℝ) :
    ∑ z, w z * ∑ i ∈ s, g z i = ∑ i ∈ s, ∑ z, w z * g z i := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private lemma srT_sum_weight_sRScoreSum {A : Type*} [Fintype A] (w : A → ℝ) (h : ℕ)
    (f : A → ℕ → ℕ → ℝ) :
    ∑ z, w z * sRScoreSum h (f z) = sRScoreSum h (fun a a' => ∑ z, w z * f z a a') := by
  have E1 : ∑ z, w z * ∑ a' ∈ Finset.range h, ∑ a ∈ Finset.range a', f z a a'
      = ∑ a' ∈ Finset.range h, ∑ a ∈ Finset.range a', ∑ z, w z * f z a a' := by
    rw [srT_mul_sum_swap]
    exact Finset.sum_congr rfl fun a' _ => srT_mul_sum_swap _ _ _
  have E2 : ∑ z, w z * ((h:ℝ) * ∑ a ∈ Finset.range h, f z a h)
      = (h:ℝ) * ∑ a ∈ Finset.range h, ∑ z, w z * f z a h := by
    have hz : ∀ z, w z * ((h:ℝ) * ∑ a ∈ Finset.range h, f z a h)
        = (h:ℝ) * ∑ a ∈ Finset.range h, w z * f z a h := fun z => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [hz]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have E3 : ∑ z, w z * ((((h+1).choose 2 : ℕ) : ℝ) * f z h (h+1))
      = (((h+1).choose 2 : ℕ) : ℝ) * ∑ z, w z * f z h (h+1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [sRScoreSum, mul_add, Finset.sum_add_distrib]
  rw [E1, E2, E3]

private lemma srT_abs_score_le (hrows : ∀ (d : Dim) (L : Side) (x s : Torus d L)
      (σ : Config d L) (a a' : ℕ),
      |row s a a' σ x| ≤ 4 ∧ |pairScore x s σ a a'| ≤ 2 * |row s a a' σ x|)
    {d : Dim} {L : Side} (h : ℕ) (x s : Torus d L) (σ : Config d L) :
    |score h x s σ| ≤ 2 * sRScoreSum h (fun a a' => |row s a a' σ x|) := by
  have hb : ∀ a a' : ℕ, |pairScore x s σ a a'| ≤ 2 * |row s a a' σ x| :=
    fun a a' => (hrows d L x s σ a a').2
  have hX : |∑ b ∈ Finset.range h, ∑ a ∈ Finset.range b, pairScore x s σ a b|
      ≤ 2 * ∑ b ∈ Finset.range h, ∑ a ∈ Finset.range b, |row s a b σ x| :=
    srT_abs_sum_le_two _ _ _ fun b _ => srT_abs_sum_le_two _ _ _ fun a _ => hb a b
  have hY : |∑ a ∈ Finset.range h, pairScore x s σ a h|
      ≤ 2 * ∑ a ∈ Finset.range h, |row s a h σ x| :=
    srT_abs_sum_le_two _ _ _ fun a _ => hb a h
  have hZ : |pairScore x s σ h (h+1)| ≤ 2 * |row s h (h+1) σ x| := hb h (h+1)
  have hc : (0:ℝ) ≤ (((h+1).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : (0:ℝ) ≤ (h:ℝ) := Nat.cast_nonneg h
  have hY' := mul_le_mul_of_nonneg_left hY hh
  have hZ' := mul_le_mul_of_nonneg_left hZ hc
  have hneg : |-((h:ℝ) * ∑ a ∈ Finset.range h, pairScore x s σ a h)|
      = (h:ℝ) * |∑ a ∈ Finset.range h, pairScore x s σ a h| := by
    rw [abs_neg, abs_mul, Nat.abs_cast]
  have hcZ : |(((h+1).choose 2 : ℕ) : ℝ) * pairScore x s σ h (h+1)|
      = (((h+1).choose 2 : ℕ) : ℝ) * |pairScore x s σ h (h+1)| := by
    rw [abs_mul, Nat.abs_cast]
  have hscore : score h x s σ
      = (∑ b ∈ Finset.range h, ∑ a ∈ Finset.range b, pairScore x s σ a b)
        - (h:ℝ) * (∑ a ∈ Finset.range h, pairScore x s σ a h)
        + (((h+1).choose 2 : ℕ) : ℝ) * pairScore x s σ h (h+1) := rfl
  rw [hscore, sub_eq_add_neg]
  refine (srT_abs_three_add _ _ _).trans ?_
  rw [hneg, hcZ]
  simp only [sRScoreSum]
  linarith [hX, hY', hZ']

public theorem SRScoreTriangle : Parisi.SRScoreTriangleStatement := by
  unfold Parisi.SRScoreTriangleStatement
  intro hrows d L H h x s w hw
  calc ∑ z, w z * |score h x s (sRFill z)|
      ≤ ∑ z, w z * (2 * sRScoreSum h (fun a a' => |row s a a' (sRFill z) x|)) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (srT_abs_score_le hrows h x s (sRFill z)) (hw z)
    _ = 2 * ∑ z, w z * sRScoreSum h (fun a a' => |row s a a' (sRFill z) x|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
    _ = 2 * sRScoreSum h (fun a a' => ∑ z, w z * |row s a a' (sRFill z) x|) := by
          rw [srT_sum_weight_sRScoreSum w h (fun z a a' => |row s a a' (sRFill z) x|)]

end Parisi.SwapRemainder.Proofs
