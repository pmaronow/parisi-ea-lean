module
public import Parisi.Concentration.Statements.Smoothing

namespace Parisi.Concentration.Proofs

open Filter Topology

theorem clipLimit_inv_le (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem clipLimit_eq_of_abs_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (k : ℕ)
    (hk : |f x| ≤ (k : ℝ)) : Parisi.concClip k f x = f x := by
  rw [abs_le] at hk
  unfold Parisi.concClip
  rw [max_eq_left hk.1, min_eq_left hk.2]

theorem clipLimit_abs_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) (Z : ℕ → (Fin n → ℝ) → ℝ)
    (h1 : ∀ k x, |Parisi.concClip k f x| ≤ min |f x| (k : ℝ))
    (h2 : ∀ k x, |Z k x - Parisi.concClip k f x| ≤ 1 / ((k : ℝ) + 1))
    (k : ℕ) (x : Fin n → ℝ) :
    |Z k x| ≤ min |f x| (k : ℝ) + 1 / ((k : ℝ) + 1) := by
  have h3 := abs_sub_le (Z k x) (Parisi.concClip k f x) 0
  simp only [sub_zero] at h3
  have h4 := h1 k x
  have h5 := h2 k x
  linarith

theorem clipLimit_tendsto {n : ℕ} (f : (Fin n → ℝ) → ℝ) (Z : ℕ → (Fin n → ℝ) → ℝ)
    (h2 : ∀ k x, |Z k x - Parisi.concClip k f x| ≤ 1 / ((k : ℝ) + 1))
    (x : Fin n → ℝ) : Tendsto (fun k : ℕ => Z k x) atTop (𝓝 (f x)) := by
  have hev : ∀ᶠ k : ℕ in atTop, |f x| ≤ (k : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ⌈|f x|⌉₊] with k hk
    have hk' : (⌈|f x|⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact (Nat.le_ceil _).trans hk'
  have hev2 : ∀ᶠ k : ℕ in atTop, ‖Z k x - f x‖ ≤ 1 / ((k : ℝ) + 1) := by
    filter_upwards [hev] with k hk
    have hc := h2 k x
    rw [clipLimit_eq_of_abs_le f x k hk] at hc
    rw [Real.norm_eq_abs]
    exact hc
  have hz : Tendsto (fun k : ℕ => Z k x - f x) atTop (𝓝 0) :=
    squeeze_zero_norm' hev2 tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_sub_nhds_zero_iff.mp hz

public theorem ConcClipLimit : Parisi.ConcClipLimitStatement := by
  unfold Parisi.ConcClipLimitStatement
  intro n f Z h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold Parisi.concBounded
    refine ⟨(k : ℝ) + 1, fun x => ?_⟩
    have hA := clipLimit_abs_le f Z h1 h2 k x
    have hd := clipLimit_inv_le k
    have hm : min |f x| (k : ℝ) ≤ (k : ℝ) := min_le_right _ _
    linarith
  · intro k x
    have hA := clipLimit_abs_le f Z h1 h2 k x
    have hd := clipLimit_inv_le k
    have hm : min |f x| (k : ℝ) ≤ |f x| := min_le_left _ _
    linarith
  · intro x
    exact clipLimit_tendsto f Z h2 x

end Parisi.Concentration.Proofs
