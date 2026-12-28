module
public import Parisi.AuxPath.Statements.Tilt

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath

private lemma sq_of_abs_le {x b : ℝ} (hb : 0 ≤ b) (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx]
  nlinarith

private lemma abs_rate_arith {m b c S T H : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 ≤ b)
    (hT : |T| ≤ b) (hS : |S| ≤ b ^ 2) (hH : |H| ≤ c) :
    |H + m * (S - T ^ 2)| ≤ c + 2 * b ^ 2 := by
  have hT2 : T ^ 2 ≤ b ^ 2 := sq_of_abs_le hb hT
  obtain ⟨hS1, hS2⟩ := abs_le.1 hS
  have hX : |S - T ^ 2| ≤ 2 * b ^ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg T, sq_nonneg b], by nlinarith [sq_nonneg T, sq_nonneg b]⟩
  have hmX : |m * (S - T ^ 2)| ≤ 2 * b ^ 2 := by
    rw [abs_mul, abs_of_pos hm0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hX
  have htri := abs_add_le H (m * (S - T ^ 2))
  linarith

public theorem auxPathRateBound : Parisi.auxPathRateBoundStatement := by
  intro hT A _ μ m b c f g h hfam t hn
  unfold family at hfam
  obtain ⟨hm0, hm1, hb, -, -, hmeas, hjet⟩ := hfam
  have tiltB : ∀ (φ : A → ℝ) (β : ℝ), Measurable φ → (∀ y, |φ y| ≤ β) →
      |tilt μ m (f t) φ| ≤ β :=
    fun φ β hφ hβ => (hT A μ m (f t) hn φ β hφ hβ).2
  have hgt : ∀ y, |g t y| ≤ b := fun y => ((hjet y) t).2.2.1
  have hht : ∀ y, |h t y| ≤ c := fun y => ((hjet y) t).2.2.2
  have hgsq : ∀ y, |g t y ^ 2| ≤ b ^ 2 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_of_abs_le hb (hgt y)
  have h1 : |tilt μ m (f t) (g t)| ≤ b := tiltB (g t) b (hmeas t).2.1 hgt
  have h2 : |tilt μ m (f t) (h t)| ≤ c := tiltB (h t) c (hmeas t).2.2 hht
  have h3 : |tilt μ m (f t) (fun y => g t y ^ 2)| ≤ b ^ 2 :=
    tiltB (fun y => g t y ^ 2) (b ^ 2) ((hmeas t).2.1.pow_const 2) hgsq
  refine ⟨h1, ?_⟩
  unfold rate
  exact abs_rate_arith hm0 hm1 hb h1 h3 h2

end Parisi.AuxPath.Proofs
