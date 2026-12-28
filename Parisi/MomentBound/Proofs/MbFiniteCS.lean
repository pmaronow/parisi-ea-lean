module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

theorem mbCS_weighted {ι : Type} (s : Finset ι) (c f g : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    |∑ i ∈ s, c i * (f i * g i)| ≤
      Real.sqrt (∑ i ∈ s, c i * f i ^ 2) * Real.sqrt (∑ i ∈ s, c i * g i ^ 2) := by
  have h1 : |∑ i ∈ s, c i * (f i * g i)| ≤
      ∑ i ∈ s, (Real.sqrt (c i) * |f i|) * (Real.sqrt (c i) * |g i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hsq := Real.mul_self_sqrt (hc i)
    rw [abs_mul, abs_mul, abs_of_nonneg (hc i)]
    apply le_of_eq
    linear_combination (-(|f i| * |g i|)) * hsq
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (c i) * |f i|)
    (fun i => Real.sqrt (c i) * |g i|)
  have hF : ∀ i ∈ s, (Real.sqrt (c i) * |f i|) ^ 2 = c i * f i ^ 2 := by
    intro i _
    rw [mul_pow, Real.sq_sqrt (hc i), sq_abs]
  have hG : ∀ i ∈ s, (Real.sqrt (c i) * |g i|) ^ 2 = c i * g i ^ 2 := by
    intro i _
    rw [mul_pow, Real.sq_sqrt (hc i), sq_abs]
  rw [Finset.sum_congr rfl hF, Finset.sum_congr rfl hG] at h2
  exact h1.trans h2

theorem mbCS_mean {d : Dim} {L : Side} (w : MbPair d L → ℝ)
    (F : Torus d L → MbPair d L → ℝ) :
    Parisi.mean (fun x => ∑ q, w q * F x q) =
      ∑ p : Torus d L × MbPair d L,
        (w p.2 / (Fintype.card (Torus d L) : ℝ)) * F p.1 p.2 := by
  simp only [Parisi.mean]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

public theorem MbFiniteCS : Parisi.MbFiniteCSStatement := by
  unfold Parisi.MbFiniteCSStatement
  intro d L w hw f z
  have hc : ∀ p : Torus d L × MbPair d L,
      0 ≤ w p.2 / (Fintype.card (Torus d L) : ℝ) :=
    fun p => div_nonneg (hw p.2) (Nat.cast_nonneg _)
  have e1 : Parisi.mean (fun x => ∑ q, w q * (f x q * z x q)) =
      ∑ p : Torus d L × MbPair d L,
        (w p.2 / (Fintype.card (Torus d L) : ℝ)) * (f p.1 p.2 * z p.1 p.2) :=
    mbCS_mean w (fun x q => f x q * z x q)
  have e2 : Parisi.mean (fun x => ∑ q, w q * (f x q)^2) =
      ∑ p : Torus d L × MbPair d L,
        (w p.2 / (Fintype.card (Torus d L) : ℝ)) * (f p.1 p.2)^2 :=
    mbCS_mean w (fun x q => (f x q)^2)
  have e3 : Parisi.mean (fun x => ∑ q, w q * (z x q)^2) =
      ∑ p : Torus d L × MbPair d L,
        (w p.2 / (Fintype.card (Torus d L) : ℝ)) * (z p.1 p.2)^2 :=
    mbCS_mean w (fun x q => (z x q)^2)
  rw [e1, e2, e3]
  exact mbCS_weighted (ι := Torus d L × MbPair d L) Finset.univ
    (fun p : Torus d L × MbPair d L => w p.2 / (Fintype.card (Torus d L) : ℝ))
    (fun p : Torus d L × MbPair d L => f p.1 p.2)
    (fun p : Torus d L × MbPair d L => z p.1 p.2) hc

end Parisi.MomentBound.Proofs
