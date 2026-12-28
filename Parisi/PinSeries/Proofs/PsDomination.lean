module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

private lemma pointwise_bound (f g h K : ℝ) (hf : 0 ≤ f) (hK : 0 < K)
    (hgh : |g| + |h| ≤ K) :
    |f * g| + |f * (g ^ 2 + h)| ≤ f * (K + K ^ 2) := by
  have hg : |g| ≤ K := by linarith [abs_nonneg h]
  have hg2 : g ^ 2 ≤ K ^ 2 := by nlinarith [abs_nonneg g, sq_abs g]
  have e1 : |f * g| = f * |g| := by rw [abs_mul, abs_of_nonneg hf]
  have e2 : |f * (g ^ 2 + h)| = f * |g ^ 2 + h| := by rw [abs_mul, abs_of_nonneg hf]
  have t : |g ^ 2 + h| ≤ g ^ 2 + |h| := by
    have := abs_add_le (g ^ 2) h
    rw [abs_of_nonneg (sq_nonneg g)] at this
    exact this
  have t2 : f * |g ^ 2 + h| ≤ f * (g ^ 2 + |h|) := mul_le_mul_of_nonneg_left t hf
  rw [e1, e2]
  linarith [t2, mul_le_mul_of_nonneg_left hgh hf, mul_le_mul_of_nonneg_left hg2 hf]

private lemma env_mono {I : Type} [Fintype I] (K C : ℝ) (hKC : K ≤ C) (x : I → ℝ) :
    Parisi.Local.envelope K x ≤ Parisi.Local.envelope C x := by
  unfold Parisi.Local.envelope
  have hS0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hKC (by linarith)

private lemma env_scale {I : Type} [Fintype I] (K : ℝ) (hK : 0 < K) (x : I → ℝ) :
    (K + K ^ 2) * Parisi.Local.envelope K x ≤ Parisi.Local.envelope (2 * K + K ^ 2) x := by
  unfold Parisi.Local.envelope
  have hS0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  generalize ∑ i, |x i| = S at hS0 ⊢
  have hsplit : (2 * K + K ^ 2) * (1 + S) = K * (1 + S) + (K + K ^ 2) * (1 + S) := by ring
  rw [hsplit, Real.exp_add]
  have hpos0 : 0 ≤ K + K ^ 2 := by nlinarith [sq_nonneg K]
  have hy : K + K ^ 2 ≤ (K + K ^ 2) * (1 + S) := by nlinarith
  have hA : K + K ^ 2 ≤ Real.exp ((K + K ^ 2) * (1 + S)) := by
    have h2 := Real.add_one_le_exp ((K + K ^ 2) * (1 + S))
    linarith
  have hE : 0 < Real.exp (K * (1 + S)) := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_left hA hE.le
  linarith [hm, mul_comm (K + K ^ 2) (Real.exp (K * (1 + S)))]

public theorem PsDomination : Parisi.PsDominationStatement := by
  intro hZ hLog hMom hSize hFormula I S _ _ _ P hP
  obtain ⟨K, hK, hbd⟩ := hSize hZ hLog hMom I S P hP
  have hF := hFormula I S P hP
  unfold Parisi.Local.heatDomination
  refine ⟨2 * K + K ^ 2, by nlinarith [sq_nonneg K], fun x => ?_⟩
  obtain ⟨hfx, hgh⟩ := hbd x
  have hpos : 0 ≤ P.f x := (Real.exp_pos _).le
  have hKC : K ≤ 2 * K + K ^ 2 := by nlinarith [sq_nonneg K]
  have hfenv : |P.f x| ≤ Parisi.Local.envelope (2 * K + K ^ 2) x := by
    rw [abs_of_nonneg hpos]
    exact le_trans hfx (env_mono K _ hKC x)
  refine ⟨hfenv, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := hF x j
  rw [h1, h2]
  have key := pointwise_bound (P.f x) (P.g x j) (P.h x j) K hpos hK (hgh j)
  have hscale : (K + K ^ 2) * P.f x ≤ (K + K ^ 2) * Parisi.Local.envelope K x :=
    mul_le_mul_of_nonneg_left hfx (by nlinarith [sq_nonneg K])
  have henv := env_scale K hK x
  linarith [key, hscale, henv, mul_comm (P.f x) (K + K ^ 2)]

end Parisi.PinSeries.Proofs
