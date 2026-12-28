module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

private theorem abs_sum_fin_le {m : ℕ} (x : Fin m → ℝ) (K : ℝ) (h : ∀ a, |x a| ≤ K) :
    |∑ a, x a| ≤ (m : ℝ) * K := by
  calc |∑ a, x a| ≤ ∑ a, |x a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin m, K := Finset.sum_le_sum (fun a _ => h a)
    _ = (m : ℝ) * K := by simp

private theorem coef_bound {U : Type} [Fintype U] (p : U → ℝ) (C : U → U → ℝ) (K : ℝ)
    (havg : ∀ g : U → ℝ, (∀ u, |g u| ≤ K) → |Parisi.PinRemoval.av p g| ≤ K)
    (hK : 0 ≤ K) (hC : ∀ u v, |C u v| ≤ K) (n : ℕ) (hn : 1 ≤ n) (t : Fin n → U) :
    |Parisi.PinRemoval.coef p C t| ≤ 6 * (n : ℝ) ^ 2 * K := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ (n : ℝ) := by linarith

  have hA : |∑ a, ∑ b, C (t a) (t b)| ≤ (n : ℝ) * ((n : ℝ) * K) :=
    abs_sum_fin_le (fun a => ∑ b, C (t a) (t b)) ((n : ℝ) * K)
      (fun a => abs_sum_fin_le (fun b => C (t a) (t b)) K (fun b => hC (t a) (t b)))

  have hS : |∑ a, Parisi.PinRemoval.av p (C (t a))| ≤ (n : ℝ) * K :=
    abs_sum_fin_le (fun a => Parisi.PinRemoval.av p (C (t a))) K
      (fun a => havg (C (t a)) (fun v => hC (t a) v))

  have hD : |Parisi.PinRemoval.av p (fun u => C u u)| ≤ K :=
    havg (fun u => C u u) (fun u => hC u u)

  have hE : |Parisi.PinRemoval.av p (fun u => Parisi.PinRemoval.av p (C u))| ≤ K :=
    havg (fun u => Parisi.PinRemoval.av p (C u))
      (fun u => havg (C u) (fun v => hC u v))

  have hY : |2 * (n : ℝ) * ∑ a, Parisi.PinRemoval.av p (C (t a))| ≤
      2 * (n : ℝ) * ((n : ℝ) * K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have hZ : |(n : ℝ) * Parisi.PinRemoval.av p (fun u => C u u)| ≤ (n : ℝ) * K := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hD h0
  have hW : |(n : ℝ) * ((n : ℝ) + 1) *
      Parisi.PinRemoval.av p (fun u => Parisi.PinRemoval.av p (C u))| ≤
      (n : ℝ) * ((n : ℝ) + 1) * K := by
    rw [abs_mul, abs_mul, abs_of_nonneg h0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left hE (by positivity)

  have hsum : (n : ℝ) * ((n : ℝ) * K) + 2 * (n : ℝ) * ((n : ℝ) * K) + (n : ℝ) * K +
      (n : ℝ) * ((n : ℝ) + 1) * K ≤ 6 * (n : ℝ) ^ 2 * K := by
    nlinarith [mul_nonneg (mul_nonneg h0 hK) (sub_nonneg.mpr hn')]
  have hXa := abs_le.mp hA
  have hYa := abs_le.mp hY
  have hZa := abs_le.mp hZ
  have hWa := abs_le.mp hW
  unfold Parisi.PinRemoval.coef
  rw [abs_le]
  constructor
  · linarith [hXa.1, hYa.2, hZa.2, hWa.1, hsum]
  · linarith [hXa.2, hYa.1, hZa.1, hWa.2, hsum]

public theorem pinRemovalCoef : Parisi.pinRemovalCoefStatement := by
  unfold Parisi.pinRemovalCoefStatement
  intro U _ p C K havg hK hC n hn t
  exact coef_bound p C K havg hK hC n hn t

end Parisi.PinRemoval.Proofs
