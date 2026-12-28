module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

open Parisi

private lemma weighted_sum_eq {U V : Type} [Fintype U] [Fintype V] (q : U → ℝ)
    (hq : ∀ u, 0 ≤ q u) (f g : U → V → ℝ) :
    (∑ x : V, ∑ u : U, q u * (f u x * g u x)) / (Fintype.card V : ℝ) =
      ∑ p : U × V, (Real.sqrt (q p.1 / (Fintype.card V : ℝ)) * f p.1 p.2) *
        (Real.sqrt (q p.1 / (Fintype.card V : ℝ)) * g p.1 p.2) := by
  have key : ∀ p : U × V, (Real.sqrt (q p.1 / (Fintype.card V : ℝ)) * f p.1 p.2) *
      (Real.sqrt (q p.1 / (Fintype.card V : ℝ)) * g p.1 p.2) =
      q p.1 / (Fintype.card V : ℝ) * (f p.1 p.2 * g p.1 p.2) := by
    intro p
    have h := Real.mul_self_sqrt
      (div_nonneg (hq p.1) (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ (Fintype.card V : ℝ)))
    linear_combination (f p.1 p.2 * g p.1 p.2) * h
  simp only [key]
  simp only [Fintype.sum_prod_type, Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma oeDot_eq_sum {d : Dim} {L : Side} {n : ℕ} (q : OETuple d L n → ℝ)
    (hq : ∀ u, 0 ≤ q u) (G H : Parisi.Spatial.Field d L) :
    Parisi.oeDot q G H = ∑ p : OETuple d L n × Torus d L,
      (Real.sqrt (q p.1 / (Fintype.card (Torus d L) : ℝ)) * G (oeExtend p.1) p.2) *
        (Real.sqrt (q p.1 / (Fintype.card (Torus d L) : ℝ)) * H (oeExtend p.1) p.2) := by
  unfold Parisi.oeDot Parisi.mean
  exact weighted_sum_eq q hq (fun u x => G (oeExtend u) x) (fun u x => H (oeExtend u) x)

public theorem oeCS : Parisi.oeCSStatement := by
  unfold Parisi.oeCSStatement
  intro d L n q hq F Y
  have hA : 0 ≤ Parisi.oeDot q F F := by
    rw [oeDot_eq_sum q hq F F]
    exact Finset.sum_nonneg (fun p _ => mul_self_nonneg _)
  have hsq : Parisi.oeDot q F Y ^ 2 ≤ Parisi.oeDot q F F * Parisi.oeDot q Y Y := by
    rw [oeDot_eq_sum q hq F Y, oeDot_eq_sum q hq F F, oeDot_eq_sum q hq Y Y]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (OETuple d L n × Torus d L))
      (fun p => Real.sqrt (q p.1 / (Fintype.card (Torus d L) : ℝ)) * F (oeExtend p.1) p.2)
      (fun p => Real.sqrt (q p.1 / (Fintype.card (Torus d L) : ℝ)) * Y (oeExtend p.1) p.2)
    simp only [sq] at h1 ⊢
    exact h1
  have h2 := Real.abs_le_sqrt hsq
  rw [Real.sqrt_mul hA] at h2
  exact h2

end Parisi.OddExpansion.Proofs
