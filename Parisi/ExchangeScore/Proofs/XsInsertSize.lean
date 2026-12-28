module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

private lemma abs_feature_sum_le {d : Dim} {L : Side}
    (hf : ∀ (c : Spin (Torus d L)) (j : Features (Torus d L)), |feature c j| = 1)
    (n : ℕ) (j : Features (Torus d L)) (σ : ℕ → Spin (Torus d L)) :
    |∑ a ∈ Finset.range n, feature (σ a) j| ≤ (n : ℝ) := by
  calc |∑ a ∈ Finset.range n, feature (σ a) j|
      ≤ ∑ a ∈ Finset.range n, |feature (σ a) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _a ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl (fun a _ => hf _ _)
    _ = (n : ℝ) := by simp

private lemma abs_insert_bracket_le {d : Dim} {L : Side}
    (hf : ∀ (c : Spin (Torus d L)) (j : Features (Torus d L)), |feature c j| = 1)
    (n : ℕ) (j : Features (Torus d L)) (σ : ℕ → Spin (Torus d L)) :
    |(∑ a ∈ Finset.range n, feature (σ a) j) - (n : ℝ) * feature (σ n) j| ≤ 2 * (n : ℝ) := by
  have h1 := abs_le.mp (abs_feature_sum_le hf n j σ)
  have hm : |(n : ℝ) * feature (σ n) j| = (n : ℝ) := by
    rw [abs_mul, hf, abs_of_nonneg (Nat.cast_nonneg n), mul_one]
  have h2 := abs_le.mp (le_of_eq hm)
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

public theorem XsInsertSize : Parisi.XsInsertSizeStatement := by
  unfold Parisi.XsInsertSizeStatement
  intro d L hf n j U M hU σ
  show |U σ * ((∑ a ∈ Finset.range n, feature (σ a) j) - (n : ℝ) * feature (σ n) j)|
    ≤ M * (2 * (n : ℝ))
  have hX := abs_insert_bracket_le hf n j σ
  calc |U σ * ((∑ a ∈ Finset.range n, feature (σ a) j) - (n : ℝ) * feature (σ n) j)|
      = |U σ| * |(∑ a ∈ Finset.range n, feature (σ a) j) - (n : ℝ) * feature (σ n) j| :=
        abs_mul _ _
    _ ≤ M * (2 * (n : ℝ)) :=
        mul_le_mul (hU σ) hX (abs_nonneg _) (le_trans (abs_nonneg _) (hU σ))

end Parisi.ExchangeScore.Proofs
