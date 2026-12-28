module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

private lemma abs_sign_le_one (s : Bool) : |Parisi.sign s| ≤ 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma abs_u_le_one {V : Type} (σ : ℕ → Parisi.Spin V) (a b : ℕ) (z : V) :
    |Parisi.u σ a b z| ≤ 1 := by
  rw [Parisi.u, abs_mul]
  nlinarith [abs_sign_le_one (σ a z), abs_sign_le_one (σ b z),
    abs_nonneg (Parisi.sign (σ a z)), abs_nonneg (Parisi.sign (σ b z))]

private lemma abs_phiDiff_le_two {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) (a b : ℕ) (σ : ℕ → Parisi.Spin (Parisi.Torus d L))
    (x : Parisi.Torus d L) :
    |Parisi.Spatial.phiDiff s a b σ x| ≤ 2 := by
  show |Parisi.u σ a b x - Parisi.u σ a b (x + s)| ≤ 2
  rw [abs_le]
  obtain ⟨h1, h1'⟩ := abs_le.mp (abs_u_le_one σ a b x)
  obtain ⟨h2, h2'⟩ := abs_le.mp (abs_u_le_one σ a b (x + s))
  constructor <;> linarith

private lemma abs_outside_le {d : Parisi.Dim} {L : Parisi.Side}
    (hK : ∀ x z : Parisi.Torus d L, 0 ≤ Parisi.torusK d L x z)
    (x y : Parisi.Torus d L) (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (a b : ℕ) :
    |∑ z ∈ Parisi.xsExterior x y, Parisi.xsDiff x y z * Parisi.u σ a b z|
      ≤ ∑ z, (Parisi.torusK d L x z + Parisi.torusK d L y z) := by
  have term : ∀ z : Parisi.Torus d L,
      |Parisi.xsDiff x y z * Parisi.u σ a b z|
        ≤ Parisi.torusK d L x z + Parisi.torusK d L y z := by
    intro z
    rw [abs_mul]
    have hd : |Parisi.xsDiff x y z| ≤ Parisi.torusK d L x z + Parisi.torusK d L y z := by
      unfold Parisi.xsDiff
      rw [abs_le]
      have := hK x z
      have := hK y z
      constructor <;> linarith
    have hu := abs_u_le_one σ a b z
    nlinarith [abs_nonneg (Parisi.xsDiff x y z), abs_nonneg (Parisi.u σ a b z)]
  have inner : ∑ z ∈ Parisi.xsExterior x y, |Parisi.xsDiff x y z * Parisi.u σ a b z|
      ≤ ∑ z ∈ Parisi.xsExterior x y,
          (Parisi.torusK d L x z + Parisi.torusK d L y z) :=
    Finset.sum_le_sum fun z _ => term z
  have outer : ∑ z ∈ Parisi.xsExterior x y,
      (Parisi.torusK d L x z + Parisi.torusK d L y z)
        ≤ ∑ z, (Parisi.torusK d L x z + Parisi.torusK d L y z) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => add_nonneg (hK x z) (hK y z)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (inner.trans outer)

private lemma abs_row_le_two {d : Parisi.Dim} {L : Parisi.Side}
    (hK : Parisi.ValidProfile (Parisi.torusK d L))
    (hsum : ∀ x : Parisi.Torus d L, ∑ z, Parisi.torusK d L x z = 1)
    (x s : Parisi.Torus d L) (hrow : Parisi.xsRowId x s)
    (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (a b : ℕ) :
    |Parisi.Spatial.row s a b σ x| ≤ 2 := by
  have hr : Parisi.Spatial.row s a b σ x = Parisi.xsOutsideRow x s σ a b := by
    unfold Parisi.xsRowId at hrow
    exact hrow σ a b
  rw [hr]
  unfold Parisi.xsOutsideRow
  refine (abs_outside_le (fun x z => hK.2.1 x z) x (x + s) σ a b).trans ?_
  rw [Finset.sum_add_distrib, hsum x, hsum (x + s)]
  norm_num

public theorem XsPairBound : Parisi.XsPairBoundStatement := by
  unfold Parisi.XsPairBoundStatement
  intro d L hK hsum x s hrow σ a b
  have hp := abs_phiDiff_le_two s a b σ x
  have hr := abs_row_le_two hK hsum x s hrow σ a b
  unfold Parisi.Spatial.pairScore
  rw [abs_neg, abs_mul]
  exact (mul_le_mul hp hr (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Parisi.ExchangeScore.Proofs
