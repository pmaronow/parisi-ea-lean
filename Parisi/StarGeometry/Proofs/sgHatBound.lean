module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

private lemma sgHat_term_le {d : Parisi.Dim} {L : Parisi.Side} {m : ℕ}
    (W : Finset (Parisi.Torus d L)) (F : Parisi.Spatial.Test d L)
    (T : Fin m → Finset (Parisi.Torus d L))
    (hF : Parisi.Spatial.UnitTest F) (hT : ∀ σ, |Parisi.sgWalsh T σ| = 1)
    (x : Fin m → Parisi.Spin W) :
    |F (Parisi.sgExtend m W x) * Parisi.sgWalsh T (Parisi.sgExtend m W x)| ≤ 1 := by
  rw [abs_mul, hT (Parisi.sgExtend m W x), mul_one]
  exact hF (Parisi.sgExtend m W x)

private lemma sgHat_sum_one {d : Parisi.Dim} {L : Parisi.Side} {m : ℕ}
    (W : Finset (Parisi.Torus d L))
    (hcard : Fintype.card (Fin m → Parisi.Spin W) = 2^(m * W.card)) :
    (∑ _x : Fin m → Parisi.Spin W, (1:ℝ)) = (2:ℝ)^(m * W.card) := by
  rw [Finset.sum_const, Finset.card_univ, hcard]
  simp

public theorem sgHatBound : Parisi.sgHatBoundStatement := by
  unfold Parisi.sgHatBoundStatement
  intro d L m W F T hF hcard hT
  have hpos : (0:ℝ) < (2:ℝ)^(m * W.card) := by positivity
  have hnum : |∑ x : Fin m → Parisi.Spin W,
      F (Parisi.sgExtend m W x) * Parisi.sgWalsh T (Parisi.sgExtend m W x)|
        ≤ ∑ _x : Fin m → Parisi.Spin W, (1:ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => sgHat_term_le W F T hF hT x)
  rw [sgHat_sum_one W hcard] at hnum
  unfold Parisi.sgHat
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr hnum

end Parisi.StarGeometry.Proofs
