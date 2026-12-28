module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

private lemma sgInversion_pair_sum (d : Parisi.Dim) (L : Parisi.Side) (m : ℕ)
    (W : Finset (Parisi.Torus d L)) (F : Parisi.Spatial.Test d L) (σ : Parisi.Spatial.Config d L) :
    ∑ T ∈ Parisi.sgMasks m W, Parisi.sgHat W F T * Parisi.sgWalsh T σ =
      (∑ x : Fin m → Parisi.Spin W, F (Parisi.sgExtend m W x) *
        ∑ T ∈ Parisi.sgMasks m W,
          Parisi.sgWalsh T (Parisi.sgExtend m W x) * Parisi.sgWalsh T σ) /
        (2:ℝ)^(m * W.card) := by
  have hA : ∀ T : Fin m → Finset (Parisi.Torus d L),
      Parisi.sgHat W F T * Parisi.sgWalsh T σ =
        (∑ x : Fin m → Parisi.Spin W, F (Parisi.sgExtend m W x) *
          (Parisi.sgWalsh T (Parisi.sgExtend m W x) * Parisi.sgWalsh T σ)) /
          (2:ℝ)^(m * W.card) := by
    intro T
    unfold Parisi.sgHat
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl (fun T _ => hA T), ← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

private lemma sgInversion_core (d : Parisi.Dim) (L : Parisi.Side) (m : ℕ)
    (W : Finset (Parisi.Torus d L)) (F : Parisi.Spatial.Test d L) (σ : Parisi.Spatial.Config d L)
    (hF : F (Parisi.sgExtend m W (Parisi.sgRestrict m W σ)) = F σ)
    (hker : ∀ x : Fin m → Parisi.Spin W,
      (∑ T ∈ Parisi.sgMasks m W, Parisi.sgWalsh T (Parisi.sgExtend m W x) * Parisi.sgWalsh T σ) =
        if x = Parisi.sgRestrict m W σ then (2:ℝ)^(m * W.card) else 0) :
    F σ = ∑ T ∈ Parisi.sgMasks m W, Parisi.sgHat W F T * Parisi.sgWalsh T σ := by
  have hN : (2:ℝ)^(m * W.card) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [sgInversion_pair_sum d L m W F σ, Finset.sum_eq_single (Parisi.sgRestrict m W σ)]
  · rw [hker (Parisi.sgRestrict m W σ)]
    split_ifs with h
    · rw [mul_div_assoc, div_self hN, mul_one]
      exact hF.symm
    · exact absurd rfl h
  · intro x _ hx
    rw [hker x]
    split_ifs with h
    · exact absurd h hx
    · simp
  · intro h
    exact absurd (Finset.mem_univ _) h

public theorem sgInversion : Parisi.sgInversionStatement := by
  intro d L m W F σ hF hker
  exact sgInversion_core d L m W F σ hF hker

end Parisi.StarGeometry.Proofs
