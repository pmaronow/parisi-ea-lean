module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

public theorem sgDelta : Parisi.sgDeltaStatement := by
  intro d L m W σ τ

  have hiff : Parisi.sgRestrict m W σ = Parisi.sgRestrict m W τ ↔
      ∀ j : Fin m, ∀ z ∈ W, σ j.val z = τ j.val z := by
    constructor
    · intro h j z hz
      exact congrFun (congrFun h j) ⟨z, hz⟩
    · intro h
      funext j z
      exact h j z.val z.2

  have hpow : ((2:ℝ)^W.card)^m = (2:ℝ)^(m * W.card) := by
    rw [← pow_mul, Nat.mul_comm]
  by_cases hall : ∀ j : Fin m, ∀ z ∈ W, σ j.val z = τ j.val z
  ·
    have hf : ∀ j : Fin m,
        (if ∀ z ∈ W, σ j.val z = τ j.val z then (2:ℝ)^W.card else 0) = (2:ℝ)^W.card := by
      intro j
      split_ifs with h
      · rfl
      · exact absurd (hall j) h
    have hprod : (∏ j : Fin m, if ∀ z ∈ W, σ j.val z = τ j.val z then (2:ℝ)^W.card else 0)
        = (2:ℝ)^(m * W.card) := by
      refine (Finset.prod_congr rfl (fun j _ => hf j)).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
    refine hprod.trans ?_
    split_ifs with h
    · rfl
    · exact absurd (hiff.mpr hall) h
  ·
    obtain ⟨j, hj⟩ := not_forall.mp hall
    have hprod : (∏ j : Fin m, if ∀ z ∈ W, σ j.val z = τ j.val z then (2:ℝ)^W.card else 0)
        = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      show (if ∀ z ∈ W, σ j.val z = τ j.val z then (2:ℝ)^W.card else 0) = 0
      split_ifs
      rfl
    refine hprod.trans ?_
    split_ifs with h
    · exact absurd (hiff.mp h) hall
    · rfl

end Parisi.StarGeometry.Proofs
