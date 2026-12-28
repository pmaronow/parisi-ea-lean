module
public import Parisi.Heat.Statements.Product

namespace Parisi.Heat.Proofs

private theorem abs_coord_le_norm {I : Type} [Fintype I] (q : I → ℝ) (j : I) :
    |q j| ≤ ‖q‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm q j

private theorem update_coord_le {I : Type} [Fintype I] [DecidableEq I]
    (q : I → ℝ) (i : I) (u : ℝ) (hu : u ∈ Set.Icc 0 (q i + 1)) (j : I) :
    |Function.update q i u j| ≤ ‖q‖ + 1 := by
  by_cases hj : j = i
  · rw [hj, Function.update_self, abs_of_nonneg hu.1]
    have h1 := abs_coord_le_norm q i
    linarith [hu.2, le_abs_self (q i)]
  · rw [Function.update_of_ne hj]
    have h1 := abs_coord_le_norm q j
    linarith

public theorem UpdatedBox : Parisi.Heat.UpdatedBoxStatement := by
  unfold Parisi.Heat.UpdatedBoxStatement
  intro I _ _ g hg q i _
  unfold Parisi.Heat.boxControl at hg
  obtain ⟨B, hB, hbound⟩ := hg (‖q‖ + 1) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro u hu z
  exact hbound (Function.update q i u) (fun j => update_coord_le q i u hu j) z

end Parisi.Heat.Proofs
