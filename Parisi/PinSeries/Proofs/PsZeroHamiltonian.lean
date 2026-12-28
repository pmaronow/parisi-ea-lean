module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

private theorem heat_start_apply {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset I) (z : I → ℝ) (i : I) :
    Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z i = if i ∈ M then 0 else z i := by
  by_cases hi : i ∈ M
  · simp [Parisi.Local.heatPoint, Parisi.psStart, hi]
  · simp [Parisi.Local.heatPoint, Parisi.psStart, hi]

private theorem lin_start_congr {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset I) (a c : I → ℝ) (hac : ∀ j, j ∉ M → a j = c j) (z : I → ℝ) :
    Parisi.Local.lin a (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) =
      Parisi.Local.lin c (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) := by
  unfold Parisi.Local.lin
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heat_start_apply]
  by_cases hi : i ∈ M
  · simp [hi]
  · simp [hi, hac i hi]

private theorem psZ_start_congr {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (M : Finset I) (A C : S → I → ℝ) (w : S → ℝ)
    (hAC : ∀ h j, j ∉ M → A h j = C h j) (z : I → ℝ) :
    Parisi.psZ A w (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) =
      Parisi.psZ C w (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) := by
  unfold Parisi.psZ
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [lin_start_congr M (A h) (C h) (hAC h) z]

public theorem PsZeroHamiltonian : Parisi.PsZeroHamiltonianStatement := by
  unfold Parisi.PsZeroHamiltonianStatement
  intro _ _ _ _ _ _ _ A w B M hA z σ τ hστ
  unfold Parisi.psExteriorRows at hA
  unfold Parisi.psH
  congr 1
  exact psZ_start_congr M (fun l => A (σ, l)) (fun l => A (τ, l)) w
    (fun l j hj => hA σ τ hστ l j hj) z

end Parisi.PinSeries.Proofs
