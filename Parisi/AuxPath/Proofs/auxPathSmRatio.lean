module
public import Parisi.AuxPath.Statements.Smooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Parisi.AuxPath.Proofs

open Set Finset

private noncomputable abbrev logOneSum (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖

private theorem logOneSum_nonneg (n : ℕ) : 0 ≤ logOneSum n :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem logWithin_le_logOneSum (n i : ℕ) (hi : i ≤ n) :
    ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖ ≤ logOneSum n :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem log_contDiffOn_Ioi :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log (Ioi (0 : ℝ)) :=
  Real.contDiffOn_log.mono fun y hy => by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact (show (0 : ℝ) < y from hy).ne'

private theorem range_subset_Ioi_of_pos {E : Type} {R : E → ℝ} (hpos : ∀ u, 0 < R u) :
    Set.range R ⊆ Ioi (0 : ℝ) := by
  rintro _ ⟨u, rfl⟩
  exact hpos u

public theorem auxPathSmRatio : Parisi.auxPathSmRatioStatement := by
  intro E _ _ n D hD
  refine ⟨(Nat.factorial n : ℝ) * logOneSum n * D ^ n, ?_, ?_⟩
  · have hD0 : 0 ≤ D := by linarith
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (logOneSum_nonneg n)) (pow_nonneg hD0 n)
  · intro R x hR hpos hx hDer
    have hrange : Set.range R ⊆ Ioi (0 : ℝ) := range_subset_Ioi_of_pos hpos
    have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) (R x)‖ ≤ logOneSum n := by
      intro i hi
      rw [hx]
      exact logWithin_le_logOneSum n i hi
    have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast le_top
    have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) hrange isOpen_Ioi.uniqueDiffOn
      log_contDiffOn_Ioi hR hn x hC hDer
    exact key

end Parisi.AuxPath.Proofs
