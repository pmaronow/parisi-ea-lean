module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open Parisi Local Contracts

private lemma nfFraction_le_one_aux {V : Type} [Fintype V] [Nonempty V] (s : Finset V) :
    nfFraction s ≤ 1 := by
  unfold nfFraction
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ s

public theorem nfLossNear : Parisi.nfLossNearStatement := by
  intro p V _ _ _ K ε α s _hs hε hα1 hα2 hthin hdef hloss
  unfold nfLoss at hloss
  unfold nfNear
  have hfrac : nfFraction s ≤ 1 := nfFraction_le_one_aux s
  have hI : 0 ≤ |increment p (retained K α s) - optimum p| := abs_nonneg _
  have hIlt : |increment p (retained K α s) - optimum p| < ε := by
    linarith
  have hthinlt : thin (retained K α s) < ε := by
    linarith
  have hdeflt : defect (retained K α s) < ε := by
    linarith
  refine ⟨?_, ?_, hIlt, ?_, ?_⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [sub_zero, abs_of_nonneg hthin]
    exact hthinlt
  · rw [sub_zero, abs_of_nonneg hdef]
    exact hdeflt

end Parisi.NearFull.Proofs
