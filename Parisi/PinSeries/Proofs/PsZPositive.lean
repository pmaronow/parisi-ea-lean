module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

private lemma exists_pos_weight {S : Type} [Fintype S] (w : S → ℝ)
    (hsum : 0 < ∑ h, w h) : ∃ h, 0 < w h := by
  by_contra hcon
  have hle : ∑ h, w h ≤ 0 :=
    Finset.sum_nonpos (fun h _ => le_of_not_gt (fun hh => hcon ⟨h, hh⟩))
  linarith

public theorem PsZPositive : Parisi.PsZPositiveStatement := by
  intro I S _ _ A w hw z
  unfold Parisi.psBase at hw
  obtain ⟨hnn, hsum⟩ := hw
  obtain ⟨h0, hh0⟩ := exists_pos_weight w hsum
  unfold Parisi.psZ
  refine Finset.sum_pos' (fun h _ => mul_nonneg (hnn h) (Real.exp_pos _).le) ?_
  exact ⟨h0, Finset.mem_univ _, mul_pos hh0 (Real.exp_pos _)⟩

end Parisi.PinSeries.Proofs
