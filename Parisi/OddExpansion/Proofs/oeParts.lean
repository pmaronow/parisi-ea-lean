module
public import Parisi.OddExpansion.Statements.Components

namespace Parisi.OddExpansion.Proofs

private theorem oeParts_mass_nonneg {X : Type} :
    ∀ l : List (ℝ × X), 0 ≤ Parisi.Spatial.mass l
  | [] => by simp [Parisi.Spatial.mass]
  | a :: l => by
    have ih := oeParts_mass_nonneg l
    unfold Parisi.Spatial.mass at ih ⊢
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (abs_nonneg _) ih

private theorem oeParts_input_width_le {d : Parisi.Dim} {L : Parisi.Side}
    (N : Parisi.Spatial.Node d L) (v : ℕ) (hw : N.width ≤ v) :
    N.input.width ≤ v := by
  have hw' : Parisi.Spatial.chainWidth N.chain + N.input.width ≤ v := hw
  exact Nat.le_trans (Nat.le_add_left N.input.width (Parisi.Spatial.chainWidth N.chain)) hw'

public theorem oeParts : Parisi.oePartsStatement := by
  intro d L hdec N r m n v R hstep
  obtain ⟨_, hn, _, hr, hOK, _, _, _⟩ := hstep
  obtain ⟨_, hsmall, hodd, hw⟩ := hOK
  have hwidth : N.input.width ≤ v := oeParts_input_width_le N v hw
  obtain ⟨l, hmass, hval, hparts⟩ := hdec n R r N.input hn hr hsmall hodd
  refine ⟨l, ?_⟩
  unfold Parisi.oeParts
  refine ⟨oeParts_mass_nonneg l, ?_, ?_, ?_⟩
  · exact le_trans hmass (Nat.cast_le.mpr hwidth)
  · intro σ y
    exact hval σ y
  · intro a ha
    exact hparts a ha

end Parisi.OddExpansion.Proofs
