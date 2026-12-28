module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

open Parisi.Local

public theorem riExtendStep : Parisi.riExtendStepStatement := by
  unfold Parisi.riExtendStepStatement Parisi.riExtendStatement
  intro hdrop hsite hbounds p V instF instD instN K hK i hcav
  obtain ⟨_, hcard, htot⟩ := hdrop V K hK i
  obtain ⟨_, _, hdiff⟩ := hsite p V K hK i
  obtain ⟨hA1, hA2⟩ := hbounds p V K hK i
  unfold riSandwich at hcav ⊢
  obtain ⟨hlo, hhi⟩ := hcav
  have hc : (Fintype.card V : ℝ) = (Fintype.card {j : V // j ≠ i} : ℝ) + 1 := by
    exact_mod_cast hcard.symm
  have e1 : (Fintype.card V : ℝ) * riC p
      = (Fintype.card {j : V // j ≠ i} : ℝ) * riC p + riC p := by
    rw [hc]; ring
  have e2 : p.t / 4 * ∑ j, row K j
      = p.t / 4 * ∑ j, row (cavityProfile K i) j + p.t * row K i / 2 := by
    rw [htot]; ring
  constructor
  · linarith
  · linarith

end Parisi.RetentionIdentity.Proofs
