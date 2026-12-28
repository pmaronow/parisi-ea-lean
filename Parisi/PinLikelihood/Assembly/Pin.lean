module
public import Parisi.PinLikelihood.Statements.Pin

public section
namespace Parisi
open Spatial

theorem plPinnedInvariant_of_energy
    (single : plSingletonStatement) (fixed : plFixedStatement)
    (boltz : plBoltzmannShiftStatement) (pin : plPinnedConstantStatement)
    (edge : plEdgeSignStatement) (boundary : plBoundaryIdentityStatement)
    (center : plCenteredEnergyStatement) (change : plEnergyChangeStatement) :
    plPinnedInvariantStatement := by
  intro p d L B i z τ
  let K := auxSpin p (torusK d L) (amp d L i B)
  refine pin fixed boltz single _ (K.hamiltonian (z,τ)) (K.hamiltonian (plT p B z,τ)) B ?_
  intro σ hσ
  have h := change center p d L B z σ
  rw [boundary edge p d L B z σ hσ, sub_self] at h
  have he := sub_eq_zero.mp h
  dsimp only [K, auxSpin]
  rw [add_sub_add_comm, add_sub_add_comm (profileEnergy p (torusK d L) (plT p B z) σ), he]

end Parisi
