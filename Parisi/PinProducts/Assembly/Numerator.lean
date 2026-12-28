module
public import Parisi.PinProducts.Statements.Numerator

public section
noncomputable section
namespace Parisi
open Spatial

theorem PPNMass_of_steps (pattern : PPNPatternStatement) (events : PPNEventWeightStatement)
    (cond : PPNConditionStatement) (shift : PPNAtomShiftStatement)
    (zero : PPNZeroShiftStatement) : PPNMassStatement := by
  intro p i d L B env σ
  let H := (auxSpin p (torusK d L) (amp d L i B)).hamiltonian env
  have hp := (pattern d L B).1
  exact (cond d L B H hp (events d L H) σ).trans
    (shift d L B H (PP.zeroH p i B env) hp (zero p i d L B env) σ)

theorem PPNMeasurable_of_steps (mass : PPNMassStatement) (leaf : PPNLeafEvalStatement)
    (hidden : PPNExtraStatement) (zero : PPNZeroMeasurableStatement)
    (atoms : PPNFromAtomsStatement) : PPNMeasurableStatement := by
  intro p i d L B
  refine atoms d L B (PP.G p i B) (PP.zeroH p i B) (mass p i d L B) ?_
  intro σ
  exact zero p i d L B σ (hidden d L (amp d L i B) σ (leaf d L (amp d L i B) σ))

theorem PPNBlocks_of_steps (amplitude : PPEAmplitudeStatement) (pattern : PPNPatternStatement)
    (mass : PPNMassStatement) (column : PPNColumnStatement) (force : PPNExtraForceStatement)
    (tilt : PPNTiltStatement) (block : PPNBlockStatement) : PPNBlocksStatement := by
  intro p i d L B env A hA
  refine block p i d L B A env (mass p i d L B env) ((pattern d L B).2 A hA) ?_
  intro σ hσ
  exact tilt p i d L B A env σ (force i d L B A env.2 σ)
    (column p d L B (amplitude p d L B) env.1 A σ hσ)

theorem PPNModel_of_steps (amplitude : PPEAmplitudeStatement)
    (pattern : PPNPatternStatement) (events : PPNEventWeightStatement)
    (cond : PPNConditionStatement) (shift : PPNAtomShiftStatement)
    (zero : PPNZeroShiftStatement) (leaf : PPNLeafEvalStatement)
    (hidden : PPNExtraStatement) (zeroMeas : PPNZeroMeasurableStatement)
    (atoms : PPNFromAtomsStatement) (test : PPNTestStatement) (column : PPNColumnStatement)
    (force : PPNExtraForceStatement) (tilt : PPNTiltStatement)
    (block : PPNBlockStatement) : PPNModelStatement := by
  have mass := PPNMass_of_steps pattern events cond shift zero
  have meas := PPNMeasurable_of_steps mass leaf hidden zeroMeas atoms
  have blocks := PPNBlocks_of_steps amplitude pattern mass column force tilt block
  intro p i d L B
  refine ⟨meas p i d L B, ?_⟩
  intro env
  exact ⟨test p i d L B env (pattern d L B).1 (mass p i d L B env), blocks p i d L B env⟩

end Parisi
