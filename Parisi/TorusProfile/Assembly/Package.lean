module
public import Parisi.TorusProfile.Assembly.Geometry
public import Parisi.TorusProfile.Assembly.Disorder
public import Parisi.TorusProfile.Assembly.Energy
public import Parisi.TorusProfile.Assembly.Translation
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem tpContract_of_parts (valid : tpValidStatement) (law : tpEnsembleStatement)
    (rows : tpRowsStatement) (shift : tpTranslationStatement) : TorusProfileStatement := by
  intro p d L
  exact ⟨valid d L, law p d L, rows d L, fun a => (shift p d L a).2.2⟩

theorem torusProfilePackage_of_leaves
    (validGraph : tpValidFromGraphStatement)
    (liftAxes : tpLiftAxesStatement)
    (stepEntry : tpStepEntryStatement)
    (cover : tpCoverStepsStatement)
    (outside : tpOutsideStatement)
    (action : tpRowActionStatement)
    (mass : tpRowMassStatement)
    (square : tpRowSquareStatement)
    (win : tpRowWindowStatement)
    (reindex : tpReindexStatement)
    (selectInj : tpSelectInjStatement)
    (coord : tpCoordinateStatement)
    (splitEnergy : tpSplitEnergyStatement)
    (stepTerm : tpStepTermStatement)
    (groupEnergy : tpGroupEnergyStatement)
    (perm : tpShiftPermStatement)
    (shiftEnergy : tpShiftEnergyStatement)
    (boltzmannMass : tpBoltzmannMassStatement)
    (atomic : tpAtomicMapStatement)
    (lawMeas : tpLawMeasurableStatement)
    (invMap : tpInvariantMapStatement) : TorusProfilePackageStatement := by
  intro graph spin rep _gaussian
  have valid := tpValid_of_graph graph validGraph
  have bonds := tpBonds_of_steps graph valid liftAxes stepEntry cover outside
  have rows := tpRows_of_action graph rep valid action mass square win
  have disorderLaw := tpDisorder_of_projection (tpProject_of_reindex reindex)
    selectInj (tpScaleVector_of_coordinate coord)
  have energyEq := tpEnergy_of_sums splitEnergy (tpSumBonds_of_terms stepTerm) groupEnergy
  have ensemble := tpEnsemble_of_coupling bonds disorderLaw (tpRealization_of_energy spin energyEq)
  have boltz := tpBoltzmannMap_of_masses spin boltzmannMass atomic
  have shift := tpTranslation_of_gibbs spin perm (tpNoiseLaw_of_reindex reindex)
    (tpGibbsShift_of_energy perm shiftEnergy boltz) lawMeas invMap
  exact tpContract_of_parts valid ensemble rows shift

end Parisi
