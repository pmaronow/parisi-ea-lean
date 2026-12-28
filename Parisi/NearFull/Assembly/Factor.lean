module
public import Parisi.NearFull.Statements.Factor

@[expose] public section
namespace Parisi

theorem nfEnergy_of_bonds (off : nfOffEdgeStatement) (bonds : nfBondSumStatement)
    (zeroEnergy : nfZeroEnergyStatement) (fields : nfFieldSplitStatement) : nfEnergyStatement := by
  intro p U W V _ _ _ _ _ _ e A B h z
  exact fields p U W V e A B z (zeroEnergy p W _)
    (bonds p U V (nfLeft e) A B h.1 (off U W V e A B h) z)

theorem nfFactor_of_energy (energy : nfEnergyStatement) (noise : nfNoiseStatement)
    (part : nfPartitionStatement) (prod : nfProductStatement)
    (zeroEnergy : nfZeroEnergyStatement) (iso : nfIsolatesStatement) : nfFactorStatement := by
  intro spin p U W V _ _ _ _ _ _ e A B h
  refine ⟨noise U V (nfLeft e), noise W V (nfRight e), ?_⟩
  intro z
  have hs := energy p U W V e A B h z
  have hp := part U W V e _ _ _ hs
  exact ⟨hp, prod spin U W V e _ _ _ hs hp, iso spin p W _ (zeroEnergy p W _)⟩

end Parisi
