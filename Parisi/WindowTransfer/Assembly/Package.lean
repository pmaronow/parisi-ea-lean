module
public import Parisi.WindowTransfer.Assembly.Bound
public import Parisi.WindowTransfer.Assembly.Limit
public import Parisi.WindowTransfer.Assembly.Criterion
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem windowTransfer_of_blockLimit (hl : WTBlockLimitStatement)
    (hc : WTJointCriterionStatement) (hs : WTSingletonStatement) : WindowTransferStatement := by
  refine ⟨?_, hs⟩
  intro p Λ h k L A hA
  exact (hc k (fun d => Torus d (L d)) (fun d => finite p d (L d)) A Λ).mpr
    (hl p Λ h L A hA)

theorem windowTransferPackage_of_leaves
    (hradius : WTBlockRadiusStatement) (hcompact : WTCompactTestStatement)
    (hintegrate : WTIntegrateStatement) (hreadout : WTReadoutStatement)
    (hcompare : WTComparisonLimitStatement) (htransport : WTTestTransportStatement) :
    WindowTransferPackageStatement := by
  intro hw hr hu
  have hM := wtBlockMajorant_of_radius hradius hcompact
  have hi := wtBlockIntegral_of_majorant hM hintegrate
  have hb := wtBlockBound_of_integral hi hreadout hr
  have hl := wtBlockLimit_of_comparison hcompare hb (wtSelectedLocal_of_uniform hu) wtSumLimit
  have hc := wtJointCriterion_of_transport htransport wtDiagIntegral hw hr
  exact windowTransfer_of_blockLimit hl hc (wtSingleton_of_criterion hc)

end Parisi
