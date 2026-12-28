module
public import Parisi.AuxPath.Assembly.IPKernel
public import Parisi.AuxPath.Assembly.IPIndex
public import Parisi.AuxPath.Assembly.IPLog
public import Parisi.AuxPath.Assembly.IPMark

@[expose] public section
noncomputable section
namespace Parisi

theorem auxPathIP_of_leaves
    (hb : auxPathIPBaseStatement) (ht : auxPathIPTestStatement)
    (hm : auxPathIPMeasStatement) (hc : auxPathIPCoupleStatement)
    (hr : auxPathIPRegularStatement) (hf : auxPathIPFiberStatement)
    (hl : auxPathIPLipschitzStatement) (ho : auxPathIPOuterStatement)
    (he : auxPathIPLevelsStatement) (hi : auxPathIPNodesStatement)
    (hs : auxPathIPSplitStatement) (hforest : auxPathIPForestStatement)
    (hlabels : auxPathIPLabelsStatement) (hn : auxPathIPNormalizeStatement)
    (hw : auxPathIPWeightMeasStatement) (hp : auxPathIPWeightLawStatement)
    (hv : auxPathIPVertexStatement) (ha : auxPathIPEdgeStatement)
    (hmarks : auxPathIPMarksStatement) (hcoord : auxPathIPCoordStatement)
    (hj : auxPathIPNoiseJoinStatement) (hnm : auxPathIPNoiseMatchStatement)
    (hmom : auxPathIPMomentStatement) (himage : auxPathIPImageStatement)
    (hd : auxPathIPDonorLogStatement) (hu : auxPathIPUniformStatement)
    (hadd : auxPathIPAddStatement) (henergy : auxPathIPEnergyStatement)
    (hfub : auxPathIPFubiniStatement) (hrec : auxPathIPRecursionStatement)
    (hmul : auxPathIPMultStatement) (hend : auxPathIPTerminalStatement)
    (hfact : auxPathIPFactorStatement) (hproj : auxPathIPProjectStatement)
    (hmark : auxPathIPDonorMarkStatement) (hq : auxPathIPQuotientStatement)
    (hret : auxPathIPRetainedStatement)
    (hg : Contracts.GaussianStatement) (hk : Contracts.AuxKernelStatement)
    (hsm : AuxPath.IP.smoothInput) :
    auxPathIPLogStatement ∧ auxPathIPDerivativeStatement := by
  have hA := auxPathIPAnalytic_of_leaves hb ht hm hc hr hf hl ho hk
  have hI := auxPathIPIndex_of_leaves he hi hs hforest hlabels hn hw hp hv ha hmarks hcoord hj hnm
  have hL := auxPathIPLog_of_leaves hmom himage hd hu hadd henergy hfub hrec hg hI hA
  exact ⟨hL, auxPathIPMark_of_leaves hmul hend hfact hproj hmark hq hret ht hsm hI hA hL⟩

end Parisi
