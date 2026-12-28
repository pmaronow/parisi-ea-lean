module
public import Parisi.Concentration.Assembly.Density
public import Parisi.Concentration.Assembly.Entropy
public import Parisi.Concentration.Assembly.Smoothing
public import Parisi.Concentration.Assembly.Tails
public import Parisi.Concentration.Assembly.Transport
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi
open Contracts

theorem concentrationPackage_of_steps (hr : ConcReindexStatement) (hv : ConcVolumeStatement)
    (hu : ConcUniformStatement) (hp : ConcPullStatement) (ht : ConcFinTailStatement) :
    ConcentrationPackageStatement := by
  intro _ hb
  exact concentration_of_transport (concIntegrable_of_brascamp hu)
    (concEmpty_of_zero concZero_of_lip) (concTransport_of_fin hr hv hu hp ht) hb

theorem concentrationPackage_of_leaves
    (hs : ConcSlopeStatement) (hg : ConcGradientStatement)
    (hb : ConcTiltBoundsStatement) (hc : ConcHalfChainStatement)
    (he : ConcEnergyStatement) (hlsi : ConcLSIStatement) (hh : ConcHerbstStatement)
    (hline : ConcLineDerivStatement) (hsq : ConcSquareDerivStatement)
    (hchord : ConcChordStatement) (hv : ConcVolumeStatement)
    (hd : ConcDensityStatement) (hn : ConcNormalizeStatement)
    (hu : ConcUniformStatement) (hclip : ConcClipStatement) (hk : ConcKernelStatement)
    (ha : ConcAverageLipStatement) (hl : ConcClipLimitStatement)
    (hm : ConcMeanLimitStatement) (hf : ConcFatouStatement)
    (hche : ConcChernoffStatement) (hboth : ConcBothStatement) (hp : ConcPullStatement) :
    ConcentrationPackageStatement :=
  concentrationPackage_of_steps (concReindex_of_leaves hline hsq hchord hv hd hn) hv hu hp
    (concFinTail_of_limits (concSmoothMGF_of_leaves hs hg hb hc he hlsi hh)
      (concApproximation_of_leaves hu hclip hk ha hl) hm hf hche hboth)

end Parisi
