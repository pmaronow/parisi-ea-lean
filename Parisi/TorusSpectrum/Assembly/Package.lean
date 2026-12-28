module
public import Parisi.TorusSpectrum.Assembly.Bounds
public import Parisi.TorusSpectrum.Assembly.Symbols
public import Parisi.TorusSpectrum.Assembly.Rank
public import Parisi.TorusSpectrum.Assembly.Fourier
public import Parisi.Packages.Interface

public section
noncomputable section
open Filter
namespace Parisi
open Contracts

theorem torusSpectrum_of_fixed (cutoff : TSCutoffStatement) (fixed : TSFixedStatement) :
    TorusSpectrumStatement :=
  cutoff.mono fun d hd L => fixed d L hd.1 hd.2

theorem torusSpectrumPackage_of_leaves
    (coord : TSCoordinateStatement) (zeroSum : TSMeanZeroStatement)
    (chord : TSChordStatement) (sumChord : TSSumChordStatement) (fac : TSFactorStatement)
    (power : TSPowerStatement) (markov : TSMarkovStatement) (count : TSCountStatement)
    (arith : TSTailArithmeticStatement) (sq : TSEtaSquareStatement)
    (lower : TSEtaLowerStatement) (lim : TSEtaLimitStatement)
    (char : TSCharacterStatement) (waves : TSCharactersToWaveStatement)
    (forward : TSForwardAdapterStatement) (inverse : TSInverseSumAdapterStatement)
    (left : TSInversionAdapterStatement) (right : TSSynthesisAdapterStatement)
    (parseval : TSParsevalAdapterStatement) (shift : TSShiftAdapterStatement)
    (axes : TSAxesStatement) (lamMean : TSLamMeanStatement) (sub : TSFtSubStatement)
    (ns : TSNeighborSumStatement) (ks : TSKernelSumStatement) (sumFt : TSStencilFtStatement)
    (axisPhase : TSAxisPhaseStatement) (phase : TSLamPhaseStatement)
    (pair : TSPairStatement) (expand : TSHighExpansionStatement) (lo : TSLowActionStatement)
    (center : TSCenterActionStatement) (const : TSConstantStatement)
    (spatial : TSHighSpatialStatement) (others : TSOtherSpatialStatement)
    (freq : TSModeEnergyStatement) (sites : TSMeanEnergyStatement) (rows : TSProjectionRowsStatement) :
    TorusSpectrumPackageStatement := by
  intro geometry _scales
  have counts := TSCounts_of_leaves coord zeroSum chord sumChord fac power markov count
    arith sq lower lim
  have basic := TSBasic_of_adapters char waves forward inverse left right parseval shift
  have fourier := TSFourier_of_basic geometry basic coord axes lamMean sub ns ks sumFt
    axisPhase phase
  have symbols := TSSymbols_of_fourier fourier pair expand lo center const spatial others
  exact torusSpectrum_of_fixed counts.1 (TSFixed_of_energy fourier symbols counts.2 freq sites rows)

end Parisi
