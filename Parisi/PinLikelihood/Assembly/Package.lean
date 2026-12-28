module
public import Parisi.PinLikelihood.Assembly.Images
public import Parisi.PinLikelihood.Assembly.Moments
public import Parisi.PinLikelihood.Assembly.Change
public import Parisi.PinLikelihood.Assembly.Pin
public import Parisi.PinLikelihood.Assembly.Factor
public import Parisi.Packages.Interface

public section
namespace Parisi
open Spatial Contracts

theorem plGram_of_gaussian (gauss : GaussianStatement) : plGramStatement := by
  intro I J K _ _ _ A B h
  exact congrArg (fun P : Law (K → ℝ) => P.toMeasure) (gauss.2.2.2.2 I J K A B h)

theorem plProfile_of_torus (torus : TorusProfileStatement) : plProfileStatement := by
  intro d L
  have h := torus ⟨1, 1, one_pos, one_pos⟩ d L
  exact ⟨h.1, fun x => (h.2.2.1 x).1⟩

theorem plSingleton_of_spin (spin : SpinKernelStatement) : plSingletonStatement := by
  intro V _ _ H
  exact (spin.1 V H).2.2.1

theorem plFixed_of_spin (spin : SpinKernelStatement) : plFixedStatement := by
  intro V _ _ H B
  exact ((spin.1 V H).2.2.2.2 B).2

theorem plMeasurableG_of_aux (aux : AuxKernelStatement) : plMeasurableGStatement := by
  intro p d L B i
  exact ((aux p d L).2.2.2.2.2.1 (torusK d L) (amp d L i B) B).1

theorem pinLikelihood_of_moments (ex : plExactStatement) (bound : plBoundStatement)
    (fac : plFactorStatement) : PinLikelihoodStatement := by
  intro p d L B
  exact ⟨ex p d L B, bound p d L B, fac p d L B⟩

theorem pinLikelihoodPackage_of_leaves
    (cancel : plDensityCancelStatement) (ev : plAffineEvalStatement)
    (square : plGaussianSquareStatement) (sc : plScalesStatement)
    (st : plStandardizeStatement) (axes : plAxesStatement)
    (orth : plOrthogonalStatement) (diag : plDiagonalStatement)
    (power : plPowerIdentityStatement) (sep : plSeparatedMomentStatement)
    (en : plEnumerateStatement) (sq : plEdgeSquareStatement)
    (diagRow : plDiagonalRowStatement) (off : plOffDiagonalStatement)
    (shift : plShiftEvalStatement) (point : plPointVarianceStatement)
    (total : plSumVarianceStatement) (rules : plLinRulesStatement)
    (pairEv : plPairRowsEvalStatement) (pairGram : plPairGramStatement)
    (noiseEv : plNoiseEvalStatement) (ff : plFieldGramStatement)
    (fe : plMixedGramStatement) (zip : plZipLawStatement)
    (tensor : plTensorStatement) (transfer : plTransferIntegralStatement)
    (siteProd : plSiteProductStatement) (powProd : plPowerProductStatement)
    (obs : plObserveEvalStatement) (unmask : plUnmaskStatement)
    (one : plOneStatement) (half : plHalfStatement)
    (sum : plExponentSumStatement) (root : plRootBoundStatement)
    (site : plSiteBoundStatement) (prod : plProductBoundStatement)
    (mass : plMassStatement) (transport : plTransportStatement)
    (box : plBoxStatement) (piLaw : plAffinePiStatement) (glue : plGlueStatement)
    (mapTest : plMapTestStatement) (reg : plRegularStatement)
    (fixed : plFixedEdgeStatement) (recon : plReconstructStatement)
    (boltz : plBoltzmannShiftStatement) (pin : plPinnedConstantStatement)
    (edge : plEdgeSignStatement) (boundary : plBoundaryIdentityStatement)
    (center : plCenteredEnergyStatement) (change : plEnergyChangeStatement)
    (disj : plDisjointStatement) (outside : plOutsideStatement)
    (tree : plTreeTestStatement) (weight : plTreeWeightStatement) :
    PinLikelihoodPackageStatement := by
  intro aux gauss spin torus
  have gram := plGram_of_gaussian gauss
  have profile := plProfile_of_torus torus
  have rows := plRowGram_of_edges profile en sq diagRow off
  have nn := plVarianceNonneg_of_rows rows
  have matchLaw := plMatch_of_gram gram
  have pairLaw := plPairLaw_of_rows matchLaw rules rows pairEv pairGram
  have noiseLaw := plNoiseLaw_of_rows matchLaw rules rows sc noiseEv ff fe
  have scalar := plAffineScalar_of_eval cancel ev
  have pair := plPairMoment_of_axes gram sc st axes orth diag power sep (square scalar)
  have fresh := plFreshMoment_of_tensor pair zip tensor nn
  have ex := plExact_of_fresh fresh pairLaw transfer obs powProd nn shift siteProd unmask
  have bound := plBound_of_exact ex unmask profile nn sc point total half sum root site prod
  have aff := plAffineTest_of_boxes scalar mass box piLaw transport
  have chg := plChanged_of_sections aff glue mapTest mass reg (one ex nn sc) fixed
    siteProd shift st nn sc
  have noise := plNoiseFactor_of_transport noiseLaw chg recon nn sc reg transfer transport
    outside disj
  have inv := plPinnedInvariant_of_energy (plSingleton_of_spin spin) (plFixed_of_spin spin)
    boltz pin edge boundary center change
  have fac := plIntegrableFactor_of_noise noise (plMeasurableG_of_aux aux) inv tree weight
  exact pinLikelihood_of_moments ex bound (plFactor_of_integrable fac)

end Parisi
