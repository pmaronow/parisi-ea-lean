module
public import Parisi.CascadeSamples.Assembly.Forest
public import Parisi.CascadeSamples.Assembly.Sampling
public import Parisi.CascadeSamples.Assembly.Array
public import Parisi.CascadeSamples.Assembly.Marginal
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade
namespace Parisi.CascadeSamples

theorem package_of_samples (he : ExponentsStatement) (hs : SampledStatement)
    (hg : GeometryStatement) (hi : IdentityStatement) (hm : MarginalStatement) :
    Contracts.CascadeSamplesPackageStatement := by
  intro hp ha hr ν r q hq
  have hv := ha.2.2 ν r q hq
  let b := extendB (levels ν q)
  obtain ⟨htr, hb⟩ := he r _ hv
  have hv' : ValidLevels (truncateB r b) := htr.symm ▸ hv
  obtain ⟨hmeas, _, heq⟩ := hs hp hr r b q hv'
  rw [show truncateB r b = levels ν q from htr] at heq
  obtain ⟨hgram, hdiag⟩ := hg r b q hq.1 hmeas
  exact ⟨drawLaw r b q, heq, hgram, hdiag, hi r b q hb hmeas, hm ν r q hq hb hmeas⟩

theorem package_of_leaves
    (hf : FlattenStatement) (hloc : LocationsStatement) (hd : DivideStatement)
    (hl : LayerStatement) (hstep : BranchStepStatement)
    (hslot : SlotMassStatement) (hdec : DecodeLawStatement) (hprod : ProductStatement)
    (hmix : MixStatement) (hread : ReadableStatement) (hout : ReadoutStatement)
    (hexp : ExponentsStatement) (hpre : PrefixStatement) (hdepth : DepthStatement)
    (hgram : PatchGramStatement) (htrans : GramTransferStatement) (hsupp : SupportedStatement)
    (hexch : ExchangeStatement) (herase : EraseStatement) (hres : ResidualStatement)
    (heval : EvaluationStatement) (hgrid : GridValueStatement) (htail : TailIntegralStatement)
    (hpair : PairTestStatement) (hlaw : SignedLawStatement) :
    Contracts.CascadeSamplesPackageStatement := by
  have ht := treeLaw_of_flat hf (grow_of_layers hloc hd hl)
  have hw := branchWeight_of_step hstep
  have hs := single_of_masses hw (total_of_branchWeight hw) hslot hdec
  have hsample := sampled_of_conditional ht (conditional_of_single hs hprod) hmix hread hout
  have hp := patch_of_prefix hpre hdepth
  have hg := geometry_of_patch hp hgram htrans hsupp hexch
  have hi := identity_of_residual hp hres herase heval
  have hm := marginal_of_tests (atomicTest_of_steps hgrid htail) hp hpair heval hlaw
  exact package_of_samples hexp hsample hg hi hm

end Parisi.CascadeSamples
