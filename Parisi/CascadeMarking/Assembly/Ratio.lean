module
public import Parisi.CascadeMarking.Statements.Ratio

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeMarking

theorem leafKernel_of_transport : LeafKernelStatement := by
  intro r T _ _ b P h p ht hg hd
  have he : MeasurePreserving (labeledNoiseLeaf T r (markedTree P p))
      (labeledLeafLaw r (P.tree p.1)) (noiseLeafKernel T r (joined P p)) :=
    ⟨measurable_of_countable _, labeledLeafLaw_noiseMap T r (P.tree p.1)
      (markForestOfCoords T r (coords r p.2)) hg hd⟩
  exact he.comp (h p.1 ht.1 ht.2)

theorem ratio_of_factor (factor : FactorStatement) (kernel : LeafKernelStatement)
    (mean : KernelMeanStatement) (terminal : TerminalStatement) : RatioStatement := by
  intro r T _ _ b μ X hb ready s P hw hj ht hs
  have ha := hj.quasiMeasurePreserving.ae (factor r T b μ X hb ready s)
  have ho : ∀ᵐ p ∂source r b μ, 0 < totalMass (cut r b) p.1 ∧ totalMass (cut r b) p.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae ht
  filter_upwards [ha, ho, hs] with p hp hω hh
  exact hp.2.2.trans (mean r T b μ X ready s P p hh
    (kernel r T b P hw p hω hp.1 hp.2.1) (fun α => terminal r T b μ X ready P p α s))

end Parisi.CascadeMarking
