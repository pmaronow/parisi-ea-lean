module
public import Parisi.CascadeSamples.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeSamples

theorem single_of_masses (hw : BranchWeightStatement) (ht : TotalStatement)
    (hs : SlotMassStatement) (hd : DecodeLawStatement) : SingleStatement := by
  intro hp r m hm
  obtain ⟨_, hgood, _, _, he⟩ := hp r m hm
  filter_upwards [hgood, he] with ω hω hsingle
  apply hd r (tree r ω) (weights m ω)
  intro α
  have hpos := (ht r m ω).symm ▸ hω
  rw [hs r _ hpos.1 hpos.2, hw r m, ht r m, hsingle]

theorem conditional_of_single (hs : SingleStatement) (hi : ProductStatement) :
    ConditionalStatement := by
  intro hp r m hm
  filter_upwards [hs hp r m hm] with ω hω
  exact hi r (tree r ω) (weights m ω) hω

theorem sampled_of_conditional (ht : TreeLawStatement) (hc : ConditionalStatement)
    (hmix : MixStatement) (ha : ReadableStatement) (ho : ReadoutStatement) :
    SampledStatement := by
  intro hp hr r b q hv
  have hr' := (hr.1 (Branches r)).1
  have h := hmix r b (ht r b) (hp r _ hv).1 hr' (hc hp r _ hv)
  obtain ⟨hmeas, heq⟩ := ho r (weightLaw (truncateB r b)) q hr' (ha r q)
  refine ⟨(ha r q).comp h.measurable, hmeas, ?_⟩
  change (cascadeReplicaLaw r b).map (leafArray q ∘ decode r) = _
  rw [← Measure.map_map (ha r q) h.measurable, h.map_eq]
  exact heq

end Parisi.CascadeSamples
