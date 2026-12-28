module
public import Parisi.Typical.Statements.Mixture

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts Typical

theorem typicalOnSupport_of_classification (reg : TypicalRegressionLimitStatement)
    (idTests : TypicalIdentifyStatement) : TypicalOnSupportStatement := by
  intro hr hp hw hc p C D Θ hD hΘ x hx
  obtain ⟨hP, hQ, h₁, h₂, ht⟩ := reg hr hp hw p C D Θ hD hΘ x hx
  obtain ⟨he, hgg⟩ := idTests p _ _ hP hQ ht
  obtain ⟨ν, hν⟩ := hc.2.2.1 _ ⟨hQ.1, hQ.2, hgg⟩
  refine ⟨ν, Prod.ext ?_ ?_⟩
  · exact h₁.trans (congrArg (fun P : Law Arr => P.map (enclose C)) (he.trans hν))
  · exact h₂.trans (congrArg (fun P : Law Arr => P.map (enclose C)) hν)

theorem typicalParameter_of_projection : TypicalParameterStatement := by
  intro C
  have hm : Continuous (marginal (c := C.val)) := by
    unfold marginal clamp
    fun_prop
  exact ⟨hm, (ProbabilityMeasure.continuous_map hm).comp continuous_snd⟩

theorem typicalPair_of_enclose (clip : TypicalClipStatement) : TypicalPairStatement := by
  intro hc C
  have h : Continuous (enclosed C) :=
    (ProbabilityMeasure.continuous_map (clip C).2.1).comp hc.2.1
  exact h.prodMk h

theorem typicalRecover_of_marginal (clip : TypicalClipStatement) (param : TypicalParameterStatement)
    (pull : TypicalClampMapStatement) (undo : TypicalUndoEmbedStatement) :
    TypicalRecoverStatement := by
  intro hc C ν
  obtain ⟨_, he, ve, _⟩ := clip C
  change ((rpc ν).map (enclose C)).map marginal = ν
  rw [pull C (rpc ν) he ve (param C).1, (hc.1 ν).1.2.2.2]
  exact undo ν

theorem typicalInverse_of_recover (rep : TypicalOnSupportStatement)
    (recover : TypicalRecoverStatement) : TypicalInverseStatement := by
  intro hr hp hw hc p C D Θ hD hΘ x hx
  obtain ⟨ν, rfl⟩ := rep hr hp hw hc p C D Θ hD hΘ x hx
  rw [recover hc C ν]

theorem typicalMixture_of_transport (top : TypicalTopologyStatement)
    (param : TypicalParameterStatement) (diag : TypicalPairStatement)
    (inv : TypicalInverseStatement) (transport : TypicalTransportStatement) :
    TypicalMixtureStatement := by
  intro hr hp hw hc p C D Θ hD hΘ
  obtain ⟨hb, hcompact, _, hsecond⟩ := top hw C
  exact ⟨Θ.map (parameter C), transport C Θ hb hcompact hsecond (hw.1 UnitQ).1
    (param C).2 (diag hc C) (inv hr hp hw hc p C D Θ hD hΘ)⟩

theorem typicalRegularSubseq_of_strictMono : TypicalRegularSubseqStatement := by
  intro C D k hD hk
  exact ⟨fun n => hD.1 (k n), hD.2.1.comp hk.tendsto_atTop,
    hD.2.2.1.comp hk.tendsto_atTop, hD.2.2.2.comp hk.tendsto_atTop⟩

theorem typical_of_mixture (extract : TypicalExtractStatement)
    (subseq : TypicalRegularSubseqStatement) (mix : TypicalMixtureStatement)
    (hr : RegressionStatement) (hp : ProfileStatement) (hw : WeakLawsStatement)
    (hc : CascadeClassificationStatement) : TypicalStatement := by
  intro p C D hD
  constructor
  · obtain ⟨k, Θ, hk, hΘ⟩ := extract hw p C D
    obtain ⟨Y, hY⟩ := mix hr hp hw hc p C (D ∘ k) Θ (subseq C D k hD hk) hΘ
    refine ⟨k, Y, hk, fun f => ?_⟩
    have h := hΘ f
    rw [hY f] at h
    exact h
  · exact fun Θ hΘ => mix hr hp hw hc p C D Θ hD hΘ

end Parisi
