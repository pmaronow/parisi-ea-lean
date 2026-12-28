module
public import Parisi.PinRemoval.Statements.Limit

public section
open MeasureTheory Filter Topology
open scoped Classical
namespace Parisi
open Spatial PinRemoval

theorem pinRemovalSpinSum_of_pairs (hp : pinRemovalPairSumStatement)
    (hm : pinRemovalMarginalStatement) : pinRemovalSpinSumStatement := by
  intro p d L P B n F ω S
  exact (hp _ _ (normed (cutMass p P B S ω)) n (fun t => F ω.1 (fill n t))).trans
    (congrArg (fun r => testSum r (fun t => F ω.1 (fill n t))) (hm _ _ (cutMass p P B S ω)))

theorem pinRemovalSeries_of_box (hb : pinRemovalBoxStatement)
    (hf : pinRemovalFallbackStatement) : pinRemovalSeriesStatement := by
  intro d w g hg
  refine hf d w g _ ?_ (hb d w g hg)
  simpa only [retained, mul_one, integral_const, probReal_univ, one_smul] using
    hb d w (fun _ => 1) (integrable_const _)

theorem pinRemovalRealized_of_atoms (ha : pinRemovalAtomsStatement)
    (hf : pinRemovalFirstStatement) (hp : pinRemovalPiStatement) :
    pinRemovalRealizedStatement := by
  intro spin rep p d L P B n F hF ω
  let H := (auxSpin p (torusK d L) (amp d L .auxiliary B)).hamiltonian ω
  let G := pinned (boltzmann H) P
  have hs := spin.1 (Torus d L) H
  obtain ⟨hz, hg⟩ := ha _ H P hs.1 hs.2.2.1 (hs.2.2.2.2 P).1
  have hmap := (rep.1 _).2 G n (fun i => i.val) Fin.val_injective
  have h := (hf d L G n (F ω.1) (hF ω.1) hmap).2.trans
    (hp _ G n (fun t => F ω.1 (fill n t))).2
  refine ⟨hz, h.trans ?_⟩
  exact congrArg (fun r => testSum r (fun t => F ω.1 (fill n t))) hg

theorem pinRemovalPointwise_of_series (hs : pinRemovalSeriesStatement)
    (hn : pinRemovalNumeratorStatement) (hr : pinRemovalRatioStatement)
    (hp : pinRemovalSpinSumStatement) (hv : pinRemovalRealizedStatement) :
    pinRemovalPointwiseStatement := by
  intro spin rep p d L P B n F hF ω ht
  obtain ⟨hz, he⟩ := hv spin rep p d L P B n F hF ω
  rw [he]
  simp_rw [hp p d L P B n F ω]
  refine hr (Leaves d) (Spin (Torus d L)) (fun S => marginal (cutMass p P B S ω))
    (fullMass p P B ω) ?_ hz n (fun t => F ω.1 (fill n t))
  intro σ
  exact hn p d L P B ω σ (ht σ).2 (hs d ω.2.1 _ (ht σ).1)

theorem pinRemovalLimit_of_pointwise (hm : pinRemovalCutMeasStatement)
    (hb : pinRemovalCutBoundStatement) (hp : pinRemovalPointwiseStatement)
    (hd : pinRemovalDctStatement) : pinRemovalLimitStatement := by
  intro spin rep p d L P B n F haux hF hfirst hint
  let _ : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Cascade.markedLaw
    infer_instance
  have ht : ∀ᵐ τ ∂treeLaw d L, validTree B τ := haux.2.2.2.2.1 (amp d L .auxiliary B)
  have henv : ∀ᵐ ω ∂ambient d L, validTree B ω.2 :=
    Measure.quasiMeasurePreserving_snd.ae ht
  refine hd (Leaves d) (Env d L) (ambient d L) (fun S => cutValue p P B S n F)
    (finalValue p P B F) (fun ω => envelope n F ω.1) (fun S => hm p d L P B S n F hF)
    (hint.comp_fst (treeLaw d L)) (fun S => hb p d L P B S n F) ?_
  exact henv.mono fun ω h => hp spin rep p d L P B n F hfirst ω h

theorem pinRemovalUniform_of_limit (hc : pinRemovalCutStatement)
    (hl : pinRemovalLimitStatement) : pinRemovalUniformStatement := by
  intro heat spin rep p d L P B n F haux hn hF hfirst _ hi
  have lim (A : Finset (Torus d L)) := (hl spin rep p d L P A n F haux hF hfirst hi).2
  exact le_of_tendsto' ((lim ∅).sub (lim B)).abs fun S =>
    hc heat p d L P B S n F haux.2.1 haux.2.2.2.1 hn hF hi

end Parisi
