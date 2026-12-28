module
public import Parisi.AuxKernel.Statements.Labels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

open OAI.IsingPerceptron

theorem akCloud : AKCloudStatement := by
  intro b
  rfl

theorem akPackLaw_of_split (hc : AKCloudStatement) (hs : AKForestSplitStatement)
    (hp : AKPackStepStatement) : AKPackLawStatement := by
  intro r
  induction r with
  | zero =>
    intro m b _
    refine ⟨measurable_const, ?_⟩
    change (forestLaw m).toMeasure.map (fun _ => (PUnit.unit : PUnit)) =
      Measure.dirac PUnit.unit
    simp
  | succ r ih =>
    intro m b hm
    apply hp r m b _ (hs r m)
    · exact ih (Fin.tail m) (fun k => b (k+1)) (fun i => hm i.succ)
    · rw [hm 0]
      exact hc (b 0)

theorem akPackMass_of_step (hs : AKMassStepStatement) : AKPackMassStatement := by
  intro r
  induction r with
  | zero =>
    intro m ω α
    simp [leafMass, labeledLeafWeight]
  | succ r ih =>
    intro m ω α
    rw [hs, ih]
    rfl

theorem akWeightsMap_of_pack (hw : PoissonWeightsStatement) (ht : AKTagStatement)
    (hm : AKPackMassStatement) (hp : AKTagWeightStatement) : AKWeightsMapStatement := by
  intro r m hv
  have h := hw r m hv
  filter_upwards [h.2.1, h.2.2.2.2] with ω hω hα
  exact hp r m ω (ht r) (hm r m ω) hω.1 hω.2 hα

theorem akVertices_of_split (hs : AKChildSplitStatement) : AKVertexStatement := by
  intro r
  induction r with
  | zero =>
    let e : AKChildIndex 0 ≃ PEmpty := Equiv.equivOfIsEmpty _ _
    exact ⟨e, fun _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf⟩ := hs r
    let g := Equiv.prodCongr (Equiv.refl ℕ)
      (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.optionCongr e))
    refine ⟨f.trans g, ?_⟩
    intro α i
    cases i using Fin.cases with
    | zero =>
      rw [Equiv.trans_apply, (hf α).1, akTag, edgeAt, nodeAt_zero]
      rfl
    | succ j =>
      rw [Equiv.trans_apply, (hf α).2 j, akTag, edgeAt, nodeAt_succ, ← he]
      rfl

end Parisi
