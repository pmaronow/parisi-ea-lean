module
public import Parisi.CascadeSamples.Statements.Forest

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeSamples

theorem grow_of_layers (hi : LocationsStatement) (hd : DivideStatement)
    (hl : LayerStatement) : GrowStatement := by
  intro r
  induction r with
  | zero =>
    intro b
    change MeasurePreserving (fun _ : Flat 0 => PUnit.unit) (flatLaw 0 b)
      (Measure.dirac PUnit.unit)
    exact ⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | succ r ih =>
    intro b
    exact (hl r b (grow r) (ih (shiftB b))).comp (hd r (hi r) b)

theorem treeLaw_of_flat (hf : FlattenStatement) (hg : GrowStatement) : TreeLawStatement :=
  fun r b => (hg r b).comp (hf r b)

theorem branchWeight_of_step (hs : BranchStepStatement) : BranchWeightStatement := by
  intro r
  induction r with
  | zero =>
    intro m ω α
    simp [labeledLeafWeight, leafMass]
  | succ r ih =>
    intro m ω α
    rw [hs r m ω α]
    change jump (ω 0 Fin.elim0) (α 0) *
      labeledLeafWeight r (tree r (below ω (Nat.pair (α 0).unpair.1 (α 0).unpair.2)))
        (label r (Fin.tail α)) = _
    rw [Nat.pair_unpair, ih (Fin.tail m)]

theorem total_of_branchWeight (hw : BranchWeightStatement) : TotalStatement := by
  intro r m ω
  rw [labeledLeafMass_univ, rawTreeTotal_labeled_eq, ← (label r).tsum_eq]
  exact tsum_congr (hw r m ω)

end Parisi.CascadeSamples
