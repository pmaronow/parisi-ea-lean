module
public import Parisi.GramUniqueness.Statements.Transfer
public import Mathlib.Topology.Order.ProjIcc

namespace Parisi.GramUniqueness.Proofs

open MeasureTheory

private lemma clip_comp_block (n : ℕ) :
    Parisi.GramUniqueness.clipBlock n ∘
        OAI.IsingPerceptron.arrayBlock Parisi.GramUniqueness.realArray n =
      Parisi.block n := by
  funext R i j
  show Parisi.signed ((R i.val j.val : Parisi.Signed) : ℝ) = R i.val j.val
  unfold Parisi.signed
  rw [Set.projIcc_of_mem _ (R i.val j.val).property]

private lemma measurable_clipBlock (n : ℕ) :
    Measurable (Parisi.GramUniqueness.clipBlock n) := by
  unfold Parisi.GramUniqueness.clipBlock
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact continuous_projIcc.measurable.comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i))

public theorem ClipBlock : Parisi.GramUniqueness.ClipBlockStatement := by
  unfold Parisi.GramUniqueness.ClipBlockStatement
  intro hm n
  refine ⟨measurable_clipBlock n, fun P => ?_⟩
  unfold OAI.IsingPerceptron.blockLaw
  rw [Measure.map_map (measurable_clipBlock n)
      (OAI.IsingPerceptron.measurable_arrayBlock hm n),
    clip_comp_block n]

end Parisi.GramUniqueness.Proofs
