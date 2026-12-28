module
public import Parisi.Lower.Statements.Topology
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade Contracts

theorem lowerLocus_of_closed (arrays : LowerGramClosedStatement)
    (carrier : LowerCarrierClosedStatement) (invariant : LowerInvariantClosedStatement) :
    LowerLocusStatement := by
  intro C
  exact (carrier C _ (arrays C)).inter (invariant C)

theorem lowerCavityExtension_of_locus (evaluation : CavityEvaluationStatement)
    (locus : LowerLocusStatement) (extendTest : LowerExtendTestStatement) :
    LowerCavityExtensionStatement := by
  intro p C h
  exact extendTest C _ (locus C) ((evaluation.1 p C.val C.property).1 h)

theorem lowerEnclosedGram_of_inclusion (classification : CascadeClassificationStatement)
    (arrays : LowerGramClosedStatement) (inc : LowerInclusionStatement)
    (image : LowerGramImageStatement) (invImage : LowerInvariantImageStatement) :
    LowerEnclosedGramStatement := by
  intro C ν
  have hP : GramLaw (rpc ν) := (classification.1 ν).1.1
  have hm : Measurable (enclose C) := (inc C).1.continuous.measurable
  exact ⟨hP, image C _ hm (inc C).2 (arrays C) hP.1, invImage C _ hm hP.2⟩

end Parisi
