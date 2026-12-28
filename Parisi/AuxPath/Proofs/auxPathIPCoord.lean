module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory
open OAI.IsingPerceptron
open Parisi.AuxPath.IP
open Parisi.Spatial

private lemma measurable_decode_leaf (n : ℕ) : Measurable (decode n) :=
  measurable_of_countable _

private lemma measurable_treeZ_leaf (d : Dim) (L : Side) (τ : Tree d L) :
    Measurable (treeZ τ) :=
  measurable_of_countable _

private lemma measurable_coordK_leaf (d : Dim) (L : Side) :
    Measurable (coordK (d := d) (L := L)) :=
  (measurable_labeledLeafLaw (depth d)).comp measurable_fst

private lemma measurable_coordZ_at (d : Dim) (L : Side) (v : LabeledLeaf (depth d)) :
    Measurable (fun x : Coord d L => coordZ x v) := by
  refine Measurable.of_eval (fun i => ?_)
  exact (measurable_pi_apply (edgeAt (depth d) v i)).comp measurable_snd

private lemma measurable_coordZ_leaf (d : Dim) (L : Side) :
    Measurable (Function.uncurry (coordZ (d := d) (L := L))) := by
  refine measurable_from_prod_countable_left (fun v => ?_)
  exact measurable_coordZ_at d L v

private lemma coordLaw_isProb (d : Dim) (L : Side) : IsProbabilityMeasure (coordLaw d L) := by
  unfold coordLaw
  infer_instance

private lemma treeK_readTree (d : Dim) (L : Side) (p : Coord d L) :
    treeK (readTree p) = (labeledLeafLaw (depth d) p.1).map (decode (depth d)) :=
  rfl

private lemma treeZ_readTree_decode (hEdge : auxPathIPEdgeStatement) (d : Dim) (L : Side)
    (p : Coord d L) (v : LabeledLeaf (depth d)) :
    treeZ (readTree p) (decode (depth d) v) = coordZ p v := by
  funext i
  show p.2 (vertex (depth d) i (Cascade.child (decode (depth d) v) i)) = p.2 (edgeAt (depth d) v i)
  rw [hEdge (depth d) v i]

private lemma matched_coord (hEdge : auxPathIPEdgeStatement) (d : Dim) (L : Side)
    (hMP : MeasurePreserving (readTree (d := d) (L := L)) (coordLaw d L) (treeLaw d L)) :
    matched (coordLaw d L) coordK coordZ := by
  refine ⟨coordLaw_isProb d L, fun p => labeledLeafLaw_probability (depth d) p.1,
    measurable_coordK_leaf d L, measurable_coordZ_leaf d L,
    Coord d L, inferInstance, coordLaw d L, readTree, id, hMP,
    MeasurePreserving.id _, ?_⟩
  refine ae_of_all _ (fun w => ?_)
  show (treeK (readTree w)).map (treeZ (readTree w)) = (labeledLeafLaw (depth d) w.1).map (coordZ w)
  rw [treeK_readTree, Measure.map_map (measurable_treeZ_leaf d L (readTree w))
    (measurable_decode_leaf (depth d))]
  congr 1
  funext v
  exact treeZ_readTree_decode hEdge d L w v

public theorem auxPathIPCoord : Parisi.auxPathIPCoordStatement := by
  unfold Parisi.auxPathIPCoordStatement
  intro hEdge d L hMP
  exact matched_coord hEdge d L hMP

end Parisi.AuxPath.Proofs
