module
public import Parisi.PinRemoval.Statements.Cut

public section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial Cascade PinRemoval

theorem pinRemovalTilt_of_mass (hm : pinRemovalMassStatement) :
    pinRemovalTiltStatement := by
  intro U _ q g hq
  have h := (hm U Unit q (fun u _ => g u) hq (fun _ => 1)).2
  have e : rawMass q (fun u (_ : Unit) => g u) (fun _ => 1) =
      fun u => q u * Real.exp (g u) := by
    funext u
    simp only [rawMass, Local.lin, Fintype.sum_unique, mul_one]
  unfold lawAt at h
  rw [e] at h
  exact h

theorem pinRemovalCutBound_of_tilt (hw : pinRemovalWeightStatement)
    (hb : pinRemovalBaseStatement) (ht : pinRemovalTiltStatement)
    (ha : pinRemovalTestStatement) (he : pinRemovalEnvelopeStatement) :
    pinRemovalCutBoundStatement := by
  intro p d L P B S n F ω
  have h := hb p d L P S ω.1 ω.2.1 (hw d S ω.2.1)
  have ht' : PM (normed (cutMass p P B S ω)) :=
    ht (Pair d L (box S)) (baseMass p P S ω.1 ω.2.1)
      (fun u => gain B ω.2.2 u.2.val u.1) h
  exact ha (Pair d L (box S)) (normed (cutMass p P B S ω)) n (pairTest S n F ω.1)
    (envelope n F ω.1) ht'
    (fun t => (he d L n F ω.1).2 (fun i => (t i).1))

theorem pinRemovalCutMeas_of_weight (hw : pinRemovalWeightMeasStatement)
    (hm : pinRemovalMassMeasStatement) (hv : pinRemovalValueMeasStatement) :
    pinRemovalCutMeasStatement := by
  intro p d L P B S n F hF
  exact hv p d L P B S n F hF (hm p d L P B S (hw d S))

theorem pinRemovalConditional_of_marks (hw : pinRemovalWeightStatement)
    (hb : pinRemovalBaseStatement) (he : pinRemovalEnvelopeStatement)
    (hm : pinRemovalMarksStatement) : pinRemovalConditionalStatement := by
  intro heat p d L P B S n F hd hk hn z w
  obtain ⟨h0, hf⟩ := he d L n F z
  exact hm heat d L (box S) (baseMass p P S z w) n (pairTest S n F z) B
    (envelope n F z) hd hk (hb p d L P S z w (hw d S w)) hn h0
    (fun t => hf (fun i => (t i).1))

theorem pinRemovalTree_of_conditional (hl : pinRemovalLiftStatement)
    (hm : pinRemovalCutMeasStatement) (hb : pinRemovalCutBoundStatement)
    (hc : pinRemovalConditionalStatement) : pinRemovalTreeStatement := by
  intro heat p d L P B S n F hd hk hn hF z
  have meas (A : Finset (Torus d L)) :
      Measurable (fun τ : Tree d L => cutValue p P A S n F (z,τ)) :=
    (hm p d L P A S n F hF).comp (measurable_const.prodMk measurable_id)
  have h := hl (Weights d) (TreeMarks d L)
    (weightLaw (exponent d)).toMeasure (marks d L).toMeasure
    (fun τ => cutValue p P ∅ S n F (z,τ)) (fun τ => cutValue p P B S n F (z,τ))
    (fun _ => envelope n F z) (cost n B) (meas ∅) (meas B) (integrable_const _)
    (fun τ => hb p d L P ∅ S n F (z,τ)) (fun τ => hb p d L P B S n F (z,τ))
    (hc heat p d L P B S n F hd hk hn z)
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

theorem pinRemovalCut_of_tree (hl : pinRemovalLiftStatement)
    (hm : pinRemovalCutMeasStatement) (hb : pinRemovalCutBoundStatement)
    (ht : pinRemovalTreeStatement) : pinRemovalCutStatement := by
  intro heat p d L P B S n F hd hk hn hF _ hi
  let _ : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw markedLaw
    infer_instance
  exact hl (Inputs d L) (Tree d L) (iid (Features (Torus d L))).toMeasure (treeLaw d L)
    (cutValue p P ∅ S n F) (cutValue p P B S n F) (envelope n F) (cost n B)
    (hm p d L P ∅ S n F hF) (hm p d L P B S n F hF) hi
    (hb p d L P ∅ S n F) (hb p d L P B S n F)
    (ht heat p d L P B S n F hd hk hn hF)

end Parisi
