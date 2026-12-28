module
public import Parisi.GramUniqueness.Statements.Transfer

public section
open MeasureTheory OAI.IsingPerceptron

namespace Parisi.GramUniqueness

theorem measurable_realArray : RealArrayMeasurableStatement := by
  unfold RealArrayMeasurableStatement realArray
  fun_prop

theorem realPair : RealPairStatement := by
  intro P Q hp
  have hm : Measurable (fun R : Arr => R 0 1) := by fun_prop
  have hu : Measurable (fun x : Signed => x.val) := measurable_subtype_coe
  have h := congrArg ProbabilityMeasure.toMeasure hp
  change P.toMeasure.map ((fun x : Signed => x.val) ∘ (fun R : Arr => R 0 1)) =
    Q.toMeasure.map ((fun x : Signed => x.val) ∘ (fun R : Arr => R 0 1))
  rw [← Measure.map_map hu hm, ← Measure.map_map hu hm]
  exact congrArg (fun μ : Measure Signed => μ.map (fun x => x.val)) h

theorem symmetryDiagonal : SymmetryDiagonalStatement := by
  intro P h
  exact ⟨h.1.1.mono fun _ hR i j => congrArg Subtype.val (hR.1 i j), h.2.1⟩

theorem signedReturn_of_clipBlock (clip : ClipBlockStatement) : SignedReturnStatement := by
  intro P Q n h
  have hc := (clip measurable_realArray n).2
  rw [← hc P, ← hc Q, h]

theorem twoBlock_of_signedReturn (back : SignedReturnStatement) : TwoBlockStatement := by
  intro P Q hP hQ hp
  have h := realPair P Q hp
  refine ⟨h, back P Q 2 ?_⟩
  obtain ⟨sP, dP⟩ := symmetryDiagonal P hP
  obtain ⟨sQ, dQ⟩ := symmetryDiagonal Q hQ
  rw [blockLaw_two_eq_pair_map (B := realArray) measurable_realArray sP dP,
    blockLaw_two_eq_pair_map (B := realArray) measurable_realArray sQ dQ, h]

end Parisi.GramUniqueness
