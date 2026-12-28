module
public import Parisi.PinCoefficients.Statements.Selector

public section
namespace Parisi
open PC

theorem PCSelector_of_steps (one : PCOneDiffStatement) (tensor : PCTensorStatement)
    (boxData : PCBoxStatement) (mass : PCMassStatement) (action : PCActionStatement) :
    PCSelectorStatement := by
  intro ι inst α
  exact ⟨mass ι α, action one tensor boxData ι α⟩

theorem PCDifferenceBound_of_selector (sel : PCSelectorStatement) (boxData : PCBoxStatement)
    (isolate : PCIsolateStatement) (bound : PCDiffNormStatement) (divisor : PCDivisorStatement) :
    PCDifferenceBoundStatement := by
  intro ι inst p d α b u v E q hq he
  let f := fun y => poly p d q u y - poly p d q v y
  have mass : PCMassStatement := fun J _ a => (sel J a).1
  have h := bound mass ι α f E (fun ν hν =>
    he _ ((boxData ι α b hq).2.1 ν hν))
  unfold f at h
  rw [isolate sel boxData ι p d α u v] at h
  exact (divisor ι p d α (u α - v α)).trans h

theorem PCDifferenceBound_of_steps (one : PCOneDiffStatement) (tensor : PCTensorStatement)
    (boxData : PCBoxStatement) (mass : PCMassStatement) (action : PCActionStatement)
    (isolate : PCIsolateStatement) (bound : PCDiffNormStatement) (divisor : PCDivisorStatement) :
    PCDifferenceBoundStatement :=
  PCDifferenceBound_of_selector (PCSelector_of_steps one tensor boxData mass action)
    boxData isolate bound divisor

end Parisi
