module
public import Parisi.PinCoefficients.Statements.Translate

public section
open Parisi.Spatial
namespace Parisi

theorem PCGridShiftLaw_of_steps
    (hScalar : PCGridScalarStatement) (hTensor : PCGridTensorStatement)
    (hAmbient : PCGridAmbientStatement) : PCGridShiftLawStatement := by
  intro d L a
  exact hAmbient d L a (hTensor d L a (fun c => hScalar (a c)))

theorem PCGridTranslate_of_steps
    (hScalar : PCGridScalarStatement) (hTensor : PCGridTensorStatement)
    (hAmbient : PCGridAmbientStatement) (hChange : PCGridChangeVariablesStatement) :
    PCGridTranslateStatement := by
  intro d L a
  obtain ⟨hm, hr, he⟩ := PCGridShiftLaw_of_steps hScalar hTensor hAmbient d L a
  exact hChange (Env d L) (ambient d L) (PC.move a) (fun e => PC.density a e.1)
    hm hr (fun _ => (Real.exp_pos _).le) he

end Parisi
