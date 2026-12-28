module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma measurable_move_scaleAt {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) (y : B → ℝ) :
    Measurable (fun e : Parisi.Spatial.Env d L => Parisi.PC.move (Parisi.PC.scaleAt p B y) e) := by
  unfold Parisi.PC.move
  exact Measurable.prodMk (measurable_fst.add measurable_const) measurable_snd

public theorem PCShiftMeas : Parisi.PCShiftMeasStatement := by
  intro hBasic p d L B F W hW i y
  obtain ⟨_, _, hlik, _, hSys⟩ := hBasic p d L B
  obtain ⟨_, hval, _⟩ := hSys i F
  unfold Parisi.PC.shifted
  exact ((hlik.comp measurable_fst).mul (hW.comp measurable_fst)).mul
    (hval.comp (measurable_move_scaleAt p B y))

end Parisi.PinCoefficients.Proofs
