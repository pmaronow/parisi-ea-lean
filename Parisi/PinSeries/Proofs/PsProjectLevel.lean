module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory ProbabilityTheory

private lemma restrict_curry_measurePreserving {I T : Type} (S : Finset I) :
    MeasurePreserving
      (fun z : I → T → ℝ => fun a : ↥S × T => z a.1.val a.2)
      (Measure.infinitePi fun _ : I => Measure.infinitePi fun _ : T => gaussianReal 0 1)
      (Measure.infinitePi fun _ : ↥S × T => gaussianReal 0 1) := by
  have hres : (Measure.infinitePi fun _ : I => Measure.infinitePi fun _ : T => gaussianReal 0 1).map
      S.restrict =
        Measure.pi (fun _ : ↥S => Measure.infinitePi fun _ : T => gaussianReal 0 1) :=
    Measure.infinitePi_map_restrict _
  have hfin :
      Measure.pi (fun _ : ↥S => Measure.infinitePi fun _ : T => gaussianReal 0 1) =
        Measure.infinitePi fun _ : ↥S => Measure.infinitePi fun _ : T => gaussianReal 0 1 :=
    (Measure.infinitePi_eq_pi (μ := fun _ : ↥S => Measure.infinitePi fun _ : T =>
      gaussianReal 0 1)).symm
  have h1 : MeasurePreserving (fun z : I → T → ℝ => fun s : ↥S => z s.val)
      (Measure.infinitePi fun _ : I => Measure.infinitePi fun _ : T => gaussianReal 0 1)
      (Measure.infinitePi fun _ : ↥S => Measure.infinitePi fun _ : T => gaussianReal 0 1) :=
    ⟨by fun_prop, hres.trans hfin⟩
  have h2 : MeasurePreserving (MeasurableEquiv.curry ↥S T ℝ).symm
      (Measure.infinitePi fun _ : ↥S => Measure.infinitePi fun _ : T => gaussianReal 0 1)
      (Measure.infinitePi fun _ : ↥S × T => gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.curry ↥S T ℝ).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun _ _ => gaussianReal 0 1)⟩
  exact h2.comp h1

public theorem PsProjectLevel : Parisi.PsProjectLevelStatement := by
  intro d L r j
  exact restrict_curry_measurePreserving (T := Parisi.Torus d L) (psPrefixes d r j)

end Parisi.PinSeries.Proofs
