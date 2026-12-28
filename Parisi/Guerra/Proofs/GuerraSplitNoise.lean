module
public import Parisi.Guerra.Statements.Coordinates
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProductMeasure

namespace Parisi.Guerra.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (iid I).toMeasure = Measure.pi fun _ : I => gaussianReal 0 1 := by
  show Measure.infinitePi (fun _ : I => gaussianReal 0 1) = _
  exact Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

private lemma guerraSplit_eq_sumPiEquivProdPi (V : Type) [Fintype V] [DecidableEq V] :
    (guerraSplit (V := V)) =
      ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ Edge V => ℝ)) := rfl

public theorem GuerraSplitNoise : Parisi.GuerraSplitNoiseStatement := by
  intro V _ _
  rw [iid_toMeasure_eq_pi (Features V), iid_toMeasure_eq_pi V, iid_toMeasure_eq_pi (Edge V),
    guerraSplit_eq_sumPiEquivProdPi V]
  exact measurePreserving_sumPiEquivProdPi (fun _ : V ⊕ Edge V => gaussianReal 0 1)

end Parisi.Guerra.Proofs
