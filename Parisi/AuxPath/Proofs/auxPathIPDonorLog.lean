module
public import Parisi.AuxPath.Statements.IPLog

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi.AuxPath.IP
open Parisi.Spatial

public theorem auxPathIPDonorLog : Parisi.auxPathIPDonorLogStatement := by
  intro d L H s hb hμ hmp
  have hlog := OAI.IsingPerceptron.cascadeCoordinate_log_integral (depth d) (ipExponent d) hb
    (fun _ => energyLaw d L s) (spinRef d L).toMeasure (fun _ _ => hμ) (fixed H 0)
  refine ⟨?_, ?_⟩
  · exact hmp.integrable_comp_of_integrable hlog.1
  · have hF := hlog.1.aestronglyMeasurable
    rw [recValue]
    simp only [Nat.sub_self, Nat.zero_add]
    exact (OAI.IsingPerceptron.integral_comp_preserving_ae hmp hF).trans hlog.2

end Parisi.AuxPath.Proofs
