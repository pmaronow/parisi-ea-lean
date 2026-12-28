module
public import Parisi.ProfileLimit.Statements.Arrays

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

public theorem plimPairPoint : Parisi.plimPairPointStatement := by
  intro p C Y hY f
  have hae : (fun ν : Parisi.OrderLaw =>
      f (Parisi.Local.enclosed C ν, Parisi.Local.enclosed C ν)) =ᵐ[Y.toMeasure]
      (fun _ : Parisi.OrderLaw =>
        f (Parisi.Local.enclosed C (Parisi.parisiMeasure p),
          Parisi.Local.enclosed C (Parisi.parisiMeasure p))) := by
    filter_upwards [hY] with ν hν
    rw [hν]
  have hI : (∫ ν, f (Parisi.Local.enclosed C ν, Parisi.Local.enclosed C ν) ∂Y.toMeasure) =
      ∫ _ : Parisi.OrderLaw,
        f (Parisi.Local.enclosed C (Parisi.parisiMeasure p),
          Parisi.Local.enclosed C (Parisi.parisiMeasure p)) ∂Y.toMeasure :=
    integral_congr_ae hae
  refine ⟨(integrable_const _).congr hae.symm, ?_⟩
  rw [hI, integral_const]
  simp

end Parisi.ProfileLimit.Proofs
