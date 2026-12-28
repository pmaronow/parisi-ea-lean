module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

private lemma physical_sum_eq (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (K : Parisi.Spatial.Mat d L) (ω : Parisi.Spatial.Env d L) (σ : Parisi.PsSpin d L) :
    (∑ j : Parisi.Features (Parisi.Torus d L), Parisi.psPhysical p K σ j * ω.1 j) =
      Parisi.profileEnergy p K ω.1 σ := by
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy Parisi.psPhysical
  apply Finset.sum_congr rfl
  intro j _
  ring

public theorem PsRowDot : Parisi.PsRowDotStatement := by
  unfold Parisi.PsRowDotStatement
  intro hMark p d L r K i ω σ α
  unfold Parisi.PsMarkDotStatement at hMark
  have hm := hMark d L r i ω σ α
  rw [← hm]
  unfold Parisi.Local.lin
  rw [Fintype.sum_sum_type]
  simp only [Parisi.psRows, Parisi.psDraw, Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact physical_sum_eq p d L K ω σ

end Parisi.PinSeries.Proofs
