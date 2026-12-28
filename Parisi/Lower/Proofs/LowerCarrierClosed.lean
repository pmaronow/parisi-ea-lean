module
public import Parisi.Lower.Statements.Topology
public import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Parisi.Lower.Proofs

open MeasureTheory Filter Topology Set

private theorem carrier_closed_of_filter {C : ℝ} (s : Set (Parisi.Overlaps C)) (hs : IsClosed s)
    (P : Parisi.Law (Parisi.Overlaps C)) (F : Filter (Parisi.Law (Parisi.Overlaps C))) [F.NeBot]
    (hFs : F ≤ 𝓟 {Q : Parisi.Law (Parisi.Overlaps C) | ∀ᵐ R ∂Q.toMeasure, R ∈ s})
    (hFP : F ≤ 𝓝 P) : ∀ᵐ R ∂P.toMeasure, R ∈ s := by
  have hS : {Q : Parisi.Law (Parisi.Overlaps C) | ∀ᵐ R ∂Q.toMeasure, R ∈ s} ∈ F :=
    Filter.le_principal_iff.1 hFs
  have hev : (fun Q : Parisi.Law (Parisi.Overlaps C) => Q.toMeasure sᶜ) =ᶠ[F]
      fun _ => (0 : ENNReal) := by
    filter_upwards [hS] with Q hQ
    exact ae_iff.1 hQ
  have key : P.toMeasure sᶜ ≤
      F.liminf (fun Q : Parisi.Law (Parisi.Overlaps C) => Q.toMeasure sᶜ) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id.mono_right hFP)
      hs.isOpen_compl
  rw [Filter.liminf_congr hev, Filter.liminf_const] at key
  exact ae_iff.2 (le_antisymm key zero_le)

public theorem LowerCarrierClosed : Parisi.LowerCarrierClosedStatement := by
  unfold Parisi.LowerCarrierClosedStatement
  intro C s hs
  rw [isClosed_iff_forall_filter]
  intro P F hF hFs hFP
  exact carrier_closed_of_filter s hs P F hFs hFP

end Parisi.Lower.Proofs
