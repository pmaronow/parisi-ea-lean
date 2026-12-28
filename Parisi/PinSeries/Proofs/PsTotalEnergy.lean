module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory Filter Set Topology
open scoped Classical
open Parisi
open Spatial Contracts Cascade

private theorem psEnergy_psMask_split {d : Dim} {L : Side} {r : ℕ} (p : Parameters)
    (K : Mat d L) (i : System) (B : Finset (Torus d L)) (h : PsSpin d L × PsLeaf d r) :
    psEnergy (psMask r B) (psRows p K i r h) =
      (∑ j : Features (Torus d L), if psTouch B j then psPhysical p K h.1 j ^ 2 else 0) +
      (∑ a : PsIndex d L r, if a.2.2 ∈ B then psMarkRow i h a ^ 2 else 0) := by
  unfold psEnergy psMask
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [psRows, Sum.elim_inl, Sum.elim_inr]
  congr
  funext a
  congr

private theorem card_mul_add_one (p : Parameters) (n : ℕ) :
    (n : ℝ) * (p.t + p.γ + 1) = (n : ℝ) * (p.t + p.γ) + (n : ℝ) := by
  ring

public theorem PsTotalEnergy : Parisi.PsTotalEnergyStatement := by
  intro p d L r K i B h h1 h2
  rw [psEnergy_psMask_split, card_mul_add_one]
  exact add_le_add h1 h2

end Parisi.PinSeries.Proofs
