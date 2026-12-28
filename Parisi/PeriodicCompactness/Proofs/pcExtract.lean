module
public import Parisi.PeriodicCompactness.Statements.Limits

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory Filter Topology

private theorem pcExtract_shift_strictMono {j : ℕ → ℕ} (hj : StrictMono j) :
    StrictMono (fun m => j (m + 1) - 1) := by
  intro a b hab
  have h1 : j (a + 1) < j (b + 1) := hj (by omega)
  have h2 : j 0 < j (a + 1) := hj (Nat.succ_pos a)
  show j (a + 1) - 1 < j (b + 1) - 1
  omega

private theorem pcExtract_index_eq {j : ℕ → ℕ} (hj : StrictMono j) (m : ℕ) :
    j (m + 1) - 1 + 1 = j (m + 1) := by
  have h2 : j 0 < j (m + 1) := hj (Nat.succ_pos m)
  omega

public theorem pcExtract : Parisi.pcExtractStatement := by
  intro p d hTight
  obtain ⟨j, L, hj, hconv⟩ :=
    SpinGlass.periodicSubsequenceOfTightness (d := d.val) (Ks := Parisi.pcB d)
      (t := p.t) (γ := p.γ) hTight
  refine ⟨fun m => j (m + 1) - 1, L, pcExtract_shift_strictMono hj, ?_⟩
  unfold Parisi.pcConverges
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro f
  have h := (hconv f).comp (tendsto_add_atTop_nat 1)
  refine Tendsto.congr (fun m => ?_) h
  have e := pcExtract_index_eq hj m
  dsimp only [Function.comp_apply]
  rw [e]
  rfl

end Parisi.PeriodicCompactness.Proofs
