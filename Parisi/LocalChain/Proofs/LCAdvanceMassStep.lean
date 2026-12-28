module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem lcAdvance_mass_eq (hW : Parisi.LCFormWeightedSumsStatement)
    (hPull : Parisi.LCFormPullStatement) {d : Dim} {L : Side} (s b : Torus d L)
    (W : ℕ) (G : Torus d L → Form d L) :
    (lcAdvance s b W G).mass = ∑ t, |convolve s true 0 t| * (G (b - t)).mass := by
  unfold Parisi.LCFormWeightedSumsStatement at hW
  unfold Parisi.LCFormPullStatement at hPull
  unfold lcAdvance
  rw [(hW (d := d) (L := L) W (convolve s true 0) (fun t => lcShift t (G (b - t)))).1]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [lcShift]
  rw [(hPull (d := d) (L := L) (G (b - t)) (fun x => t + x)).1]

private theorem lcAdvance_mass_le_sum (hW : Parisi.LCFormWeightedSumsStatement)
    (hPull : Parisi.LCFormPullStatement) {d : Dim} {L : Side} (s b : Torus d L)
    (W j : ℕ) (G : Torus d L → Form d L) (hG : ∀ t, (G t).mass ≤ lcCap j t) :
    (lcAdvance s b W G).mass ≤ ∑ t, |convolve s true 0 t| * lcCap j (b - t) := by
  rw [lcAdvance_mass_eq hW hPull s b W G]
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hG (b - t)) (abs_nonneg _)

private theorem LCAdvanceMassStep_proof : Parisi.LCAdvanceMassStepStatement := by
  intro hW hPull hNR hFirst hNext d L s b W j G hG
  unfold Parisi.LCNormRangeStatement at hNR
  unfold Parisi.LCCapFirstStatement at hFirst
  unfold Parisi.LCCapNextStatement at hNext
  refine (lcAdvance_mass_le_sum hW hPull s b W j G hG).trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hFirst (d := d) (L := L) (convolve s true 0) b ((hNR (d := d) (L := L) s).2 b).1
  · exact hNext (d := d) (L := L) (convolve s true 0) b j hj (hNR (d := d) (L := L) s).1

public theorem LCAdvanceMassStep : Parisi.LCAdvanceMassStepStatement :=
  LCAdvanceMassStep_proof

end Parisi.LocalChain.Proofs

public theorem Parisi.LCAdvanceMassStep : Parisi.LCAdvanceMassStepStatement :=
  Parisi.LocalChain.Proofs.LCAdvanceMassStep
