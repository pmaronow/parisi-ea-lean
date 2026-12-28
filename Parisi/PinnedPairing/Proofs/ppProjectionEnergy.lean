module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi Spatial

private lemma shift_sizeSq_eq {d : Dim} {L : Side} (v : Vec d L) (b : Torus d L) :
    sizeSq (fun x => v (x + b)) = sizeSq v := by
  unfold sizeSq
  exact Equiv.sum_comp (Equiv.addRight b) (fun x => v x ^ 2)

private lemma raw_sizeSq_le {d : Dim} {L : Side} (s : Torus d L) (a a' : ℕ) (σ : Config d L)
    (hK : OpBound (torusK d L) 1)
    (hdiff : ∀ Y : Vec d L, sizeSq (diff s Y) ≤ 4 * sizeSq Y)
    (hu : sizeSq (u σ a a') = Fintype.card (Torus d L)) :
    sizeSq (raw s a a' σ) ≤ 4 * (Fintype.card (Torus d L) : ℝ) := by
  have h2 : sizeSq (raw s a a' σ) ≤ 4 * sizeSq (act (torusK d L) (u σ a a')) :=
    hdiff (act (torusK d L) (u σ a a'))
  have h3 : sizeSq (act (torusK d L) (u σ a a')) ≤ 1 ^ 2 * sizeSq (u σ a a') :=
    hK.2 (u σ a a')
  rw [one_pow, one_mul, hu] at h3
  linarith

public theorem ppProjectionEnergy : Parisi.ppProjectionEnergyStatement := by
  intro d L M s b a a' hM hK hdiff hu
  unfold ppEnergy
  intro σ
  rw [shift_sizeSq_eq (act M (raw s a a' σ)) b]
  have h1 : sizeSq (act M (raw s a a' σ)) ≤ 1 ^ 2 * sizeSq (raw s a a' σ) :=
    hM.2 (raw s a a' σ)
  rw [one_pow, one_mul] at h1
  have h2 := raw_sizeSq_le s a a' σ hK hdiff (hu σ)
  linarith

end Parisi.PinnedPairing.Proofs
