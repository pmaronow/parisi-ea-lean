module
public import Parisi.SwapRemainder.Statements.OddTools

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

private lemma opBound_mono {d : Dim} {L : Side} {M : Mat d L} {a a' : ℝ}
    (h : OpBound M a) (ha : a ≤ a') : OpBound M a' := by
  refine ⟨le_trans h.1 ha, fun v => ?_⟩
  have hnn : (0:ℝ) ≤ sizeSq v := by
    unfold sizeSq
    exact Finset.sum_nonneg fun x _ => sq_nonneg (v x)
  have hsq : a ^ 2 ≤ a' ^ 2 := (sq_le_sq₀ h.1 (le_trans h.1 ha)).2 ha
  exact le_trans (h.2 v) (mul_le_mul_of_nonneg_right hsq hnn)

private lemma pow_two_eta_le_two_w (d : Dim)
    (h0 : 0 ≤ 2 * eta d) (h1 : 2 * eta d ≤ 1) (j : ℕ) :
    (2 * eta d) ^ j ≤ 2 * w d j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [w]
  · have hne : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
    have hw : w d j = eta d := by
      unfold w
      simp [hne]
    rw [hw]
    exact pow_le_of_le_one h0 h1 hne

private lemma smallSite_mono {d : Dim} {v j k : ℕ}
    (h : smallSite d v k) (hjk : j ≤ k) : smallSite d v j := by
  unfold smallSite at h ⊢
  have h8 : (8:ℝ) ^ j ≤ 8 ^ k := pow_le_pow_right₀ (by norm_num) hjk
  exact le_trans (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg v)) h

public theorem SROddBounds : Parisi.SROddBoundsStatement := by
  intro d L h0 h1 hchain hcol N m n v R b s hor σ
  obtain ⟨-, -, -, hs, -, -, hok, hends, hlen, -, hsmall⟩ := hor
  obtain ⟨hch, -, -, hw⟩ := hok
  have hwidth : chainWidth N.chain ≤ v := by
    have hw' := hw
    unfold Node.width at hw'
    omega
  have hsmall' : smallSite d v (len N.chain) :=
    smallSite_mono hsmall (le_of_lt hlen)
  have hfac := hchain.2 N.chain (b + b + s) n (2 * R) hch
  have hA : OpBound (matrix N.chain σ) (2 * w d (len N.chain)) :=
    opBound_mono (hfac.2.1 σ).1 (pow_two_eta_le_two_w d h0 h1 (len N.chain))
  have hB := hcol N.chain b s n v (2 * R) hs hends hch hwidth hsmall' σ
  exact ⟨hA, hB.1, hB.2⟩

end Parisi.SwapRemainder.Proofs
