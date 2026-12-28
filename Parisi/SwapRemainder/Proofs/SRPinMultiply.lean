module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

private theorem srm_key (bn W R P B Q e h u a : ℝ)
    (hbn : 0 ≤ bn) (hR0 : 0 ≤ R) (hP0 : 0 ≤ P) (he : 0 ≤ e) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (ha : a ≤ bn * W * R * (h * (8 * e * u)))
    (h8 : 8 * W ≤ P) (hRB : R ≤ B) (huQ : u ≤ Q) :
    a ≤ bn * P * Q * (B * e * h) := by
  have hB : 0 ≤ B := le_trans hR0 hRB
  have h1 : 8 * W * R ≤ P * B := mul_le_mul h8 hRB hR0 hP0
  have h2 : bn * (8 * W * R) ≤ bn * (P * B) := mul_le_mul_of_nonneg_left h1 hbn
  have hehu : 0 ≤ e * h * u := mul_nonneg (mul_nonneg he hh) hu
  have h3 : bn * (8 * W * R) * (e * h * u) ≤ bn * (P * B) * (e * h * u) :=
    mul_le_mul_of_nonneg_right h2 hehu
  have h4 : e * h * u ≤ e * h * Q := mul_le_mul_of_nonneg_left huQ (mul_nonneg he hh)
  have h5 : bn * (P * B) * (e * h * u) ≤ bn * (P * B) * (e * h * Q) :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hbn (mul_nonneg hP0 hB))
  have hrw1 : bn * W * R * (h * (8 * e * u)) = bn * (8 * W * R) * (e * h * u) := by ring
  have hrw2 : bn * (P * B) * (e * h * Q) = bn * P * Q * (B * e * h) := by ring
  calc a ≤ bn * W * R * (h * (8 * e * u)) := ha
    _ = bn * (8 * W * R) * (e * h * u) := hrw1
    _ ≤ bn * (P * B) * (e * h * u) := h3
    _ ≤ bn * (P * B) * (e * h * Q) := h5
    _ = bn * P * Q * (B * e * h) := hrw2

private theorem srm_bin_nonneg (n k : ℕ) : 0 ≤ Parisi.Spatial.bin n k := by
  unfold Parisi.Spatial.bin
  positivity

public theorem SRPinMultiply : Parisi.SRPinMultiplyStatement := by
  unfold Parisi.SRPinMultiplyStatement
  intro C c d A J m b n k R a h u _ he hh hu ha h8 hRB huQ
  unfold Parisi.sRSeriesTerm
  exact srm_key _ _ _ _ _ _ _ _ _ _ (srm_bin_nonneg n k) (by positivity) (by positivity)
    he hh hu ha h8 hRB huQ

end Parisi.SwapRemainder.Proofs
