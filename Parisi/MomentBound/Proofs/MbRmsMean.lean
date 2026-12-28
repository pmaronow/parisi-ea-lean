module
public import Parisi.MomentBound.Statements.Tests

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial

private theorem mbSqOdd_le (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : |a| ≤ 2) :
    (a ^ (2 * m - 1)) ^ 2 ≤ ((2:ℝ) ^ m) ^ 2 * |a| ^ (2 * m) := by
  have h1 : (a ^ (2 * m - 1)) ^ 2 = |a| ^ (2 * m) * |a| ^ (2 * m - 2) := by
    rw [← sq_abs (a ^ (2 * m - 1)), abs_pow, ← pow_mul, ← pow_add]
    congr 1
    omega
  have h2 : |a| ^ (2 * m - 2) ≤ (2:ℝ) ^ (2 * m - 2) :=
    pow_le_pow_left₀ (abs_nonneg a) ha _
  have h3 : (2:ℝ) ^ (2 * m - 2) ≤ ((2:ℝ) ^ m) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h1]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (pow_nonneg (abs_nonneg a) (2 * m))
  exact h4.trans (le_of_eq (by ring))

public theorem MbRmsMean : Parisi.MbRmsMeanStatement := by
  intro p d L i m hlaw hfield hbd hm hat x
  obtain ⟨w, hw0, _hw1, _hsupp, hE⟩ := hlaw
  have hx : First 2 (fun σ => mbX d L σ x) := hfield x
  have hF : First 2 (fun σ => (mbPower d L m σ x) ^ 2) := by
    intro σ τ h
    have h' : mbX d L σ x = mbX d L τ x := hx σ τ h
    show (mbX d L σ x ^ (2 * m - 1)) ^ 2 = (mbX d L τ x ^ (2 * m - 1)) ^ 2
    rw [h']
  have hG : First 2 (fun σ => |mbX d L σ x| ^ (2 * m)) := by
    intro σ τ h
    have h' : mbX d L σ x = mbX d L τ x := hx σ τ h
    show |mbX d L σ x| ^ (2 * m) = |mbX d L τ x| ^ (2 * m)
    rw [h']
  have hA : expect p i ∅ (fun σ => (mbPower d L m σ x) ^ 2)
      = ∑ q, w q * (mbPower d L m (mbFill q) x) ^ 2 := hE _ hF
  have hB : expect p i ∅ (fun σ => |mbX d L σ x| ^ (2 * m))
      = ∑ q, w q * |mbX d L (mbFill q) x| ^ (2 * m) := hE _ hG
  have hM : mbM p d L i m = ∑ q, w q * |mbX d L (mbFill q) x| ^ (2 * m) :=
    (hat x).symm.trans hB
  rw [hA, hM, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  show w q * (mbX d L (mbFill q) x ^ (2 * m - 1)) ^ 2
    ≤ ((2:ℝ) ^ m) ^ 2 * (w q * |mbX d L (mbFill q) x| ^ (2 * m))
  have key := mbSqOdd_le m (by omega) (mbX d L (mbFill q) x) (hbd (mbFill q) x)
  refine (mul_le_mul_of_nonneg_left key (hw0 q)).trans (le_of_eq ?_)
  ring

end Parisi.MomentBound.Proofs
