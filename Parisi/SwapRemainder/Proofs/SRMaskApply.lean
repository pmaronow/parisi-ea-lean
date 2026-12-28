module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private lemma sRMaskApply_expect_zero {d : Dim} {L : Side}
    (p : Parameters) (i : System) (B : Finset (Torus d L)) :
    Parisi.Spatial.expect p i B (fun _ => 0) = 0 := by
  simp [Parisi.Spatial.expect, Parisi.Spatial.markedAverage]

private lemma sRMaskApply_hMoment_nonneg {d : Dim} {L : Side}
    (p : Parameters) (i : System) (m : ℕ) :
    0 ≤ Parisi.Spatial.hMoment p d L i m := by
  unfold Parisi.Spatial.hMoment
  exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)

private lemma sRMaskApply_rms_nonneg {d : Dim} {L : Side}
    (p : Parameters) (i : System) (F : Spatial.Field d L) :
    0 ≤ Parisi.Spatial.rms p i F := by
  unfold Parisi.Spatial.rms
  exact Real.sqrt_nonneg _

private lemma sRMaskApply_wordCost_nonneg (C : ℝ) (hC : 0 < C) (n m : ℕ) :
    0 ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  exact pow_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) _

public theorem SRMaskApply : Parisi.SRMaskApplyStatement := by
  unfold Parisi.SRMaskApplyStatement
  intro d L p i C m n k R b s U W I hC hm hn hs hR _hη _hfin htail hUf hWf _hIf hswap hrU hrW
  have hn' : 1 ≤ n + k := by omega
  have htU := htail m (n + k) b s hm hn' hs U W hUf hWf

  have hzero : ∀ y, Parisi.Spatial.expect p i ∅
      (fun σ => |oneSwap b s y (fun τ => U τ y) σ - W σ y|) = 0 := by
    intro y
    have h : (fun σ => |oneSwap b s y (fun τ => U τ y) σ - W σ y|) = fun _ => 0 := by
      funext σ
      rw [hswap σ y, sub_self, abs_zero]
    rw [h]
    exact sRMaskApply_expect_zero p i ∅
  have hmean : Parisi.mean (fun y => Parisi.Spatial.expect p i ∅
      (fun σ => |oneSwap b s y (fun τ => U τ y) σ - W σ y|)) = 0 := by
    simp only [hzero]
    simp [Parisi.mean]
  rw [hmean, add_zero] at htU

  have hsum : Parisi.Spatial.rms p i U + Parisi.Spatial.rms p i W ≤
      8 * eta d * Parisi.Spatial.rms p i I := by
    linarith
  have hM := sRMaskApply_hMoment_nonneg (d := d) (L := L) p i m
  have hX : Parisi.Spatial.hMoment p d L i m * (Parisi.Spatial.rms p i U + Parisi.Spatial.rms p i W) ≤
      Parisi.Spatial.hMoment p d L i m * (8 * eta d * Parisi.Spatial.rms p i I) :=
    mul_le_mul_of_nonneg_left hsum hM
  have hrU0 := sRMaskApply_rms_nonneg (d := d) (L := L) p i U
  have hrW0 := sRMaskApply_rms_nonneg (d := d) (L := L) p i W
  have hnn : 0 ≤ Parisi.Spatial.hMoment p d L i m *
      (Parisi.Spatial.rms p i U + Parisi.Spatial.rms p i W) :=
    mul_nonneg hM (add_nonneg hrU0 hrW0)

  have hr : (radius s : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast hR
  have hA : (1 + (radius s : ℝ)) ^ m ≤ (1 + 3 * (R : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have hwc := sRMaskApply_wordCost_nonneg (n := n + k) C hC m
  have hB : 0 ≤ (1 + 3 * (R : ℝ)) ^ m := by positivity
  have hbin : 0 ≤ Parisi.Spatial.bin n k := by
    unfold Parisi.Spatial.bin
    exact Nat.cast_nonneg _

  have h1 : Parisi.Spatial.wordCost C (n + k) m * (1 + (radius s : ℝ)) ^ m *
      (Parisi.Spatial.hMoment p d L i m *
        (Parisi.Spatial.rms p i U + Parisi.Spatial.rms p i W)) ≤
      Parisi.Spatial.wordCost C (n + k) m * (1 + 3 * (R : ℝ)) ^ m *
      (Parisi.Spatial.hMoment p d L i m * (8 * eta d * Parisi.Spatial.rms p i I)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA hwc) hX hnn (mul_nonneg hwc hB)
  have h2 := le_trans htU h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 hbin) (le_of_eq (by ring))

end Parisi.SwapRemainder.Proofs
