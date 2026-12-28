module
public import Parisi.OddIteration.Statements.Free

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem rpow_base_nonneg (d : Dim) (x : ℝ) : 0 ≤ Real.rpow (d.val : ℝ) x :=
  Real.rpow_nonneg (Nat.cast_nonneg _) x

private theorem wRow_nonneg (d : Dim) (j : ℕ) : 0 ≤ wRow d j := by
  unfold wRow
  split_ifs
  · exact zero_le_one
  · exact rpow_base_nonneg d _

private theorem eta_nonneg (d : Dim) (hS : oiScalars d) : 0 ≤ eta d := by
  obtain ⟨_, h2, _, _⟩ := hS
  exact le_trans (rpow_base_nonneg d _) h2

private theorem eta_le_one (d : Dim) (hS : oiScalars d) : eta d ≤ 1 := by
  obtain ⟨_, _, h3, h4⟩ := hS
  linarith

private theorem w_nonneg (d : Dim) (hS : oiScalars d) (j : ℕ) : 0 ≤ w d j := by
  unfold w
  split_ifs
  · exact zero_le_one
  · exact eta_nonneg d hS

private theorem eta_le_w (d : Dim) (hS : oiScalars d) (k : ℕ) : eta d ≤ w d k := by
  unfold w
  split_ifs
  · exact eta_le_one d hS
  · exact le_rfl

private theorem alg_step (D wj wk rj rk A R O : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R) (hO : 0 ≤ O)
    (hw : D * wj ≤ wk) (hr : D * rj ≤ rk) :
    D * (rj * O + wj * A * R) ≤ rk * O + wk * A * R := by
  have h1 : (D * rj) * O ≤ rk * O := mul_le_mul_of_nonneg_right hr hO
  have h2 : (D * wj) * (A * R) ≤ wk * (A * R) :=
    mul_le_mul_of_nonneg_right hw (mul_nonneg hA hR)
  calc D * (rj * O + wj * A * R) = (D * rj) * O + (D * wj) * (A * R) := by ring
    _ ≤ rk * O + wk * (A * R) := add_le_add h1 h2
    _ = rk * O + wk * A * R := by ring

private theorem alg_low (e P wk A R O rk : ℝ) (hR : 0 ≤ R) (hrO : 0 ≤ rk * O)
    (h : e * P ≤ wk * A) :
    e * P * R ≤ rk * O + wk * A * R := by
  have h1 : e * P * R ≤ wk * A * R := mul_le_mul_of_nonneg_right h hR
  linarith

private theorem alg_nonneg (wj rj A R O : ℝ) (hO : 0 ≤ O) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hwj : 0 ≤ wj) (hrj : 0 ≤ rj) :
    0 ≤ rj * O + wj * A * R := by
  have h1 : 0 ≤ rj * O := mul_nonneg hrj hO
  have h2 : 0 ≤ wj * A * R := mul_nonneg (mul_nonneg hwj hA) hR
  linarith

public theorem OiWeightBound : Parisi.oiWeightBoundStatement := by
  unfold Parisi.oiWeightBoundStatement Parisi.oiWeightsStatement
  intro hSigns hOsc hReset p d L i n m F hS hF k
  obtain ⟨_, _, hMom⟩ := hSigns p d L hS
  obtain ⟨hMlow, hM0⟩ := hMom i m
  have hO : 0 ≤ osc p i F := hOsc p d L i n F hF
  have hR : 0 ≤ rms p i F := by
    unfold rms
    exact Real.sqrt_nonneg _
  have hG : 0 ≤ Real.sqrt (g p d L i) := Real.sqrt_nonneg _
  have hA : 0 ≤ Real.sqrt (g p d L i) + hMoment p d L i m := add_nonneg hG hM0
  have hP : 0 ≤ Real.rpow d.val (-(m:ℝ)) := rpow_base_nonneg d _
  have hPA : Real.rpow d.val (-(m:ℝ)) ≤ Real.sqrt (g p d L i) + hMoment p d L i m := by
    linarith
  have hlowK : eta d * Real.rpow d.val (-(m:ℝ)) ≤
      w d k * (Real.sqrt (g p d L i) + hMoment p d L i m) :=
    calc eta d * Real.rpow d.val (-(m:ℝ)) ≤ w d k * Real.rpow d.val (-(m:ℝ)) :=
          mul_le_mul_of_nonneg_right (eta_le_w d hS k) hP
      _ ≤ w d k * (Real.sqrt (g p d L i) + hMoment p d L i m) :=
          mul_le_mul_of_nonneg_left hPA (w_nonneg d hS k)
  refine ⟨?_, ?_, ?_⟩
  · unfold weightedError
    exact alg_nonneg _ _ _ _ _ hO hR hA (w_nonneg d hS k) (wRow_nonneg d k)
  · unfold weightedError
    exact alg_low _ _ _ _ _ _ _ hR (mul_nonneg (wRow_nonneg d k) hO) hlowK
  · intro h j hc
    obtain ⟨hw, hr⟩ := hReset d hS k h j hc
    unfold weightedError
    exact alg_step _ _ _ _ _ _ _ _ hA hR hO hw hr

end Parisi.OddIteration.Proofs
