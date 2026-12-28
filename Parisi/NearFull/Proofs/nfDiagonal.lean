module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open Filter Set Topology

private noncomputable def diagU (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)

private lemma diagU_mem (j : ℕ) : diagU j ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  refine ⟨?_, ?_⟩
  · unfold diagU
    positivity
  · unfold diagU
    rw [div_lt_one (by positivity)]
    linarith

private lemma diagU_tendsto : Tendsto diagU atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, diagU]
  push_cast
  congr 1
  ring

private def diagIdx (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => k j ≤ n) n

private lemma diagIdx_spec (k : ℕ → ℕ) (n : ℕ) (h : k 0 ≤ n) : k (diagIdx k n) ≤ n :=
  Nat.findGreatest_spec (P := fun j => k j ≤ n) (Nat.zero_le n) h

private lemma diagIdx_tendsto (k : ℕ → ℕ) : Tendsto (diagIdx k) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (max b (k b))] with n hn
  have hbn : b ≤ n := le_trans (le_max_left _ _) hn
  have hkn : k b ≤ n := le_trans (le_max_right _ _) hn
  exact Nat.le_findGreatest hbn hkn

public theorem nfDiagonal : Parisi.nfDiagonalStatement := by
  unfold Parisi.nfDiagonalStatement
  intro P hP

  have hk : ∀ j : ℕ, ∀ᶠ n in atTop, P n (diagU j) := fun j => hP (diagU j) (diagU_mem j)
  choose k hk' using fun j => eventually_atTop.1 (hk j)
  refine ⟨fun n => diagU (diagIdx k n), ?_, ?_⟩
  · exact diagU_tendsto.comp (diagIdx_tendsto k)
  · filter_upwards [eventually_ge_atTop (k 0)] with n hn
    exact hk' (diagIdx k n) n (diagIdx_spec k n hn)

end Parisi.NearFull.Proofs
