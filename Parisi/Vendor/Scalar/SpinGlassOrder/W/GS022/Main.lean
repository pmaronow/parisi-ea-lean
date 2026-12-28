-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarTrialDensity

@[expose] public section

namespace SpinGlass.W.GS022

open Set

theorem mem_scalarTrialNodes_iff (n : ℕ) (x : ℝ) :
    x ∈ SpinGlass.scalarTrialNodes n ↔ ∃ j : ℕ, j < n + 2 ∧ (j : ℝ) / ((n : ℝ) + 1) = x := by
  unfold SpinGlass.scalarTrialNodes
  simp only [List.mem_map, List.mem_range]

theorem nat_lt_of_div_lt {n a b : ℕ}
    (h : (a : ℝ) / ((n : ℝ) + 1) < (b : ℝ) / ((n : ℝ) + 1)) : a < b := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : (a : ℝ) < (b : ℝ) := (div_lt_div_iff_of_pos_right hN).1 h
  exact_mod_cast h'

theorem nat_lt_succ_of_div_lt_one {n a : ℕ}
    (h : (a : ℝ) / ((n : ℝ) + 1) < 1) : a < n + 1 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : (a : ℝ) < (n : ℝ) + 1 := by
    have := (div_lt_one hN).1 h
    exact this
  exact_mod_cast h'

theorem main : SpinGlass.BP.GS.UniformGridNeighbors := by
  intro V p n hlev q hq δ
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ : δ = 1 / ((n : ℝ) + 1) := rfl
  have hqI : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 := Set.mem_Icc.1 q.2
  rw [hlev] at hq
  obtain ⟨j, hj, hjq⟩ := (mem_scalarTrialNodes_iff n _).1 hq
  refine ⟨?_, ?_⟩
  · intro hq1

    have hjn : j < n + 1 := nat_lt_succ_of_div_lt_one (by rw [hjq]; exact hq1)
    have hnext : ((j + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = (q : ℝ) + δ := by
      rw [← hjq, hδ]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · rw [hlev]
      exact (mem_scalarTrialNodes_iff n _).2 ⟨j + 1, by omega, hnext⟩
    · unfold SpinGlass.BP.GRID0.Trial.IsCell
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hqI.1
      · rw [← hnext]
        rw [← hjq]
        apply div_lt_div_of_pos_right _ hN
        push_cast
        linarith
      · rw [← hnext]
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          have : j + 1 ≤ n + 1 := by omega
          exact_mod_cast this
        exact (div_le_one hN).2 hle
      · intro r hr hrI
        rw [hlev] at hr
        obtain ⟨m, _, hmr⟩ := (mem_scalarTrialNodes_iff n r).1 hr
        rw [Set.mem_Ioo] at hrI
        have h1 : (j : ℝ) / ((n : ℝ) + 1) < (m : ℝ) / ((n : ℝ) + 1) := by
          rw [hjq, hmr]; exact hrI.1
        have h2 : (m : ℝ) / ((n : ℝ) + 1) < ((j + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := by
          rw [hnext, hmr]; exact hrI.2
        have a1 := nat_lt_of_div_lt h1
        have a2 := nat_lt_of_div_lt h2
        omega
  · intro hq0

    have hj1 : 1 ≤ j := by
      have hpos : (0 : ℝ) < (j : ℝ) := by
        have : (0 : ℝ) < (j : ℝ) / ((n : ℝ) + 1) := by rw [hjq]; exact hq0
        have hdiv := (div_pos_iff_of_pos_right hN).1 this
        exact hdiv
      have : 0 < j := by exact_mod_cast hpos
      omega
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
    have hprev : ((j - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = (q : ℝ) - δ := by
      rw [← hjq, hδ, hcast]
      ring
    refine ⟨?_, ?_⟩
    · rw [hlev]
      exact (mem_scalarTrialNodes_iff n _).2 ⟨j - 1, by omega, hprev⟩
    · unfold SpinGlass.BP.GRID0.Trial.IsCell
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hprev]
        apply div_nonneg _ hN.le
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        rw [hcast]
        linarith
      · rw [← hprev, ← hjq]
        apply div_lt_div_of_pos_right _ hN
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        rw [hcast]
        linarith
      · rw [← hjq]
        have hle : (j : ℝ) ≤ (n : ℝ) + 1 := by
          have : j ≤ n + 1 := by omega
          exact_mod_cast this
        exact (div_le_one hN).2 hle
      · intro r hr hrI
        rw [hlev] at hr
        obtain ⟨m, _, hmr⟩ := (mem_scalarTrialNodes_iff n r).1 hr
        rw [Set.mem_Ioo] at hrI
        have h1 : ((j - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) < (m : ℝ) / ((n : ℝ) + 1) := by
          rw [hprev, hmr]; exact hrI.1
        have h2 : (m : ℝ) / ((n : ℝ) + 1) < (j : ℝ) / ((n : ℝ) + 1) := by
          rw [hjq, hmr]; exact hrI.2
        have a1 := nat_lt_of_div_lt h1
        have a2 := nat_lt_of_div_lt h2
        omega

end SpinGlass.W.GS022
