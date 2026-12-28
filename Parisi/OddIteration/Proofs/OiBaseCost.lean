module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi Spatial

private lemma oi_m_le_cube (m : ℕ) (hm : 4 ≤ m) : (m:ℝ) ≤ (m:ℝ)^3 := by
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m := by linarith
  have hm2 : (1:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have h : (m:ℝ) ≤ (m:ℝ) * (m:ℝ)^2 := le_mul_of_one_le_right (by linarith) hm2
  calc (m:ℝ) ≤ (m:ℝ) * (m:ℝ)^2 := h
    _ = (m:ℝ)^3 := by ring

private lemma oi_cube_ge (m : ℕ) (hm : 4 ≤ m) : (64:ℝ) ≤ (m:ℝ)^3 := by
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h16 : (16:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have h : (16:ℝ) * 4 ≤ (m:ℝ)^2 * (m:ℝ) := mul_le_mul h16 h4 (by norm_num) (by positivity)
  calc (64:ℝ) = 16 * 4 := by norm_num
    _ ≤ (m:ℝ)^2 * (m:ℝ) := h
    _ = (m:ℝ)^3 := by ring

public theorem OiBaseCost : Parisi.oiBaseCostStatement := by
  intro C m n v b a u hC hm ha hu
  show 2 ≤ oiX C m n v b ∧ ((u:ℝ)+b) ≤ oiX C m n v b ∧
    C * ((a+m : ℕ) : ℝ) ≤ oiX C m n v b
  have hXdef : oiX C m n v b = (C+1)*((n:ℝ)+v+b+100*(m:ℝ)^3) := rfl
  rw [hXdef]
  have ha' : (a:ℝ) ≤ (n:ℝ) + 60*(m:ℝ)^3 := by
    have h : a ≤ n + 60*m^3 := ha
    exact_mod_cast h
  have hu' : (u:ℝ) ≤ (v:ℝ) + 60*(m:ℝ)^3 := by
    have h : u ≤ v + 60*m^3 := hu
    exact_mod_cast h
  have hm3 := oi_cube_ge m hm
  have hmm := oi_m_le_cube m hm
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hv : (0:ℝ) ≤ (v:ℝ) := Nat.cast_nonneg v
  have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b
  have hC0 : (0:ℝ) ≤ C := le_of_lt hC
  have hS0 : (0:ℝ) ≤ (n:ℝ)+v+b+100*(m:ℝ)^3 := by linarith
  have hC1 : (1:ℝ) ≤ C+1 := by linarith
  have hXS : (n:ℝ)+v+b+100*(m:ℝ)^3 ≤ (C+1)*((n:ℝ)+v+b+100*(m:ℝ)^3) := by
    have := mul_le_mul_of_nonneg_right hC1 hS0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hAM : ((a+m:ℕ):ℝ) ≤ (n:ℝ)+v+b+100*(m:ℝ)^3 := by
      push_cast
      linarith
    have hAM0 : (0:ℝ) ≤ ((a+m:ℕ):ℝ) := Nat.cast_nonneg _
    have h1 : C * ((a+m:ℕ):ℝ) ≤ (C+1) * ((a+m:ℕ):ℝ) := by
      have := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) hAM0
      exact this
    have h2 : (C+1) * ((a+m:ℕ):ℝ) ≤ (C+1) * ((n:ℝ)+v+b+100*(m:ℝ)^3) :=
      mul_le_mul_of_nonneg_left hAM (by linarith)
    linarith

end Parisi.OddIteration.Proofs
