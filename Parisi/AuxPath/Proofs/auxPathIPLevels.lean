module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

private theorem exponent_mem_Ioo (n i : ℕ) (hi : i < n) :
    0 < ((i : ℝ) + 1) / ((n : ℝ) + 1) ∧ ((i : ℝ) + 1) / ((n : ℝ) + 1) < 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum : (i : ℝ) + 1 < (n : ℝ) + 1 := by
    have h : i + 1 < n + 1 := by omega
    exact_mod_cast h
  exact ⟨div_pos (by positivity) hpos, (div_lt_one hpos).2 hnum⟩

private theorem exponent_strictMono (n i j : ℕ) (hij : i < j) :
    ((i : ℝ) + 1) / ((n : ℝ) + 1) < ((j : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum : (i : ℝ) + 1 < (j : ℝ) + 1 := by
    have h : i + 1 < j + 1 := by omega
    exact_mod_cast h
  exact div_lt_div_of_pos_right hnum hpos

private theorem cascadeExponents_levels (n : ℕ) :
    OAI.IsingPerceptron.CascadeExponents n
      (fun i : ℕ => ((i : ℝ) + 1) / ((n : ℝ) + 1)) :=
  ⟨fun i hi => exponent_mem_Ioo n i hi,
    fun i j hij _hj => exponent_strictMono n i j hij⟩

private theorem cascadeExponents_of_levels (n m : ℕ) (hm : m = n + 1) :
    OAI.IsingPerceptron.CascadeExponents n
      (fun i : ℕ => ((i : ℝ) + 1) / (m : ℝ)) := by
  have hmR : (m : ℝ) = (n : ℝ) + 1 := by
    rw [hm]
    push_cast
    ring
  have h := cascadeExponents_levels n
  simpa only [hmR] using h

public theorem auxPathIPLevels : Parisi.auxPathIPLevelsStatement := by
  intro d
  exact cascadeExponents_of_levels (Parisi.Spatial.depth d) (Parisi.Spatial.levels d) rfl

end Parisi.AuxPath.Proofs
