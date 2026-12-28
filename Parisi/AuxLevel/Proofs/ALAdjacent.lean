module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

theorem alAdjacent_alg (A E L s : ℝ) (hL : L ≠ 0) (h : 0 = A / L + E / s) :
    A = -(L * (E / s)) := by
  have e1 : A / L = -(E / s) := by linarith
  have e2 : A = L * (A / L) := by field_simp
  rw [e2, e1]
  ring

public theorem ALAdjacent : Parisi.ALAdjacentStatement := by
  intro p d L hiso herr j hj
  have hk : j + 1 ∈ Finset.Icc 1 (Parisi.Spatial.depth d) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h := hiso (j + 1) hk j (Or.inl rfl)
  have hne : j ≠ j + 1 := by omega
  simp only [hne, ↓reduceIte] at h
  have hE := herr (j + 1) hk j hj.le
  have hl : ((Parisi.Spatial.levels d : ℕ) : ℝ) ≠ 0 := by
    have : Parisi.Spatial.levels d ≠ 0 := by
      unfold Parisi.Spatial.levels
      omega
    exact_mod_cast this
  have key := alAdjacent_alg _ _ _ _ hl h
  have hC : Parisi.alC p d L j (j + 1) =
      -(((Parisi.Spatial.levels d : ℕ) : ℝ) *
        (Parisi.alE p d L j (j + 1) / Real.sqrt (Parisi.Spatial.delta d))) := key
  rw [hC]
  have hlow := (abs_le.mp hE).1
  linarith

end Parisi.AuxLevel.Proofs
