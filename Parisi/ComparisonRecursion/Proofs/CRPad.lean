module
public import Parisi.ComparisonRecursion.Statements.Positive

namespace Parisi.ComparisonRecursion.Proofs

private theorem le_growRadius_aux (c m R : ℕ) :
    R ≤ Parisi.Spatial.growRadius c m R := by
  unfold Parisi.Spatial.growRadius
  have hpos : 0 < ⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ :=
    Nat.ceil_pos.mpr (Real.exp_pos _)
  have h1 : 2 + R ≤ ⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ * (2 + R) := by
    calc 2 + R = 1 * (2 + R) := by ring
      _ ≤ ⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ * (2 + R) := Nat.mul_le_mul_right _ hpos
  exact le_trans (by omega) h1

public theorem CRPad : Parisi.CRPadStatement := by
  intro d L F n R c m hF
  unfold Parisi.Spatial.Form.Small Parisi.Spatial.Form.Valid at hF ⊢
  obtain ⟨hV, hM⟩ := hF
  have hle : n ≤ Parisi.Spatial.enlarge c m n := by
    unfold Parisi.Spatial.enlarge
    exact Nat.le_add_right _ _
  refine And.intro ?_ hM
  intro a ha
  obtain ⟨hU, hA, hW, hR⟩ := hV a ha
  refine ⟨hU, ?_, hW, ?_⟩
  · intro σ τ h
    exact hA σ τ (fun i hi x hx => h i (lt_of_lt_of_le hi hle) x hx)
  · intro x hx
    exact le_trans (hR x hx) (le_growRadius_aux c m R)

end Parisi.ComparisonRecursion.Proofs
