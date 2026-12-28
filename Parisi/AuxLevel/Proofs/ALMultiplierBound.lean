module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

private theorem alBounded_add_mul {I : Type} (a b c : (I → ℝ) → ℝ)
    (ha : Parisi.alBounded a) (hb : Parisi.alBounded b) (hc : Parisi.alBounded c) :
    Parisi.alBounded (fun z => a z + b z * c z) := by
  obtain ⟨ma, Ca, hCa0, hCa⟩ := ha
  obtain ⟨mb, Cb, hCb0, hCb⟩ := hb
  obtain ⟨mc, Cc, hCc0, hCc⟩ := hc
  refine ⟨ma.add (mb.mul mc), Ca + Cb * Cc, add_pos hCa0 (mul_pos hCb0 hCc0), fun z => ?_⟩
  calc |a z + b z * c z|
      ≤ |a z| + |b z * c z| := abs_add_le _ _
    _ = |a z| + |b z| * |c z| := by rw [abs_mul]
    _ ≤ Ca + Cb * Cc :=
        add_le_add (hCa z) (mul_le_mul (hCb z) (hCc z) (abs_nonneg _) hCb0.le)

public theorem ALMultiplierBound : Parisi.ALMultiplierBoundStatement := by
  unfold Parisi.ALMultiplierBoundStatement
  intro p d L j b σ x hF hD hS
  unfold Parisi.alMultiplier
  exact alBounded_add_mul _ _ _ hD hF hS

end Parisi.AuxLevel.Proofs
