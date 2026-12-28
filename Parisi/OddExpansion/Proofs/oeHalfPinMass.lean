module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

private lemma oe_half_abs : |(1/2 : ℝ)| = 1/2 := by
  norm_num

private lemma oe_mass_nil {X : Type} :
    Parisi.Spatial.mass ([] : List (ℝ × X)) = 0 := by
  simp [Parisi.Spatial.mass]

public theorem oeHalfPinMass : Parisi.oeHalfPinMassStatement := by
  intro d L S T m n v b c C hSig hT hSc hTc hWC hpow hR
  dsimp only
  have hW' : (0:ℝ) ≤ Parisi.Spatial.wordCost C n m := le_trans (by positivity) hpow
  have hv : (0:ℝ) ≤ (v:ℝ) := Nat.cast_nonneg v
  have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b
  have hsig : Parisi.Spatial.mass (Parisi.oeBlend (1/2) (1/2) S T).signals
      = |(1/2:ℝ)| * Parisi.Spatial.mass S.signals
        + |(1/2:ℝ)| * Parisi.Spatial.mass T.signals :=
    hR.2.1.2.1
  have hform : (Parisi.oeBlend (1/2) (1/2) S T).correction.mass
      = |(1/2:ℝ)| * S.correction.mass + |(1/2:ℝ)| * T.correction.mass :=
    hR.2.2.1
  rw [hSig, oe_mass_nil, oe_half_abs] at hsig
  rw [oe_half_abs] at hform
  have hSm : S.correction.mass ≤ (v:ℝ) * Parisi.Spatial.wordCost C n m := by
    have h1 : S.correction.mass ≤ (v:ℝ) * (2:ℝ)^(4*m+2) := hSc
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow hv)
  have hTm : T.correction.mass ≤ (b:ℝ) * Parisi.Spatial.wordCost C n m :=
    le_trans hTc (mul_le_mul_of_nonneg_left hWC hb)
  have hTs : Parisi.Spatial.mass T.signals ≤ Parisi.Spatial.wordCost C n m :=
    le_trans hT hWC
  have hvW : (0:ℝ) ≤ (v:ℝ) * Parisi.Spatial.wordCost C n m := mul_nonneg hv hW'
  have hbW : (0:ℝ) ≤ (b:ℝ) * Parisi.Spatial.wordCost C n m := mul_nonneg hb hW'
  have hsplit : ((v:ℝ) + b) * Parisi.Spatial.wordCost C n m
      = (v:ℝ) * Parisi.Spatial.wordCost C n m + (b:ℝ) * Parisi.Spatial.wordCost C n m := by
    ring
  constructor
  · rw [hsig]
    linarith
  · rw [hform, hsplit]
    linarith

end Parisi.OddExpansion.Proofs
