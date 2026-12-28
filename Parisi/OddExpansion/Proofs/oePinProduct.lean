module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private lemma budget_nonneg' (d : Parisi.Dim) (C : ℝ) (m : ℕ) :
    0 ≤ Parisi.Spatial.budget d C m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma budget_add' (d : Parisi.Dim) (C D : ℝ) (m : ℕ) :
    Parisi.Spatial.budget d (C + D) m =
      Parisi.Spatial.budget d C m * Parisi.Spatial.budget d D m := by
  have hpos : (0:ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr (PNat.pos d)
  unfold Parisi.Spatial.budget
  rw [add_div]
  exact Real.rpow_add hpos _ _

public theorem oePinProduct : Parisi.oePinProductStatement := by
  unfold Parisi.oePinProductStatement
  intro d L p i S T A m v hv hfloor q hq0 hqv
  have hX : 0 ≤ Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m :=
    le_trans (Real.sqrt_nonneg _) (hfloor p i)
  have hB1 : 0 ≤ Parisi.Spatial.budget d (S + T) m := budget_nonneg' d (S + T) m
  have h2q : 2 * q ≤ Parisi.Spatial.budget d (2 * (A:ℝ)^2) m := by
    have h2 : 2 * q ≤ 2 * (v:ℝ) := by linarith
    exact le_trans h2 hv
  have hbud : Parisi.Spatial.budget d (Parisi.oeExponent A S T) m =
      Parisi.Spatial.budget d (2 * (A:ℝ)^2) m * Parisi.Spatial.budget d (S + T) m := by
    unfold Parisi.oeExponent
    rw [budget_add']
    ring
  have hprod : 0 ≤ Parisi.Spatial.budget d (S + T) m *
      (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m) := mul_nonneg hB1 hX
  have hlhs : q * Parisi.oePinRate p S T d L i m =
      (2 * q) * (Parisi.Spatial.budget d (S + T) m *
        (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m)) := by
    unfold Parisi.oePinRate
    ring
  have hrhs : Parisi.Spatial.budget d (Parisi.oeExponent A S T) m * Parisi.Spatial.eta d *
      Parisi.Spatial.hMoment p d L i m =
      Parisi.Spatial.budget d (2 * (A:ℝ)^2) m *
        (Parisi.Spatial.budget d (S + T) m *
          (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m)) := by
    rw [hbud]
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_right h2q hprod

end Parisi.OddExpansion.Proofs
