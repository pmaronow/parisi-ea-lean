module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

private lemma card_axis_pos (d : Parisi.Dim) : 0 < Fintype.card (Parisi.Axis d) := by
  rw [Fintype.card_fin]
  exact PNat.pos d

private lemma abs_mean_le_one {V : Type} [Fintype V] (a : V → ℝ) (h : ∀ x, |a x| ≤ 1)
    (hV : 0 < Fintype.card V) : |Parisi.mean a| ≤ 1 := by
  unfold Parisi.mean
  have hc : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  rw [abs_div, abs_of_pos hc, div_le_one hc]
  calc |∑ x, a x| ≤ ∑ x, |a x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : V, (1 : ℝ) := Finset.sum_le_sum fun x _ => h x
    _ = (Fintype.card V : ℝ) := by simp

private lemma lam_zero_eq_one (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.Spatial.lam (0 : Parisi.Torus d L) = 1 := by
  unfold Parisi.Spatial.lam Parisi.mean
  have h0 : ∀ i : Parisi.Axis d, (ZMod.stdAddChar ((0 : Parisi.Torus d L) i)).re = 1 := by
    intro i
    simp
  have hc : (Fintype.card (Parisi.Axis d) : ℝ) ≠ 0 := by
    exact_mod_cast (card_axis_pos d).ne'
  simp only [h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hc

public theorem TSLamMean : Parisi.TSLamMeanStatement := by
  unfold Parisi.TSLamMeanStatement Parisi.TSLamStatement
  intro hcos d L
  refine ⟨lam_zero_eq_one d L, fun k => ?_⟩
  unfold Parisi.Spatial.lam
  exact abs_mean_le_one _ (fun i => hcos L (k i)) (card_axis_pos d)

end Parisi.TorusSpectrum.Proofs
