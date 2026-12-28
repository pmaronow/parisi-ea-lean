module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs
open Parisi Parisi.Local

private lemma sum_center_sq {S : Type} [Fintype S] (q x : S → ℝ) (m : ℝ) :
    ∑ h, q h * (x h - m) ^ 2 =
      ∑ h, q h * x h ^ 2 - 2 * m * ∑ h, q h * x h + m ^ 2 * ∑ h, q h := by
  have e : ∀ h, q h * (x h - m) ^ 2 = q h * x h ^ 2 - 2 * m * (q h * x h) + m ^ 2 * q h :=
    fun h => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma frac_nonneg (S2 S1 Z : ℝ) (hZ : 0 < Z)
    (h : 0 ≤ S2 - 2 * (S1 / Z) * S1 + (S1 / Z) ^ 2 * Z) :
    0 ≤ S2 / Z - (S1 / Z) ^ 2 := by
  have hne : Z ≠ 0 := hZ.ne'
  have e : S2 / Z - (S1 / Z) ^ 2 = (S2 - 2 * (S1 / Z) * S1 + (S1 / Z) ^ 2 * Z) / Z := by
    field_simp
    ring
  rw [e]
  exact div_nonneg h hZ.le

private lemma var_nonneg_of {S : Type} [Fintype S] (q x : S → ℝ) (hq : ∀ h, 0 ≤ q h)
    (hZ : 0 < ∑ h, q h) :
    0 ≤ (∑ h, q h * x h ^ 2) / (∑ h, q h) - ((∑ h, q h * x h) / (∑ h, q h)) ^ 2 := by
  apply frac_nonneg _ _ _ hZ
  have hs : 0 ≤ ∑ h, q h * (x h - (∑ h, q h * x h) / (∑ h, q h)) ^ 2 :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (hq h) (sq_nonneg _))
  rw [sum_center_sq q x] at hs
  exact hs

public theorem PsVariance : Parisi.PsVarianceStatement := by
  intro hZpos I S _ _ A w hw z j
  have hZ : 0 < ∑ h, w h * Real.exp (Parisi.Local.lin (A h) z) := hZpos I S A w hw z
  obtain ⟨hw0, _⟩ := hw
  have hq : ∀ h, 0 ≤ w h * Real.exp (Parisi.Local.lin (A h) z) :=
    fun h => mul_nonneg (hw0 h) (Real.exp_pos _).le
  have key := var_nonneg_of (fun h => w h * Real.exp (Parisi.Local.lin (A h) z))
    (fun h => A h j) hq hZ
  unfold psVar psMean psRaw psZ
  simp only [pow_one]
  exact key

end Parisi.PinSeries.Proofs
