module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

private theorem psMean_sq_add_psVar_eq {I S : Type} [Fintype I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I) :
    Parisi.psMean A w z j ^ 2 + Parisi.psVar A w z j
      = Parisi.psRaw A w z j 2 / Parisi.psZ A w z := by
  unfold Parisi.psVar
  ring

private theorem psRaw_sum_le {I S : Type} [Fintype I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (M : Finset I) (D : ℝ)
    (hw : Parisi.psBase w) (hE : ∀ h, Parisi.psEnergy M (A h) ≤ D) :
    ∑ j ∈ M, Parisi.psRaw A w z j 2 ≤ Parisi.psZ A w z * D := by
  have hc : ∀ h, 0 ≤ w h * Real.exp (Parisi.Local.lin (A h) z) := fun h =>
    mul_nonneg (hw.1 h) (Real.exp_pos _).le
  calc ∑ j ∈ M, Parisi.psRaw A w z j 2
      = ∑ j ∈ M, ∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * A h j ^ 2 :=
        Finset.sum_congr rfl fun j _ => rfl
    _ = ∑ h, ∑ j ∈ M, (w h * Real.exp (Parisi.Local.lin (A h) z)) * A h j ^ 2 :=
        Finset.sum_comm
    _ = ∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * Parisi.psEnergy M (A h) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        unfold Parisi.psEnergy
        rw [Finset.mul_sum]
    _ ≤ ∑ h, (w h * Real.exp (Parisi.Local.lin (A h) z)) * D :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hE h) (hc h)
    _ = Parisi.psZ A w z * D := by
        unfold Parisi.psZ
        rw [Finset.sum_mul]

private theorem psMeanVar_sum_le {I S : Type} [Fintype I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (M : Finset I) (D : ℝ)
    (hw : Parisi.psBase w) (hE : ∀ h, Parisi.psEnergy M (A h) ≤ D)
    (hZ : 0 < Parisi.psZ A w z) :
    ∑ j ∈ M, (Parisi.psMean A w z j ^ 2 + Parisi.psVar A w z j) ≤ D := by
  have h1 : ∑ j ∈ M, (Parisi.psMean A w z j ^ 2 + Parisi.psVar A w z j)
      = (∑ j ∈ M, Parisi.psRaw A w z j 2) / Parisi.psZ A w z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => psMean_sq_add_psVar_eq A w z j
  have h2 := psRaw_sum_le A w z M D hw hE
  rw [h1, div_le_iff₀ hZ]
  linarith [h2, mul_comm D (Parisi.psZ A w z)]

public theorem PsSumVariance : Parisi.PsSumVarianceStatement := by
  intro hpos hvar I S _ _ A w M D hw hE z
  have hZ : 0 < Parisi.psZ A w z := hpos I S A w hw z
  have hvarNonneg : ∀ j ∈ M, 0 ≤ Parisi.psVar A w z j := fun j _ => hvar hpos I S A w hw z j
  have hsumAbs : ∑ j ∈ M, |Parisi.psVar A w z j| = ∑ j ∈ M, Parisi.psVar A w z j :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (hvarNonneg j hj)
  have hkey := psMeanVar_sum_le A w z M D hw hE hZ
  have hsplit : ∑ j ∈ M, (Parisi.psMean A w z j ^ 2 + Parisi.psVar A w z j)
      = ∑ j ∈ M, Parisi.psMean A w z j ^ 2 + ∑ j ∈ M, Parisi.psVar A w z j :=
    Finset.sum_add_distrib
  have hm : 0 ≤ ∑ j ∈ M, Parisi.psMean A w z j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hv : 0 ≤ ∑ j ∈ M, Parisi.psVar A w z j := Finset.sum_nonneg hvarNonneg
  refine ⟨?_, ?_⟩
  · show ∑ j ∈ M, Parisi.psMean A w z j ^ 2 ≤ D
    linarith
  · rw [hsumAbs]
    linarith

end Parisi.PinSeries.Proofs
