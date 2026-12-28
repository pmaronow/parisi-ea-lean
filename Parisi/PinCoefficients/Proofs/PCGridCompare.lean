module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Parisi

private theorem amp_original_eq (d : Parisi.Dim) (L : Parisi.Side)
    (D : Finset (Parisi.Torus d L)) :
    Parisi.Spatial.amp d L .original D = Parisi.Spatial.amp d L .original ∅ := by
  funext x
  simp [Parisi.Spatial.amp]

private theorem removal_step (p : Parisi.Parameters) (R : ℝ) (d : Parisi.Dim)
    (L : Parisi.Side) (hR : Parisi.Spatial.removalBound p R d L) (hR0 : 0 ≤ R)
    (B : Finset (Parisi.Torus d L)) (T : Parisi.Spatial.DisorderTest d L) (M : ℝ)
    (hT : Parisi.PC.gridEnvelope T M) :
    |Parisi.Spatial.samples p .auxiliary ∅ ∅ T - Parisi.Spatial.samples p .auxiliary ∅ B T|
      ≤ R * (B.card : ℝ) * Parisi.Spatial.kappa d * M := by
  obtain ⟨hmeas, hfirst, -, hint, -, hI⟩ := hT
  have h : |Parisi.Spatial.samples p .auxiliary ∅ ∅ T - Parisi.Spatial.samples p .auxiliary ∅ B T|
      ≤ R * ((1:ℕ):ℝ) ^ 2 * (B.card : ℝ) * Parisi.Spatial.kappa d *
        ∫ z, Parisi.Spatial.envelope 1 T z ∂(Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure :=
    hR B 1 le_rfl T hmeas hfirst hint ∅ (Or.inl rfl)
  have hκ : 0 ≤ Parisi.Spatial.kappa d := (Real.exp_pos _).le
  have hc : 0 ≤ R * (B.card : ℝ) * Parisi.Spatial.kappa d :=
    mul_nonneg (mul_nonneg hR0 (Nat.cast_nonneg _)) hκ
  have hI' : (∫ z, Parisi.Spatial.envelope 1 T z ∂(Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure) ≤ M := hI
  have hstep := mul_le_mul_of_nonneg_left hI' hc
  have hrew : R * ((1:ℕ):ℝ) ^ 2 * (B.card : ℝ) * Parisi.Spatial.kappa d *
        (∫ z, Parisi.Spatial.envelope 1 T z ∂(Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure)
      = (R * (B.card : ℝ) * Parisi.Spatial.kappa d) *
        (∫ z, Parisi.Spatial.envelope 1 T z ∂(Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure) := by
    push_cast
    ring
  rw [hrew] at h
  exact le_trans h hstep

private theorem transfer_step (p : Parisi.Parameters) (C : ℝ) (d : Parisi.Dim)
    (L : Parisi.Side) (hC : Parisi.Spatial.singleTransfer p C d L) (hC0 : 0 ≤ C)
    (B : Finset (Parisi.Torus d L)) (T : Parisi.Spatial.DisorderTest d L) (M : ℝ)
    (hS : Parisi.PC.gridActive p B) (hN : Parisi.Spatial.ByNoise (Parisi.PC.gridSupport B) T)
    (hT : Parisi.PC.gridEnvelope T M) :
    |Parisi.Spatial.samples p .auxiliary ∅ ∅ T - Parisi.Spatial.samples p .original ∅ ∅ T|
      ≤ C * Real.rpow (Parisi.Spatial.kappa d) (1/4:ℝ) *
        Real.sqrt (5 * (d.val : ℝ) * (B.card : ℝ)) * M := by
  obtain ⟨hcard, hpos⟩ := hS
  obtain ⟨hmeas, hfirst, hsq2, -, hsqM, -⟩ := hT
  have h := hC (Parisi.PC.gridSupport B) T hmeas hfirst hN hpos hsq2
  have hcardR : ((Parisi.PC.gridSupport B).card : ℝ) ≤ 5 * (d.val : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hcard
  have hsqrt : Real.sqrt ((Parisi.PC.gridSupport B).card : ℝ) ≤
      Real.sqrt (5 * (d.val : ℝ) * (B.card : ℝ)) := Real.sqrt_le_sqrt hcardR
  have hκ : 0 ≤ Parisi.Spatial.kappa d := (Real.exp_pos _).le
  have hCr : 0 ≤ C * Real.rpow (Parisi.Spatial.kappa d) (1/4:ℝ) :=
    mul_nonneg hC0 (Real.rpow_nonneg hκ _)
  have hpart : C * Real.rpow (Parisi.Spatial.kappa d) (1/4:ℝ) *
      Real.sqrt ((Parisi.PC.gridSupport B).card : ℝ) ≤
      C * Real.rpow (Parisi.Spatial.kappa d) (1/4:ℝ) *
        Real.sqrt (5 * (d.val : ℝ) * (B.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hsqrt hCr
  exact le_trans h (mul_le_mul hpart hsqM (Real.sqrt_nonneg _)
    (mul_nonneg hCr (Real.sqrt_nonneg _)))

public theorem PCGridCompare : Parisi.PCGridCompareStatement := by
  intro p d L C R hC hR hST hRB B T M hS hN hT
  have hR0 : 0 ≤ R := hR.le
  have hC0 : 0 ≤ C := hC.le
  have hrem := removal_step p R d L hRB hR0 B T M hT
  have htr := transfer_step p C d L hST hC0 B T M hS hN hT
  have horig : Parisi.Spatial.samples p .original ∅ B T =
      Parisi.Spatial.samples p .original ∅ ∅ T := by
    unfold Parisi.Spatial.samples
    rw [amp_original_eq d L B]
  rw [horig]
  have habs := abs_sub_le (Parisi.Spatial.samples p .auxiliary ∅ B T)
    (Parisi.Spatial.samples p .auxiliary ∅ ∅ T) (Parisi.Spatial.samples p .original ∅ ∅ T)
  rw [abs_sub_comm (Parisi.Spatial.samples p .auxiliary ∅ B T)
    (Parisi.Spatial.samples p .auxiliary ∅ ∅ T)] at habs
  refine le_trans habs ?_
  refine le_trans (add_le_add hrem htr) (le_of_eq ?_)
  unfold Parisi.PC.gridRaw
  ring

end Parisi.PinCoefficients.Proofs
