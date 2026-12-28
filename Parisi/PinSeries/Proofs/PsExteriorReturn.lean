module
public import Parisi.PinSeries.Statements.Comparison

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private theorem pinExteriorChain (E P F X H : ℝ) (hE : 0 ≤ E) (hcost : E * E ≤ P)
    (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hf1 : F ≤ E * X) (hf2 : X ≤ E * F) (hh1 : H ≤ E * X) (hh2 : X ≤ E * H) :
    F ≤ P * H ∧ H ≤ P * F := by
  constructor
  · calc F ≤ E * X := hf1
      _ ≤ E * (E * H) := mul_le_mul_of_nonneg_left hh2 hE
      _ = (E * E) * H := (mul_assoc E E H).symm
      _ ≤ P * H := mul_le_mul_of_nonneg_right hcost hH
  · calc H ≤ E * X := hh1
      _ ≤ E * (E * F) := mul_le_mul_of_nonneg_left hf2 hE
      _ = (E * E) * F := (mul_assoc E E F).symm
      _ ≤ P * F := mul_le_mul_of_nonneg_right hcost hF

public theorem PsExteriorReturn : Parisi.PsExteriorReturnStatement := by
  unfold Parisi.PsExteriorReturnStatement
  intro hCost p _ _ I _ _ G M B n U hel hinit μ f h c hf hh

  have hU : ∀ σ, 0 ≤ U σ := hel.2.1

  have hkey : ∀ z : I → ℝ,
      Parisi.psEval (Parisi.pinned (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) B) U =
        Parisi.psEval (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) U :=
    fun z => (hinit z).2 n U hel
  have hposG : ∀ z : I → ℝ, 0 ≤ f z := fun z => by
    show (0:ℝ) ≤ Parisi.psEval (G z) U
    unfold Parisi.psEval
    exact MeasureTheory.integral_nonneg fun σ => hU σ
  have hposP : ∀ z : I → ℝ, 0 ≤ h z := fun z => by
    show (0:ℝ) ≤ Parisi.psEval (Parisi.pinned (G z) B) U
    unfold Parisi.psEval
    exact MeasureTheory.integral_nonneg fun σ => hU σ

  obtain ⟨-, -, hf1, hf2⟩ := hf
  obtain ⟨-, -, hh1, hh2⟩ := hh
  have hhf : (∫ z, h (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ) =
      ∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ := by
    congr 1
    funext z
    exact hkey z
  have hf1' : (∫ z, f z ∂μ) ≤
      Real.exp c * ∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ := hf1
  have hf2' : (∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ) ≤
      Real.exp c * ∫ z, f z ∂μ := hf2
  have hh1' : (∫ z, h z ∂μ) ≤
      Real.exp c * ∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ := by
    rw [← hhf]
    exact hh1
  have hh2' : (∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ) ≤
      Real.exp c * ∫ z, h z ∂μ := by
    rw [← hhf]
    exact hh2

  have hcost : Real.exp c * Real.exp c ≤ Parisi.Spatial.pinCost (Parisi.psC p) B.card n 0 := by
    have h0 : Real.exp (Parisi.psFactor n 0 (Parisi.psD p B.card)) *
        ((((2:ℝ) ^ B.card)⁻¹) ^ (-(0:ℝ))) *
        Real.exp (Parisi.psFactor n 0 (Parisi.psD p B.card)) ≤
          Parisi.Spatial.pinCost (Parisi.psC p) B.card n 0 :=
      hCost p B.card n 0 le_rfl
    rw [neg_zero, Real.rpow_zero, mul_one] at h0
    exact h0
  have hP : (0:ℝ) < Parisi.Spatial.pinCost (Parisi.psC p) B.card n 0 := Real.exp_pos _
  have hE : 0 ≤ Real.exp c := (Real.exp_pos c).le
  have hF : 0 ≤ ∫ z, f z ∂μ := MeasureTheory.integral_nonneg fun z => hposG z
  have hH : 0 ≤ ∫ z, h z ∂μ := MeasureTheory.integral_nonneg fun z => hposP z
  obtain ⟨k1, k2⟩ := pinExteriorChain (Real.exp c) _ _ _ _ hE hcost hF hH hf1' hf2' hh1' hh2'
  refine ⟨?_, ?_⟩
  · exact (inv_mul_le_iff₀ hP).2 k1
  · exact k2

end Parisi.PinSeries.Proofs
