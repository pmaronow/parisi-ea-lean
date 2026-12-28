module
public import Parisi.PinLikelihood.Statements.Images

namespace Parisi.PinLikelihood.Proofs

open Parisi Parisi.Local Parisi.Spatial

public theorem plMixedGram : Parisi.plMixedGramStatement := by
  unfold Parisi.plMixedGramStatement
  intro hLin hSupp p d L B y e
  unfold Parisi.plLinRulesStatement at hLin
  unfold Parisi.plRowSupportStatement at hSupp

  have A1 : ∀ (i : Features (Torus d L)) (x : Features (Torus d L) → ℝ),
      lin (plUnit i) x = x i :=
    fun i x => (hLin (Features (Torus d L)) i x 0 0 0).1
  have A2 : ∀ (i : Features (Torus d L)) (x : Features (Torus d L) → ℝ),
      lin x (plUnit i) = x i :=
    fun i x => (hLin (Features (Torus d L)) i x 0 0 0).2.1
  have A3 : ∀ (x w z : Features (Torus d L) → ℝ),
      lin (x + w) z = lin x z + lin w z :=
    fun x w z => (hLin (Features (Torus d L)) (Sum.inl y) x w z 0).2.2.1
  have A5 : ∀ (a : ℝ) (x z : Features (Torus d L) → ℝ),
      lin (a • x) z = a * lin x z :=
    fun a x z => (hLin (Features (Torus d L)) (Sum.inl y) x 0 z a).2.2.2.2.1
  have A6 : ∀ (a : ℝ) (x z : Features (Torus d L) → ℝ),
      lin z (a • x) = a * lin z x :=
    fun a x z => (hLin (Features (Torus d L)) (Sum.inl y) x 0 z a).2.2.2.2.2

  have hR : lin (plRRows p B (Sum.inl y)) (plRRows p B (Sum.inr e)) = 0 := by
    show lin ((plSlope p.γ (plV p B y))⁻¹ • plUnit (Sum.inl y))
      (plKeep B e • plUnit (Sum.inr e)) = 0
    rw [A5, A1]
    simp [plUnit]

  have hz : plKeep B e * plRow p B y (Sum.inr e) = 0 := by
    by_cases h : Sum.inr e ∈ incident B
    · simp [plKeep, h]
    · have hr : plRow p B y (Sum.inr e) = 0 := hSupp p d L B y (Sum.inr e) h
      rw [hr, mul_zero]
  have hL : lin (plTRows p B (Sum.inl y)) (plTRows p B (Sum.inr e)) = 0 := by
    show lin (plUnit (Sum.inl y) + (Real.sqrt p.γ)⁻¹ • plRow p B y)
      (plKeep B e • plUnit (Sum.inr e)) = 0
    rw [A3, A1, A5, A6, A2, hz, mul_zero]
    simp [plUnit]
  rw [hL, hR]

end Parisi.PinLikelihood.Proofs
