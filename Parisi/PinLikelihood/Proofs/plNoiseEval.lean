module
public import Parisi.PinLikelihood.Statements.Images

namespace Parisi.PinLikelihood.Proofs

open scoped Classical
open Parisi
open Parisi.Local

private theorem lin_add_first {I : Type} [Fintype I] (hr : plLinRulesStatement) (j : I)
    {x y z : I → ℝ} : lin (x + y) z = lin x z + lin y z :=
  (hr I j x y z 0).2.2.1

private theorem lin_smul_first {I : Type} [Fintype I] (hr : plLinRulesStatement) (j : I)
    {x z : I → ℝ} {a : ℝ} : lin (a • x) z = a * lin x z :=
  (hr I j x x z a).2.2.2.2.1

private theorem lin_unit_first {I : Type} [Fintype I] (hr : plLinRulesStatement) (j : I)
    {z : I → ℝ} : lin (plUnit j) z = z j :=
  (hr I j z z z 0).1

private theorem tRows_eval (hr : plLinRulesStatement) (p : Parameters) (d : Dim) (L : Side)
    (B : Finset (Torus d L)) (z : Noise (Torus d L)) (i : Features (Torus d L)) :
    lin (plTRows p B i) z = plT p B z i := by
  cases i with
  | inl y =>
    show lin (plUnit (Sum.inl y) + (Real.sqrt p.γ)⁻¹ • plRow p B y) z =
      z (Sum.inl y) + (Real.sqrt p.γ)⁻¹ * lin (plRow p B y) z
    rw [lin_add_first (I := Features (Torus d L)) hr (Sum.inl y),
      lin_smul_first (I := Features (Torus d L)) hr (Sum.inl y),
      lin_unit_first (I := Features (Torus d L)) hr (Sum.inl y)]
  | inr e =>
    show lin (plKeep B e • plUnit (Sum.inr e)) z = plKeep B e * z (Sum.inr e)
    rw [lin_smul_first (I := Features (Torus d L)) hr (Sum.inr e),
      lin_unit_first (I := Features (Torus d L)) hr (Sum.inr e)]

private theorem rRows_eval (hr : plLinRulesStatement) (p : Parameters) (d : Dim) (L : Side)
    (B : Finset (Torus d L)) (z : Noise (Torus d L)) (i : Features (Torus d L)) :
    lin (plRRows p B i) z = plR p B z i := by
  cases i with
  | inl y =>
    show lin ((plSlope p.γ (plV p B y))⁻¹ • plUnit (Sum.inl y)) z =
      (plSlope p.γ (plV p B y))⁻¹ * z (Sum.inl y)
    rw [lin_smul_first (I := Features (Torus d L)) hr (Sum.inl y),
      lin_unit_first (I := Features (Torus d L)) hr (Sum.inl y)]
  | inr e =>
    show lin (plKeep B e • plUnit (Sum.inr e)) z = plKeep B e * z (Sum.inr e)
    rw [lin_smul_first (I := Features (Torus d L)) hr (Sum.inr e),
      lin_unit_first (I := Features (Torus d L)) hr (Sum.inr e)]

public theorem plNoiseEval : Parisi.plNoiseEvalStatement := by
  unfold Parisi.plNoiseEvalStatement
  intro hr p d L B
  exact ⟨fun z i => tRows_eval hr p d L B z i, fun z i => rRows_eval hr p d L B z i⟩

end Parisi.PinLikelihood.Proofs
