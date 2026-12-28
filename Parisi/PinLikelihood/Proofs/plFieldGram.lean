module
public import Parisi.PinLikelihood.Statements.Images

namespace Parisi.PinLikelihood.Proofs

open Parisi Parisi.Local

private theorem fg_add_left (d : Dim) (L : Side) (j : Torus d L) (hLin : plLinRulesStatement) :
    ∀ x x' z : Features (Torus d L) → ℝ, lin (x + x') z = lin x z + lin x' z :=
  fun x x' z => (hLin (Features (Torus d L)) (Sum.inl j) x x' z 0).2.2.1

private theorem fg_add_right (d : Dim) (L : Side) (j : Torus d L) (hLin : plLinRulesStatement) :
    ∀ z x x' : Features (Torus d L) → ℝ, lin z (x + x') = lin z x + lin z x' :=
  fun z x x' => (hLin (Features (Torus d L)) (Sum.inl j) x x' z 0).2.2.2.1

private theorem fg_smul_left (d : Dim) (L : Side) (j : Torus d L) (hLin : plLinRulesStatement) :
    ∀ (a : ℝ) (x z : Features (Torus d L) → ℝ), lin (a • x) z = a * lin x z :=
  fun a x z => (hLin (Features (Torus d L)) (Sum.inl j) x x z a).2.2.2.2.1

private theorem fg_smul_right (d : Dim) (L : Side) (j : Torus d L) (hLin : plLinRulesStatement) :
    ∀ (a : ℝ) (z x : Features (Torus d L) → ℝ), lin z (a • x) = a * lin z x :=
  fun a z x => (hLin (Features (Torus d L)) (Sum.inl j) x x z a).2.2.2.2.2

private theorem fg_unit_left (d : Dim) (L : Side) (hLin : plLinRulesStatement) :
    ∀ (i : Features (Torus d L)) (z : Features (Torus d L) → ℝ), lin (plUnit i) z = z i :=
  fun i z => (hLin (Features (Torus d L)) i z z z 0).1

private theorem fg_unit_right (d : Dim) (L : Side) (hLin : plLinRulesStatement) :
    ∀ (i : Features (Torus d L)) (z : Features (Torus d L) → ℝ), lin z (plUnit i) = z i :=
  fun i z => (hLin (Features (Torus d L)) i z z z 0).2.1

private theorem fg_row_at_site {d : Dim} {L : Side} (p : Parameters)
    (B : Finset (Torus d L)) (y w : Torus d L) :
    plRow p B y (Sum.inl w) = 0 := rfl

private theorem fg_unit_self {d : Dim} {L : Side} (y : Torus d L) :
    plUnit (Sum.inl y : Features (Torus d L)) (Sum.inl y) = 1 := by
  simp [plUnit]

private theorem fg_unit_ne {d : Dim} {L : Side} {y w : Torus d L} (hyw : y ≠ w) :
    plUnit (Sum.inl w : Features (Torus d L)) (Sum.inl y) = 0 := by
  simp [plUnit, hyw]

private theorem fg_expand {d : Dim} {L : Side} (hLin : plLinRulesStatement) (p : Parameters)
    (B : Finset (Torus d L)) (y w : Torus d L) :
    lin (plTRows p B (.inl y)) (plTRows p B (.inl w)) =
      plUnit (Sum.inl w : Features (Torus d L)) (Sum.inl y) +
        (Real.sqrt p.γ)⁻¹ * (Real.sqrt p.γ)⁻¹ * lin (plRow p B y) (plRow p B w) := by
  show lin (plUnit (Sum.inl y : Features (Torus d L)) + (Real.sqrt p.γ)⁻¹ • plRow p B y)
    (plUnit (Sum.inl w : Features (Torus d L)) + (Real.sqrt p.γ)⁻¹ • plRow p B w) = _
  simp only [fg_add_left d L y hLin, fg_add_right d L y hLin, fg_smul_left d L y hLin,
    fg_smul_right d L y hLin]
  rw [fg_unit_left d L hLin (Sum.inl y) (plUnit (Sum.inl w)),
    fg_unit_left d L hLin (Sum.inl y) (plRow p B w),
    fg_unit_right d L hLin (Sum.inl w) (plRow p B y)]
  simp only [fg_row_at_site, mul_zero, zero_add, add_zero]
  ring

private theorem fg_rhs {d : Dim} {L : Side} (hLin : plLinRulesStatement) (p : Parameters)
    (B : Finset (Torus d L)) (y w : Torus d L) :
    lin (plRRows p B (.inl y)) (plRRows p B (.inl w)) =
      (plSlope p.γ (plV p B y))⁻¹ *
        ((plSlope p.γ (plV p B w))⁻¹ * plUnit (Sum.inl w : Features (Torus d L)) (Sum.inl y)) := by
  show lin ((plSlope p.γ (plV p B y))⁻¹ • plUnit (Sum.inl y : Features (Torus d L)))
    ((plSlope p.γ (plV p B w))⁻¹ • plUnit (Sum.inl w : Features (Torus d L))) = _
  simp only [fg_smul_left d L y hLin, fg_smul_right d L y hLin]
  rw [fg_unit_left d L hLin (Sum.inl y) (plUnit (Sum.inl w))]

public theorem plFieldGram : Parisi.plFieldGramStatement := by
  unfold Parisi.plFieldGramStatement
  intro hLin hGram hNonneg hScales p d L B y w
  by_cases hyw : y = w
  · rw [hyw]
    have hV : 0 ≤ plV p B w := hNonneg p d L B w
    obtain ⟨-, -, -, -, hs2, -⟩ := hScales p.γ (plV p B w) p.hγ hV
    have hcc : (Real.sqrt p.γ)⁻¹ * (Real.sqrt p.γ)⁻¹ = p.γ⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt p.hγ.le]
    have hss : (plSlope p.γ (plV p B w))⁻¹ * ((plSlope p.γ (plV p B w))⁻¹ * 1) =
        (p.γ + plV p B w) / p.γ := by
      rw [mul_one, ← mul_inv, ← sq, hs2, inv_div]
    have hG : lin (plRow p B w) (plRow p B w) = plV p B w := by
      rw [hGram p d L B w w]
      simp
    rw [fg_expand hLin p B w w, fg_rhs hLin p B w w, fg_unit_self, hG, hcc, hss, add_div,
      div_self p.hγ.ne']
    ring
  · have hG : lin (plRow p B y) (plRow p B w) = 0 := by
      rw [hGram p d L B y w]
      simp [hyw]
    rw [fg_expand hLin p B y w, fg_rhs hLin p B y w, hG, fg_unit_ne hyw]
    ring

end Parisi.PinLikelihood.Proofs
