-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GVD.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz

@[expose] public section

namespace SpinGlass.W.GVD030

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

private local instance : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

section Terminal

variable {V : Type} [Fintype V]

theorem finitePartition_zero_bonds (x : V → ℝ) :
    SpinGlass.finitePartition (Sum.elim (fun _ : SpinGlass.Bond V ↦ (0 : ℝ)) x) =
      ∏ i, (2 * Real.cosh (x i)) := by
  classical
  unfold SpinGlass.finitePartition
  have hexp : ∀ σ : SpinGlass.Config V,
      SpinGlass.finiteExponent (Sum.elim (fun _ : SpinGlass.Bond V ↦ (0 : ℝ)) x) σ =
        ∑ i, x i * SpinGlass.spin σ i := by
    intro σ
    simp [SpinGlass.finiteExponent, SpinGlass.fieldValue]
  simp_rw [hexp, Real.exp_sum]
  let g : V → Bool → ℝ := fun i b ↦ Real.exp (x i * (if b then 1 else -1))
  have hconf : ∀ σ : SpinGlass.Config V,
      ∏ i, Real.exp (x i * SpinGlass.spin σ i) = ∏ i, g i (σ i) := by
    intro σ
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [g, SpinGlass.spin]
  simp_rw [hconf]
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [g, Fintype.sum_bool, Real.cosh_eq, ite_true, Bool.false_eq_true, ite_false,
    mul_one, mul_neg_one]
  ring

end Terminal

section Heat

variable {V : Type} [Fintype V]

theorem gridHeat_sum (ρ : ℝ) (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (x : V → ℝ) :
    SpinGlass.gridHeat ρ (fun y ↦ ∑ i, g (y i)) x =
      ∑ i, ∫ t, g (x i + Real.sqrt ρ * t) ∂SpinGlass.standardNormal := by
  have hint : ∀ i ∈ (Finset.univ : Finset V),
      Integrable (fun z : V → ℝ ↦ g (x i + Real.sqrt ρ * z i))
        (Measure.pi fun _ : V ↦ SpinGlass.standardNormal) := fun i _ ↦
    integrable_comp_eval (μ := fun _ : V ↦ SpinGlass.standardNormal) (i := i)
      (f := fun t ↦ g (x i + Real.sqrt ρ * t))
      (SpinGlass.integrable_gaussianShift_of_lipschitzWith_one hg (Real.sqrt ρ) (x i))
  unfold SpinGlass.gridHeat SpinGlass.standardGaussianVector
  dsimp only
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_comp_eval (μ := fun _ : V ↦ SpinGlass.standardNormal) (i := i)
    (f := fun t ↦ g (x i + Real.sqrt ρ * t))
    (hg.continuous.comp (by fun_prop)).aestronglyMeasurable

theorem gridHeat_exp_sum (ρ a : ℝ) (g : ℝ → ℝ) (x : V → ℝ) :
    SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * ∑ i, g (y i))) x =
      ∏ i, ∫ t, Real.exp (a * g (x i + Real.sqrt ρ * t)) ∂SpinGlass.standardNormal := by
  unfold SpinGlass.gridHeat SpinGlass.standardGaussianVector
  dsimp only
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i t ↦ Real.exp (a * g (x i + Real.sqrt ρ * t)))

theorem integral_exp_site_pos (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (a s x : ℝ) (ha : 0 < a) :
    0 < ∫ t, Real.exp (a * g (x + s * t)) ∂SpinGlass.standardNormal :=
  integral_exp_pos (SpinGlass.integrable_exp_gaussianShift_of_lipschitzWith_one hg a s x ha.le)

end Heat

section Induction

variable {V : Type} [Fintype V]

private theorem finiteGridValue_terminal_eq (c : ℝ) (ν : SpinGlass.OrderParameter) (x : V → ℝ) :
    SpinGlass.finiteGridValue (V := V) (fun _ ↦ 0) c ν [] x =
      Real.log (SpinGlass.finitePartition (Sum.elim (fun _ : SpinGlass.Bond V ↦ (0 : ℝ)) x)) :=
  rfl

private theorem finiteGridValue_terminal_single (c : ℝ) (ν : SpinGlass.OrderParameter) (q : ℝ)
    (x : V → ℝ) :
    SpinGlass.finiteGridValue (V := V) (fun _ ↦ 0) c ν [q] x =
      Real.log (SpinGlass.finitePartition (Sum.elim (fun _ : SpinGlass.Bond V ↦ (0 : ℝ)) x)) :=
  rfl

private theorem finiteGridValue_zero_bonds_terminal (c : ℝ) (ν : SpinGlass.OrderParameter)
    (levels : List ℝ) (h : ∀ (q r : ℝ) (L : List ℝ), levels ≠ q :: r :: L) (x : V → ℝ) :
    SpinGlass.finiteGridValue (V := V) (fun _ ↦ 0) c ν levels x =
      ∑ i, SpinGlass.gridValue c ν levels (x i) := by
  rcases levels with _ | ⟨q, _ | ⟨r, L⟩⟩
  · rw [finiteGridValue_terminal_eq, finitePartition_zero_bonds,
      Real.log_prod (fun i _ ↦ (mul_pos two_pos (Real.cosh_pos _)).ne')]
    rfl
  · rw [finiteGridValue_terminal_single, finitePartition_zero_bonds,
      Real.log_prod (fun i _ ↦ (mul_pos two_pos (Real.cosh_pos _)).ne')]
    rfl
  · exact absurd rfl (h q r L)

theorem finiteGridValue_zero_bonds (c : ℝ) (ν : SpinGlass.OrderParameter) (levels : List ℝ) :
    ∀ x : V → ℝ, SpinGlass.finiteGridValue (V := V) (fun _ ↦ 0) c ν levels x =
      ∑ i, SpinGlass.gridValue c ν levels (x i) := by
  induction levels with
  | nil =>
    intro x
    exact finiteGridValue_zero_bonds_terminal c ν [] (fun q r L h ↦ by simp at h) x
  | cons q t ih =>
    cases t with
    | nil =>
      intro x
      exact finiteGridValue_zero_bonds_terminal c ν [q] (fun q' r L h ↦ by simp at h) x
    | cons r L =>
      intro x
      rw [SpinGlass.finiteGridValue]
      rw [show SpinGlass.finiteGridValue (V := V) (fun _ ↦ 0) c ν (r :: L) =
          fun y ↦ ∑ i, SpinGlass.gridValue c ν (r :: L) (y i) from funext ih]
      dsimp only
      simp only [SpinGlass.gridValue]
      by_cases ha : 0 < SpinGlass.cumulative ν q
      · simp only [ha, ite_true]
        have hpos : ∀ i ∈ (Finset.univ : Finset V),
            (∫ t, Real.exp (SpinGlass.cumulative ν q *
              SpinGlass.gridValue c ν (r :: L) (x i + Real.sqrt (c * (r - q)) * t))
                ∂SpinGlass.standardNormal) ≠ 0 := fun i _ ↦
          (integral_exp_site_pos _ (SpinGlass.lipschitzWith_one_gridValue c ν (r :: L))
            _ _ _ ha).ne'
        rw [gridHeat_exp_sum _ _ (SpinGlass.gridValue c ν (r :: L)), Real.log_prod hpos,
          Finset.mul_sum]
      · simp only [ha, ite_false]
        rw [gridHeat_sum _ _ (SpinGlass.lipschitzWith_one_gridValue c ν (r :: L))]

end Induction

theorem main : SpinGlass.BP.GVD.ZeroBondFactorization := by
  intro V _ c _ ν levels x
  exact finiteGridValue_zero_bonds c ν levels x

end

end SpinGlass.W.GVD030
