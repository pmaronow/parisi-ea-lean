-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Principal
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace SpinGlass

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def IsFixedFieldGridExtension (t : ℝ) (U : OrderParameter → ℝ → ℝ) : Prop :=
  (∀ x, Continuous (fun η => U η x)) ∧
  ∀ η q, IsTrialGrid η q → ∀ x, U η x = gridValue t η q x

def parisiMidpoint (μ ν : OrderParameter) : OrderParameter := by
  let a := ENNReal.ofReal (1 / 2 : ℝ)
  refine ⟨a • (μ : Measure _) + a • (ν : Measure _), ⟨?_⟩⟩
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  dsimp [a]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  norm_num

structure ScalarGridResults (t : ℝ) (U : OrderParameter → ℝ → ℝ) : Prop where
  fixedField : IsFixedFieldGridExtension t U
  integrable : ∀ γ η, Integrable (fun z => U η (Real.sqrt γ * z)) standardNormal
  extension : ∀ γ, 0 ≤ γ → ∃! Φ, IsParisiFunctional t γ Φ
  average : ∀ γ Φ, 0 ≤ γ → IsParisiFunctional t γ Φ → ∀ η,
    Φ η = (∫ z, U η (Real.sqrt γ * z) ∂standardNormal) - t / 4 * (1 - overlapMoment η 2)
  attains : ∀ γ Φ, 0 ≤ γ → IsParisiFunctional t γ Φ → ∃ μ, IsParisiMinimizer Φ μ

def IsParisiPressure (P : ℝ → ℝ → ℝ) (μ : ℝ → ℝ → OrderParameter) : Prop :=
  ∀ t γ, 0 < t → 0 ≤ γ → ∃ Φ, IsParisiPair t γ Φ (μ t γ) ∧ P t γ = Φ (μ t γ)

namespace Internal

def FixedFieldParisiStrict : Prop :=
  ∀ t, 0 < t → ∀ U, IsFixedFieldGridExtension t U →
    ∀ μ ν : OrderParameter, μ ≠ ν → ∀ x,
      U (parisiMidpoint μ ν) x < (U μ x + U ν x) / 2

def coordinateDerivative {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  deriv (fun a => f (Function.update x i a)) (x i)

def coordinateHessian {n : ℕ} (V : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => coordinateDerivative (fun y => coordinateDerivative V y i) x j

def boltzmannLaw {n : ℕ} (V : (Fin n → ℝ) → ℝ) : Measure (Fin n → ℝ) :=
  let ρ := fun x => ENNReal.ofReal (Real.exp (-V x))
  (∫⁻ x, ρ x)⁻¹ • volume.withDensity ρ

def inverseHessianEnergy {n : ℕ} (V f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  let g := coordinateDerivative f x
  dotProduct g (Matrix.mulVec (coordinateHessian V x)⁻¹ g)

def InverseHessianVariance : Prop :=
  ∀ (n : ℕ) (V f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ 2 V → (∀ x, (coordinateHessian V x).PosDef) →
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) →
    (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) < ∞ →
    ContDiff ℝ 1 f → MemLp f 2 (boltzmannLaw V) → Integrable (inverseHessianEnergy V f) (boltzmannLaw V) →
    (∫ x, (f x) ^ 2 ∂boltzmannLaw V) - (∫ x, f x ∂boltzmannLaw V) ^ 2 ≤
      ∫ x, inverseHessianEnergy V f x ∂boltzmannLaw V

structure ExternalTheorems : Prop where
  inverseHessianVariance : InverseHessianVariance
  fixedFieldParisiStrict : FixedFieldParisiStrict

end Internal

private theorem midpoint_second_moment (μ ν : OrderParameter) :
    overlapMoment (parisiMidpoint μ ν) 2 = (overlapMoment μ 2 + overlapMoment ν 2) / 2 := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun x => (x : ℝ) ^ 2
  have hcont : Continuous f := continuous_subtype_val.pow 2
  have hint (η : OrderParameter) : Integrable f (η : Measure _) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  change (∫ x, f x ∂(ENNReal.ofReal (1 / 2 : ℝ) • (μ : Measure _) +
    ENNReal.ofReal (1 / 2 : ℝ) • (ν : Measure _))) = (overlapMoment μ 2 + overlapMoment ν 2) / 2
  rw [integral_add_measure ((hint μ).smul_measure ENNReal.ofReal_ne_top)
    ((hint ν).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  change 1 / 2 * overlapMoment μ 2 + 1 / 2 * overlapMoment ν 2 = _
  ring

theorem averagedParisi_midpoint_lt {t γ : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hgrid : ScalarGridResults t U) (hstrict : Internal.FixedFieldParisiStrict)
    {Φ : OrderParameter → ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (hΦ : IsParisiFunctional t γ Φ)
    {μ ν : OrderParameter} (hne : μ ≠ ν) :
    Φ (parisiMidpoint μ ν) < (Φ μ + Φ ν) / 2 := by
  let u (η : OrderParameter) (z : ℝ) := U η (Real.sqrt γ * z)
  let gap (z : ℝ) := (u μ z + u ν z) / 2 - u (parisiMidpoint μ ν) z
  have hg (z : ℝ) : 0 < gap z := sub_pos.mpr (hstrict t ht U hgrid.fixedField μ ν hne _)
  have hi (η : OrderParameter) : Integrable (u η) standardNormal := hgrid.integrable γ η
  have hgi : Integrable gap standardNormal := ((hi μ).add (hi ν)).div_const 2 |>.sub (hi _)
  have hpos : 0 < ∫ z, gap z ∂standardNormal := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hg z).le) hgi]
    have hs : Function.support gap = univ := Set.eq_univ_of_forall fun z => (hg z).ne'
    simp [hs, standardNormal]
  have heq : (∫ z, gap z ∂standardNormal) =
      ((∫ z, u μ z ∂standardNormal) + (∫ z, u ν z ∂standardNormal)) / 2 -
        ∫ z, u (parisiMidpoint μ ν) z ∂standardNormal := by
    let f : ℝ → ℝ := fun z => u μ z + u ν z
    have hfi : Integrable f standardNormal := (hi μ).add (hi ν)
    have hsum : (∫ z, f z ∂standardNormal) = _ := integral_add (hi μ) (hi ν)
    calc
      _ = (∫ z, f z / 2 ∂standardNormal) - ∫ z, u (parisiMidpoint μ ν) z ∂standardNormal :=
        integral_sub (hfi.div_const 2) (hi _)
      _ = _ := by rw [integral_div, hsum]
  rw [heq] at hpos
  rw [hgrid.average γ Φ hγ hΦ, hgrid.average γ Φ hγ hΦ, hgrid.average γ Φ hγ hΦ,
    midpoint_second_moment]
  change _ < _
  dsimp [u] at hpos
  linarith

theorem parisiPair_of_grid {t γ : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hgrid : ScalarGridResults t U) (hstrict : Internal.FixedFieldParisiStrict)
    (ht : 0 < t) (hγ : 0 ≤ γ) :
    ∃ Φ μ, IsParisiPair t γ Φ μ := by
  obtain ⟨Φ, hΦ, hΦuniq⟩ := hgrid.extension γ hγ
  obtain ⟨μ, hμ⟩ := hgrid.attains γ Φ hγ hΦ
  refine ⟨Φ, μ, fun Ψ => ⟨hΦuniq Ψ, fun h => h.symm ▸ hΦ⟩, fun ν => ?_⟩
  constructor
  · intro hν
    by_contra hp
    have heq : Φ ν = Φ μ := le_antisymm (hν μ) (hμ ν)
    have hlt := averagedParisi_midpoint_lt hgrid hstrict ht hγ hΦ hp
    have hle := hμ (parisiMidpoint ν μ)
    linarith
  · rintro rfl
    exact hμ

theorem parisiPressure_of_grid (hgrid : ∀ t, 0 < t → ∃ U, ScalarGridResults t U)
    (hstrict : Internal.FixedFieldParisiStrict) : ∃ P μ, IsParisiPressure P μ := by
  classical
  have h (t γ : ℝ) : ∃ Φ μ, 0 < t → 0 ≤ γ → IsParisiPair t γ Φ μ := by
    by_cases hdom : 0 < t ∧ 0 ≤ γ
    · obtain ⟨U, hU⟩ := hgrid t hdom.1
      obtain ⟨Φ, μ, hpair⟩ := parisiPair_of_grid hU hstrict hdom.1 hdom.2
      exact ⟨Φ, μ, fun _ _ => hpair⟩
    · let μ : OrderParameter := (Measure.dirac (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)).toProbabilityMeasure
      exact ⟨fun _ => 0, μ, fun ht hγ => (hdom ⟨ht, hγ⟩).elim⟩
  choose Φ μ hpair using h
  exact ⟨fun t γ => Φ t γ (μ t γ), μ, fun t γ ht hγ => ⟨Φ t γ, hpair t γ ht hγ, rfl⟩⟩

end
end SpinGlass
