-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements
public import Parisi.Vendor.Scalar.SKMB.FourPapersCommon.AllFieldMinimizer
public import Parisi.Vendor.Scalar.SKMB.FRSB.ConstantMassEvolution

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.ADAPT

open MeasureTheory

theorem assembly
    (hWeak : PotentialWeakContinuity)
    (hSupport : TrialGridFiniteSupport)
    (hCDF : TrialGridCellCDF)
    (hShift : ShiftedColeHopfStep)
    (hRecursion : GridRecursionFromCells)
    (hMidpoint : DonorMidpoint) :
    SpinGlass.Internal.FixedFieldParisiStrict ∧
      ∀ t : ℝ, 0 < t → ∃ U, SpinGlass.IsFixedFieldGridExtension t U := by
  let V (t : ℝ) (η : OrderParameter) (q x : ℝ) : ℝ :=
    Real.log 2 + Paper.parisiPotential (Real.sqrt t) (η : Paper.ParisiMeasure) (q, x)
  have hExtension (t : ℝ) (ht : 0 < t) :
      IsFixedFieldGridExtension t (fun η x => V t η 0 x) := by
    refine ⟨fun x => continuous_const.add (hWeak (Real.sqrt t) x), ?_⟩
    intro η levels hGrid x
    have hβ : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hFinite := hSupport η levels hGrid
    refine congrFun (hRecursion t ht.le η levels (V t η) hGrid ?_ ?_) x
    · intro y
      change Real.log 2 + Paper.parisiPotential (Real.sqrt t) η (1, y) = _
      rw [Paper.parisiPotential_terminal, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (Real.cosh_pos y).ne']
    · intro earlier q r tail hLevels hq hqr hr
      have hCellGrid : IsTrialGrid η (earlier ++ q :: r :: tail) := by
        rw [hLevels]
        exact hGrid
      let f : ℝ → ℝ := fun y => Paper.parisiPotential (Real.sqrt t) η (r, y)
      have hGrowth : ColeHopfFoundation.ProbabilityTheory.HasLinearGrowth f :=
        FRSB.parisiPotential_hasLinearGrowth (Real.sqrt t) η r ⟨hq.trans hqr.le, hr⟩
      have hMeasurable : Measurable f :=
        ((Paper.continuous_parisiPotential (Real.sqrt t) η).comp
          (continuous_const.prodMk continuous_id)).measurable
      have hMass : 0 ≤ cumulative η q := Paper.parisiCDF_nonneg η q
      funext y
      have hCell := FRSB.parisiPotential_coleHopf_of_finite_support (Real.sqrt t) hβ η
        hFinite hq hqr hr (hCDF η earlier q r tail hCellGrid) y
      rw [Real.sq_sqrt ht.le] at hCell
      change Real.log 2 + Paper.parisiPotential (Real.sqrt t) η (q, y) =
        scalarGaussianTilt (cumulative η q) (t * (r - q)).toNNReal
          (fun z => Real.log 2 + f z) y
      rw [hShift _ _ f hMass hGrowth hMeasurable y]
      exact congrArg (Real.log 2 + ·) hCell
  refine ⟨?_, fun t ht => ⟨fun η x => V t η 0 x, hExtension t ht⟩⟩
  intro t ht U hU μ ν hne x
  rw [fixedFieldGridExtension_unique hU (hExtension t ht)]
  change Real.log 2 + Paper.parisiPotential (Real.sqrt t) (parisiMidpoint μ ν) (0, x) <
    ((Real.log 2 + Paper.parisiPotential (Real.sqrt t) μ (0, x)) +
      (Real.log 2 + Paper.parisiPotential (Real.sqrt t) ν (0, x))) / 2
  rw [hMidpoint μ ν]
  have hStrict := FourPapersCommon.parisiPotential_initial_mix_lt_allFields (Real.sqrt t) x
    (Real.sqrt_pos.2 ht).ne' μ ν hne (1 / 2) (by constructor <;> norm_num)
  linarith only [hStrict]

end SpinGlass.BP.ADAPT
