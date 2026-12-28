module
public import Parisi.ParisiMinimum.Statements.Grid

namespace Parisi.ParisiMinimum.Proofs

open MeasureTheory

private noncomputable def gridStep (p : Parisi.Parameters) (ν : Parisi.OrderLaw) (q : Parisi.UnitQ)
    (z : ℝ × (ℝ → ℝ)) : ℝ × (ℝ → ℝ) :=
  (q.val, Parisi.smooth (ν.toMeasure.real (Set.Iic q)) (p.t * (z.1 - q.val)) z.2)

private theorem gridPhi_eq (p : Parisi.Parameters) (ν : Parisi.OrderLaw) (g : List Parisi.UnitQ) :
    Parisi.gridPhi p ν g =
      Parisi.smooth 0 (p.t * (g.foldr (gridStep p ν) (1, fun x => Real.log (2 * Real.cosh x))).1)
        (g.foldr (gridStep p ν) (1, fun x => Real.log (2 * Real.cosh x))).2 :=
  rfl

private theorem smooth_zero_var (θ : ℝ) (f : ℝ → ℝ) : Parisi.smooth θ 0 f = f := by
  have hprob : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  funext h
  unfold Parisi.smooth
  split_ifs with hθ
  · simp [Real.sqrt_zero]
  · have h1 : ∫ z, Real.exp (θ * f (h + Real.sqrt 0 * z)) ∂Parisi.standard = Real.exp (θ * f h) := by
      simp [Real.sqrt_zero]
    rw [h1, Real.log_exp, mul_div_cancel_left₀ _ hθ]

private theorem cumulative_eq (η : Parisi.OrderLaw) (a : Parisi.UnitQ) :
    SpinGlass.cumulative η a.val = η.toMeasure.real (Set.Iic a) :=
  rfl

private theorem smooth_gridValue_cons (t : ℝ) (η : Parisi.OrderLaw) (a : Parisi.UnitQ)
    (r : ℝ) (L : List ℝ) (x : ℝ) :
    Parisi.smooth (η.toMeasure.real (Set.Iic a)) (t * (r - a.val))
        (SpinGlass.gridValue t η (r :: L)) x
      = SpinGlass.gridValue t η (a.val :: r :: L) x := by
  have hnn : 0 ≤ η.toMeasure.real (Set.Iic a) := measureReal_nonneg
  have hg : SpinGlass.gridValue t η (a.val :: r :: L) x =
      (if 0 < η.toMeasure.real (Set.Iic a) then
        (η.toMeasure.real (Set.Iic a))⁻¹ * Real.log
          (∫ z, Real.exp (η.toMeasure.real (Set.Iic a) *
            SpinGlass.gridValue t η (r :: L) (x + Real.sqrt (t * (r - a.val)) * z))
            ∂Parisi.standard)
      else ∫ z, SpinGlass.gridValue t η (r :: L) (x + Real.sqrt (t * (r - a.val)) * z)
            ∂Parisi.standard) :=
    rfl
  rw [hg]
  unfold Parisi.smooth
  generalize η.toMeasure.real (Set.Iic a) = m at hnn ⊢
  by_cases h0 : m = 0
  · subst h0
    simp
  · have hpos : 0 < m := lt_of_le_of_ne hnn (Ne.symm h0)
    simp [h0, hpos, div_eq_inv_mul]

private theorem foldr_eq_gridValue (p : Parisi.Parameters) (ν : Parisi.OrderLaw)
    (tail : List Parisi.UnitQ) :
    ∀ q : Parisi.UnitQ, ((q :: tail).map Subtype.val).getLast? = some 1 →
      (q :: tail).foldr (gridStep p ν) (1, fun x => Real.log (2 * Real.cosh x)) =
        (q.val, SpinGlass.gridValue p.t ν ((q :: tail).map Subtype.val)) := by
  induction tail with
  | nil =>
    intro q hq
    have hq1 : q.val = 1 := by simpa using hq
    have hz : p.t * (1 - q.val) = 0 := by
      rw [hq1, sub_self, mul_zero]
    have hg1 : SpinGlass.gridValue p.t ν [q.val] = fun x => Real.log (2 * Real.cosh x) := rfl
    simp only [List.foldr_cons, List.foldr_nil, List.map_cons, List.map_nil, gridStep]
    rw [hz, smooth_zero_var, hg1]
  | cons r rest ih =>
    intro q hq
    have hr : ((r :: rest).map Subtype.val).getLast? = some 1 := by
      simpa using hq
    rw [List.foldr_cons, ih r hr]
    simp only [gridStep, List.map_cons]
    congr 1
    funext x
    exact smooth_gridValue_cons p.t ν q r.val (rest.map Subtype.val) x

public theorem GridMatch : Parisi.ParisiMinimum.GridMatchStatement := by
  intro p ν g hg
  cases g with
  | nil =>
    obtain ⟨hhead, -, -, -⟩ := hg
    simp at hhead
  | cons q tail =>
    obtain ⟨hhead, hlast, -, -⟩ := hg
    have hq0 : q.val = 0 := by simpa using hhead
    have key := foldr_eq_gridValue p ν tail q hlast
    have hz : p.t * q.val = 0 := by
      rw [hq0, mul_zero]
    rw [gridPhi_eq, key]
    simp only []
    rw [hz, smooth_zero_var]
