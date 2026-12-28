module
public import Parisi.PinLikelihood.Statements.Change
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory
namespace Parisi.PinLikelihood.Proofs

private theorem plBox_indicator_prod {V : Type} [Fintype V] (s : V → Set ℝ) (x : V → ℝ) :
    (Set.pi Set.univ s).indicator (fun _ => (1 : ℝ)) x =
      ∏ y, (s y).indicator (fun _ => (1 : ℝ)) (x y) := by
  by_cases hx : ∀ y, x y ∈ s y
  · have hmem : x ∈ Set.pi Set.univ s := Set.mem_univ_pi.mpr hx
    rw [Set.indicator_of_mem hmem]
    refine (Finset.prod_eq_one ?_).symm
    intro y _
    exact Set.indicator_of_mem (hx y) (fun _ : ℝ => (1 : ℝ))
  · obtain ⟨y, hy⟩ := not_forall.mp hx
    have hmem : x ∉ Set.pi Set.univ s := fun h => hy (Set.mem_univ_pi.mp h y)
    rw [Set.indicator_of_notMem hmem]
    refine (Finset.prod_eq_zero (Finset.mem_univ y) ?_).symm
    exact Set.indicator_of_notMem hy (fun _ : ℝ => (1 : ℝ))

private theorem plBox_scalar_integral (scalar : Parisi.plAffineScalarStatement)
    (a b : ℝ) (ha : 0 < a) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫ h, Parisi.plAffine a b h * s.indicator (fun _ => (1 : ℝ)) (a * h + b) ∂Parisi.standard
      = Parisi.standard.real s := by
  have hf : Measurable (s.indicator (fun _ : ℝ => (1 : ℝ))) := measurable_const.indicator hs
  have hb : ∀ x, |s.indicator (fun _ : ℝ => (1 : ℝ)) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [(scalar a b ha).2 (s.indicator fun _ => (1 : ℝ)) hf hb]
  exact integral_indicator_one hs

public theorem plBox : Parisi.plBoxStatement := by
  intro scalar iidEq V _ a b ha s hs
  have hp : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  have key : ∀ h : V → ℝ,
      Parisi.plAffineProd a b h *
        (Set.pi Set.univ s).indicator (fun _ => (1 : ℝ)) (Parisi.plAffineMap a b h) =
      ∏ y, (Parisi.plAffine (a y) (b y) (h y) *
        (s y).indicator (fun _ => (1 : ℝ)) (a y * h y + b y)) := by
    intro h
    rw [Parisi.plAffineProd, plBox_indicator_prod, ← Finset.prod_mul_distrib]
    rfl
  have hfun :
      (fun h : V → ℝ => Parisi.plAffineProd a b h *
        (Set.pi Set.univ s).indicator (fun _ => (1 : ℝ)) (Parisi.plAffineMap a b h)) =
      fun h : V → ℝ => ∏ y, (Parisi.plAffine (a y) (b y) (h y) *
        (s y).indicator (fun _ => (1 : ℝ)) (a y * h y + b y)) :=
    funext key
  rw [iidEq V, hfun]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : V => Parisi.standard)
    (fun y x => Parisi.plAffine (a y) (b y) x * (s y).indicator (fun _ => (1 : ℝ)) (a y * x + b y))]
  refine Finset.prod_congr rfl fun y _ => ?_
  exact plBox_scalar_integral scalar (a y) (b y) (ha y) (s y) (hs y)

end Parisi.PinLikelihood.Proofs
