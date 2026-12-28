module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open MeasureTheory

section Commute

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isoIntegral {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N] {Y : Type}
    [MeasurableSpace Y] (μ : Measure Y) (e : M ≃ₗᵢ[ℝ] N) (φ : Y → M) :
    ∫ y, e (φ y) ∂μ = e (∫ y, φ y ∂μ) :=
  e.toLinearIsometry.integral_comp_comm φ

private lemma zero_commute {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Y → E)
    (W : E → ℝ) (x : E) :
    iteratedFDeriv ℝ 0 (fun u => ∫ y, W (u + T y) ∂μ) x
      = ∫ y, iteratedFDeriv ℝ 0 W (x + T y) ∂μ := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  exact (isoIntegral μ (continuousMultilinearCurryFin0 ℝ E ℝ).symm (fun y => W (x + T y))).symm

private lemma succ_form (n : ℕ) (f : E → ℝ) (z : E) :
    iteratedFDeriv ℝ (n + 1) f z
      = (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
          (fderiv ℝ (iteratedFDeriv ℝ n f) z) := by
  simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]

private lemma iter_step {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Y → E)
    (W : E → ℝ) (n : ℕ)
    (hd : ∀ x : E, HasFDerivAt (fun u => ∫ y, iteratedFDeriv ℝ n W (u + T y) ∂μ)
      (∫ y, fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y) ∂μ) x)
    (ih : iteratedFDeriv ℝ n (fun u => ∫ y, W (u + T y) ∂μ)
      = fun x => ∫ y, iteratedFDeriv ℝ n W (x + T y) ∂μ)
    (x : E) :
    iteratedFDeriv ℝ (n + 1) (fun u => ∫ y, W (u + T y) ∂μ) x
      = ∫ y, iteratedFDeriv ℝ (n + 1) W (x + T y) ∂μ := by
  have hfd : fderiv ℝ (iteratedFDeriv ℝ n (fun u => ∫ y, W (u + T y) ∂μ)) x
      = ∫ y, fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y) ∂μ := by
    rw [ih]
    exact (hd x).fderiv
  calc iteratedFDeriv ℝ (n + 1) (fun u => ∫ y, W (u + T y) ∂μ) x
      = (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
          (fderiv ℝ (iteratedFDeriv ℝ n (fun u => ∫ y, W (u + T y) ∂μ)) x) :=
        succ_form n _ x
    _ = (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
          (∫ y, fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y) ∂μ) := by rw [hfd]
    _ = ∫ y, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
          (fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y)) ∂μ :=
        (isoIntegral μ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
          (fun y => fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y))).symm
    _ = ∫ y, iteratedFDeriv ℝ (n + 1) W (x + T y) ∂μ := by
        simp only [succ_form n W]

private lemma iter_eq {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Y → E)
    (W : E → ℝ)
    (hd : ∀ (n : ℕ) (x : E), HasFDerivAt (fun u => ∫ y, iteratedFDeriv ℝ n W (u + T y) ∂μ)
      (∫ y, fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y) ∂μ) x)
    (n : ℕ) :
    iteratedFDeriv ℝ n (fun u => ∫ y, W (u + T y) ∂μ)
      = fun x => ∫ y, iteratedFDeriv ℝ n W (x + T y) ∂μ := by
  induction n with
  | zero => funext x; exact zero_commute μ T W x
  | succ n ih => funext x; exact iter_step μ T W n (hd n) ih x

end Commute

public theorem auxPathSmIterate : Parisi.auxPathSmIterateStatement := by
  unfold Parisi.auxPathSmIterateStatement
  intro E _ _ _ I _ T W hd
  unfold Parisi.auxPathSmDifferentiate at hd
  have key : ∀ n : ℕ, iteratedFDeriv ℝ n (Parisi.auxPathSmAvg T W)
      = fun x => ∫ y, iteratedFDeriv ℝ n W (x + T y) ∂(Parisi.iid I).toMeasure :=
    fun n => iter_eq (Parisi.iid I).toMeasure ⇑T W hd n
  unfold Parisi.auxPathSmOrders
  refine ⟨?_, fun n x => congrFun (key n) x⟩
  apply contDiff_of_differentiable_iteratedFDeriv
  intro m _ u
  rw [key m]
  exact (hd m u).differentiableAt

end Parisi.AuxPath.Proofs
