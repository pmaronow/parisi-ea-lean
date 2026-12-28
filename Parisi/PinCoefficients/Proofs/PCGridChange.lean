module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory Parisi Parisi.PC Parisi.Spatial

private theorem pc_integrable_of_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {P : X → ℝ} (hP : Measurable P)
    (h2 : Integrable (fun z => P z ^ 2) μ) : Integrable P μ := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add h2) hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  show ‖P z‖ ≤ 1 + P z ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (P z), abs_nonneg (P z), sq_nonneg (|P z| - 1)]

public theorem PCGridChange : Parisi.PCGridChangeStatement := by
  intro p d L B i F W y M hTree hLik hW hVal hVb hBound hInv hSample hT
  have : IsProbabilityMeasure (treeLaw d L) := hTree
  have hinv : ∀ z : Noise (Torus d L),
      likelihood p B (z + scaleAt p B y) * W (z + scaleAt p B y) = likelihood p B z * W z :=
    hInv
  unfold PC.gridSample at hSample

  have hGm : Measurable (fun e : Env d L => likelihood p B e.1 * W e.1 * value p i B F e) :=
    ((hLik.comp measurable_fst).mul (hW.comp measurable_fst)).mul hVal

  have hG_move : ∀ e : Env d L,
      likelihood p B e.1 * W e.1 * value p i B F (move (scaleAt p B y) e) =
        likelihood p B (move (scaleAt p B y) e).1 * W (move (scaleAt p B y) e).1 *
          value p i B F (move (scaleAt p B y) e) := by
    intro e
    rw [show (move (scaleAt p B y) e).1 = e.1 + scaleAt p B y from rfl, hinv e.1]

  have hPV : ∀ e : Env d L,
      PC.density (scaleAt p B y) e.1 * (likelihood p B e.1 * W e.1 * value p i B F e) =
        gridWeight p B W y e.1 * value p i B F e := by
    intro e
    unfold gridWeight
    ring

  have hbd := hBound
  unfold PC.gridBound at hbd
  obtain ⟨hPm, hP2, -⟩ := hbd
  have hPint : Integrable (gridWeight p B W y) (iid (Features (Torus d L))).toMeasure :=
    pc_integrable_of_sq _ hPm hP2
  have hPfst : Integrable (fun e : Env d L => gridWeight p B W y e.1) (ambient d L) := by
    unfold ambient
    exact hPint.comp_fst (treeLaw d L)
  have hPVint : Integrable (fun e : Env d L => gridWeight p B W y e.1 * value p i B F e)
      (ambient d L) := by
    refine Integrable.mono' hPfst.norm
      ((hPm.comp measurable_fst).mul hVal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun e => ?_)
    show ‖gridWeight p B W y e.1 * value p i B F e‖ ≤ ‖gridWeight p B W y e.1‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hVb e)

  have hT' := hT (fun e : Env d L => likelihood p B e.1 * W e.1 * value p i B F e) hGm
  have hdens : Integrable (fun e : Env d L =>
      PC.density (scaleAt p B y) e.1 * (likelihood p B e.1 * W e.1 * value p i B F e))
      (ambient d L) :=
    hPVint.congr (Filter.Eventually.of_forall fun e => (hPV e).symm)
  have hshift : Integrable (fun e : Env d L =>
      likelihood p B e.1 * W e.1 * value p i B F (move (scaleAt p B y) e)) (ambient d L) :=
    Integrable.congr (hT'.1.mpr hdens) (Filter.Eventually.of_forall fun e => (hG_move e).symm)
  unfold PC.gridChanged
  refine ⟨hshift, ?_⟩
  have hA : ∫ e, likelihood p B e.1 * W e.1 * value p i B F (move (scaleAt p B y) e)
      ∂ambient d L =
      ∫ e, PC.density (scaleAt p B y) e.1 * (likelihood p B e.1 * W e.1 * value p i B F e)
        ∂ambient d L :=
    (integral_congr_ae (Filter.Eventually.of_forall fun e => hG_move e)).trans hT'.2
  have hB : ∫ e, PC.density (scaleAt p B y) e.1 * (likelihood p B e.1 * W e.1 * value p i B F e)
      ∂ambient d L = ∫ e, gridWeight p B W y e.1 * value p i B F e ∂ambient d L :=
    integral_congr_ae (Filter.Eventually.of_forall hPV)
  have hC : ∫ e, gridWeight p B W y e.1 * value p i B F e ∂ambient d L =
      samples p i ∅ B (gridTest F (gridWeight p B W y)) := by
    unfold samples markedAverage
    exact integral_congr_ae (Filter.Eventually.of_forall fun e => (hSample e).symm)
  exact hA.trans (hB.trans hC)

end Parisi.PinCoefficients.Proofs
