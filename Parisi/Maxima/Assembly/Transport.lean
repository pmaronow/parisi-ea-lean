module

public import Parisi.Maxima.Statements.Transport

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

theorem maximaTransport_of_projections
    (hcont : MaximaLipContinuousStatement) (hproj : MaximaProjectionStatement)
    (hmax : MaximaFiniteMaxStatement) : MaximaTransportStatement := by
  intro hconc I T _ _ _ P F hP hF
  let X := maximaCenter P F
  let Q := P.map X
  have hX : Measurable X := by
    apply measurable_pi_iff.mpr
    intro v
    obtain ⟨L, _, hL⟩ := hF v
    exact (hcont I L (F v) hL).measurable.sub measurable_const
  have hInt : ∀ v, Integrable (F v) P.toMeasure := by
    intro v
    obtain ⟨L, hL, hlip⟩ := hF v
    rcases hL.eq_or_lt with hz | hp
    · subst L
      have he : F v = fun _ => F v 0 := by
        funext x
        simpa [sub_eq_zero] using hlip x 0
      rw [he]
      exact integrable_const _
    · exact (hconc I P hP (F v) L hp hlip).1
  have hcoord := hproj (I → ℝ) T P F hX hInt
  obtain ⟨hm, hi⟩ := hmax (T → ℝ) T Q id measurable_id (fun v => (hcoord v).1)
  have hMQ : Integrable maxVal (P.toMeasure.map X) := hi
  exact ⟨hX, hInt, hcoord, hMQ, hMQ.comp_measurable hX,
    (integral_map hX.aemeasurable hm.aestronglyMeasurable).symm⟩

theorem maximaWidth_of_linear
    (hlin : MaximaGaussianLinearStatement) (hmax : MaximaFiniteMaxStatement) :
    MaximaWidthStatement := by
  intro hG J T _ _ _ h
  let G := fun (g : J → ℝ) v => lin (h v) g
  have hm : Measurable G := measurable_pi_iff.mpr fun v => (hlin hG J (h v)).1
  exact (hmax (J → ℝ) T (iid J) G hm (fun v => (hlin hG J (h v)).2)).2

end Parisi
