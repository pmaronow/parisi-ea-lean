module
public import Parisi.ShiftedFields.Statements.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Option

public section
open MeasureTheory InformationTheory
namespace Parisi
open Local

theorem sfScaledMean_of_map (law : sfScaleLawStatement) : sfScaledMeanStatement := by
  intro I _ w hw f M hf _ hb
  obtain ⟨hs, hm⟩ := law I w hw
  refine ⟨Integrable.of_bound (hf.comp hs).aestronglyMeasurable M ?_,
    Integrable.of_bound hf.aestronglyMeasurable M ?_, ?_⟩
  · exact ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb (sfScale w z))
  · exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x)
  · rw [← hm, integral_map hs.aemeasurable hf.aestronglyMeasurable]
    rfl

theorem sfKLReindex_of_equiv (transport : sfKLEquivStatement) : sfKLReindexStatement := by
  intro I J _ _ e w v
  have h := transport _ _ (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e)
    (sfFields (w ∘ e)) (sfFields (v ∘ e))
  exact (congrArg₂ klDiv (Measure.pi_map_piCongrLeft e (fun i => sfNormal (w i)))
    (Measure.pi_map_piCongrLeft e (fun i => sfNormal (v i)))).symm.trans h

theorem sfKLStep_of_binary (transport : sfKLEquivStatement) (binary : sfKLBinaryStatement) :
    sfKLStepStatement := by
  intro I _ w v
  have h := transport _ _ (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => ℝ)).symm
    ((sfFields (w ∘ some)).prod (sfNormal (w none)))
    ((sfFields (v ∘ some)).prod (sfNormal (v none)))
  exact (congrArg₂ klDiv (Measure.pi_map_piOptionEquivProd (fun i => sfNormal (w i)))
    (Measure.pi_map_piOptionEquivProd (fun i => sfNormal (v i)))).symm.trans
    (h.trans (binary I _ _ _ _))

theorem sfProductKL_of_steps (reindex : sfKLReindexStatement) (step : sfKLStepStatement) :
    sfProductKLStatement := by
  intro I _
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ w v : J → ℝ,
    klDiv (sfFields w) (sfFields v) = ∑ i, klDiv (sfNormal (w i)) (sfNormal (v i))) ?_ ?_ ?_ I
  · intro J K _ e ih w v
    let _ : Fintype J := Fintype.ofEquiv K e.symm
    rw [reindex J K e, ih]
    exact Equiv.sum_comp e (fun i => klDiv (sfNormal (w i)) (sfNormal (v i)))
  · intro w v
    rw [Subsingleton.elim w v, klDiv_self, Fintype.sum_empty]
  · intro J _ ih w v
    rw [step J, ih, Fintype.sum_option, add_comm]
    rfl

theorem sfEntropySum_of_product (product : sfProductKLStatement) (scalar : sfScalarKLStatement) :
    sfEntropySumStatement := by
  intro I _ γ v hγ hv
  rw [product I]
  exact Finset.sum_congr rfl fun i _ => scalar γ (v i) hγ (hv i)

theorem sfEntropy_of_sum (total : sfEntropySumStatement) (unit : sfUnitBoundStatement) :
    sfEntropyStatement := by
  intro I _ γ v hγ hv
  rw [total I γ v hγ hv, sqNorm, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (unit γ (v i) hγ (hv i))
  · exact fun i _ => div_nonneg (sq_nonneg _) (by positivity)

end Parisi
