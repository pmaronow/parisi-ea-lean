module
public import Parisi.PinLikelihood.Statements.Moments
public import Parisi.PinLikelihood.Assembly.Scalar
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

public section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

theorem plFreshMoment_of_tensor (pair : plPairMomentStatement)
    (zip : plZipLawStatement) (tensor : plTensorStatement)
    (nn : plVarianceNonnegStatement) : plFreshMomentStatement := by
  intro p d L B q hq dom
  let f := fun (y : Torus d L) (z : ℝ × ℝ) =>
    Real.rpow (plSite p.γ (plV p B y) z.1 (Real.sqrt (plV p B y) * z.2)) q
  have single (y : Torus d L) :
      Integrable (f y) (standard.prod standard) ∧
      (∫ z, f y z ∂standard.prod standard) = plMoment q (plRadii p B y) :=
    pair _ _ q p.hγ (nn p d L B y) hq (dom y)
  have meas (y : Torus d L) : Measurable (f y) := by
    have hm : Measurable (fun z : ℝ × ℝ =>
        plSite p.γ (plV p B y) z.1 (Real.sqrt (plV p B y) * z.2)) := by
      unfold plSite
      fun_prop
    exact hm.pow_const q
  obtain ⟨hi, he⟩ := tensor (zip plIid) _ f meas (fun y => (single y).1)
  exact ⟨hi, he.trans (Finset.prod_congr rfl fun y _ => (single y).2)⟩

theorem plExact_of_fresh (fresh : plFreshMomentStatement) (law : plPairLawStatement)
    (transfer : plTransferIntegralStatement) (obs : plObserveEvalStatement)
    (powProd : plPowerProductStatement) (nn : plVarianceNonnegStatement)
    (shift : plShiftEvalStatement) (prod : plSiteProductStatement)
    (unmask : plUnmaskStatement) : plExactStatement := by
  intro p d L B q hq hd
  obtain ⟨dom, he⟩ := unmask p d L B q
  obtain ⟨hi, hval⟩ := fresh p d L B q hq (dom.mp hd)
  obtain ⟨hm, hf⟩ := obs powProd nn shift prod p d L B q
  obtain ⟨hint, hEq⟩ := transfer _ _ _ _ _ (law p d L B) _ hm hi
  dsimp only
  rw [hf]
  exact ⟨hint, hEq.trans (hval.trans he)⟩

theorem plBound_of_exact (ex : plExactStatement) (unmask : plUnmaskStatement)
    (profile : plProfileStatement) (nn : plVarianceNonnegStatement) (sc : plScalesStatement)
    (point : plPointVarianceStatement) (total : plSumVarianceStatement)
    (half : plHalfStatement) (sum : plExponentSumStatement) (root : plRootBoundStatement)
    (site : plSiteBoundStatement) (prod : plProductBoundStatement) : plBoundStatement := by
  intro p d L B q hq hsize
  have hh := half point nn sc p d L B q hsize
  obtain ⟨dom, he⟩ := unmask p d L B q
  obtain ⟨hi, hval⟩ := ex p d L B q hq (dom.mpr fun y => (hh y).2)
  refine ⟨hi, le_trans (hval.trans he.symm).le ?_⟩
  refine prod site root _ (plRadii p B) q _ hq ?_ (fun y => (hh y).1)
    (sum total profile nn sc p d L B q)
  intro y
  have h := sc _ _ p.hγ (nn p d L B y)
  exact ⟨h.2.1, h.2.2.1⟩

end Parisi
