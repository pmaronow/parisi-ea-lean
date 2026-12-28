module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open MeasureTheory Filter Topology
open Parisi.Spatial
open Parisi.PinRemoval

private theorem cutWeight_eq_leaf_of_retained_ne {d : Dim} (S : Finset (Leaves d))
    (w : Weights d) (h : retained S w ≠ 0) (a : ↥(box S)) :
    cutWeight S w a = w.toMeasure.real {a.val} := by
  simp only [cutWeight, h, ↓reduceIte]

private theorem subtype_sum_eq_box_sum {d : Dim} (S : Finset (Leaves d)) (w : Weights d)
    (g : Leaves d → ℝ) (h : retained S w ≠ 0) :
    (∑ a : ↥(box S), cutWeight S w a * g a.val) =
      ∑ a ∈ box S, w.toMeasure.real {a} * g a := by
  have h1 : ∑ a ∈ box S, w.toMeasure.real {a} * g a =
      ∑ a : ↥(box S), w.toMeasure.real {a.val} * g a.val :=
    (Finset.sum_coe_sort (box S) (fun a => w.toMeasure.real {a} * g a)).symm
  rw [h1]
  apply Finset.sum_congr rfl
  intro a _
  rw [cutWeight_eq_leaf_of_retained_ne S w h a]

public theorem pinRemovalFallback : Parisi.pinRemovalFallbackStatement := by
  unfold Parisi.pinRemovalFallbackStatement
  intro d w g b hret hsum
  have hpos : ∀ᶠ S in atTop, 0 < retained S w :=
    hret.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have heq : (fun S : Finset (Leaves d) => ∑ a : ↥(box S), cutWeight S w a * g a.val) =ᶠ[atTop]
      (fun S : Finset (Leaves d) => ∑ a ∈ box S, w.toMeasure.real {a} * g a) := by
    filter_upwards [hpos] with S hS
    exact subtype_sum_eq_box_sum S w g hS.ne'
  exact Filter.Tendsto.congr' heq.symm hsum

end Parisi.PinRemoval.Proofs
