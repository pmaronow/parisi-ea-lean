module
public import Parisi.DiracTests.Statements.Limits
public import Parisi.Main.Interface

public section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts

theorem diracRegular_of_sample (hs : DiracSampleStatement)
    (hw : WeakLawsStatement) (hr : ReplicasStatement) : DiracRegularStatement := by
  intro V _ p P A i j
  refine ⟨(hr.1 (Spin V)).1, hs V P A _ (hw.1 (Spin V)).1 (hr.2.2.2.1 V A).1 ?_⟩
  exact ((hr.2.2.2.2.1 V 1 (fun _ => A) P).2
    (diracAtWindow 0 (diracCoord (fixedPoint p) i j))).1

theorem diracWindow_of_tuple_regular (ht : DiracTupleStatement) (hr : DiracRegularStatement) :
    DiracWindowStatement := by
  intro p Λ hΛ i j hij S _ P k A h l
  refine ⟨fun d => hr (S d) p (P d) (A d l) i j, ?_⟩
  have hw := h (diracAtWindow l (diracCoord (fixedPoint p) i j))
  rw [(ht _ Λ hΛ i j hij k l).2.2] at hw
  exact hw

theorem diracLocal_of_entry_regular (he : DiracEntryStatement) (hr : DiracRegularStatement) :
    DiracLocalStatement := by
  intro p Λ hΛ i j hij h
  refine ⟨fun d L x => hr (Torus d L) p (finite p d L) (neighbors x) i j, ?_⟩
  intro ε hε
  let n := max i j + 1
  let a : Fin n := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
  let b : Fin n := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  refine (h n (diracCoord (fixedPoint p) a b) ε hε).mono ?_
  intro d hd L x
  have hb : |mse p (finite p d L) (neighbors x) i j -
      (∫ R, diracCoord (fixedPoint p) i j R ∂Λ.toMeasure)| ≤ ε := hd L x
  rw [(he _ Λ hΛ i j hij).2, sub_zero] at hb
  exact (le_abs_self _).trans hb

theorem diracTests_of_window_local (hw : DiracWindowStatement) (hl : DiracLocalStatement) :
    DiracTestsStatement := by
  intro p Λ hΛ i j hij
  constructor
  · intro S _ P k A h l
    exact (hw p Λ hΛ i j hij S P k A h l).2
  · intro h
    exact (hl p Λ hΛ i j hij h).2

end Parisi
