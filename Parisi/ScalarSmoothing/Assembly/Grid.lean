module
public import Parisi.ScalarSmoothing.Statements.Grid
public import Parisi.ScalarSmoothing.Assembly.Kernel

public section
open MeasureTheory Set
namespace Parisi.ScalarSmoothing
open Cascade

theorem gridFold_of_cell (cell : GridCellStatement) : GridFoldStatement := by
  intro p ν xs
  induction xs with
  | nil =>
    refine Prod.ext rfl ?_
    funext h
    simp only [List.foldr_nil, List.map_nil, List.nil_append, SpinGlass.gridValue, terminal]
  | cons q xs ih =>
    rw [List.foldr_cons, ih]
    exact Prod.ext rfl (cell p ν q xs).symm

theorem gridAgreement_of_fold (fold : GridFoldStatement) : GridAgreementStatement := by
  intro p ν xs
  exact congrArg (fun z : ℝ × (ℝ → ℝ) => smooth 0 (p.t * z.1) z.2) (fold p ν xs)

theorem lastOne_of_zero (zero : ZeroVarianceStatement) (lip : TerminalLipStatement) :
    LastOneStatement := by
  intro p ν xs b hb
  have hm : ν.toMeasure.real (Iic b) ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hz := zero _ hm terminal lip
  unfold terminal at hz
  simp only [gridPhi, List.foldr_append, List.foldr_cons, List.foldr_nil, hb, sub_self,
    mul_zero, hz]

theorem adjacent_of_insert (ins : InsertStatement) : AdjacentStatement := by
  intro p ν pre q r u xs hqr hru hx hnull
  have hu := ins p ν (pre ++ [q]) r u xs hru hx
    (measure_mono_null (Ioc_subset_Ioc_left hqr) hnull)
  have hr := ins p ν pre q r xs hqr (fun b hb => hru.trans (hx b hb))
    (measure_mono_null (Ioc_subset_Ioc le_rfl hru) hnull)
  refine Eq.trans ?_ hr
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hu

theorem twoLeading_of_insert (ins : InsertStatement) (lead : LeadingStatement) :
    TwoLeadingStatement := by
  intro p ν r u xs hru hx hnull
  have hu := ins p ν [] r u xs hru hx (measure_mono_null Ioc_subset_Iic_self hnull)
  exact hu.trans (lead p ν r xs (fun b hb => hru.trans (hx b hb))
    (measure_mono_null (Iic_subset_Iic.mpr hru) hnull))

theorem gridFacts_of_adapters (cell : CellAdapterStatement) (insertGap : InsertAdapterStatement)
    (first : LeadingAdapterStatement) (compose : SemigroupStatement) (zero : ZeroVarianceStatement)
    (lip : TerminalLipStatement) : GridFactsStatement := by
  have step := cell branch_of_nonneg
  have agree := gridAgreement_of_fold (gridFold_of_cell step)
  have ins := insertGap agree
  have lead := first agree step compose
  exact ⟨agree, ins, lead, lastOne_of_zero zero lip, adjacent_of_insert ins,
    twoLeading_of_insert ins lead⟩

end Parisi.ScalarSmoothing
