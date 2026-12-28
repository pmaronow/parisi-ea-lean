module
public import Parisi.PeriodicCompactness.Statements.Coordinates

namespace Parisi.PeriodicCompactness.Proofs

open Parisi

private theorem pcBondValue_continuous {α : Type} (e : Sym2 α) :
    Continuous (fun ω : SpinGlass.Disorder α => SpinGlass.bondValue ω e) := by
  by_cases h : ¬e.IsDiag
  · have hf : (fun ω : SpinGlass.Disorder α => SpinGlass.bondValue ω e)
        = fun ω => ω (Sum.inl ⟨e, h⟩) := by
      funext ω
      simp [SpinGlass.bondValue, h]
    rw [hf]
    exact continuous_apply _
  · have hf : (fun ω : SpinGlass.Disorder α => SpinGlass.bondValue ω e)
        = fun _ => (0 : ℝ) := by
      funext ω
      simp [SpinGlass.bondValue, h]
    rw [hf]
    exact continuous_const

private theorem pcReadCoord_continuous (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (s : Axis d → V) (x : V) (j : Option (Axis d)) :
    Continuous (fun ω : SpinGlass.Disorder V => pcRead p s ω x j) := by
  cases j with
  | none =>
    show Continuous fun ω : SpinGlass.Disorder V => SpinGlass.fieldValue ω x
    exact continuous_apply (Sum.inr x)
  | some i =>
    show Continuous fun ω : SpinGlass.Disorder V =>
      SpinGlass.bondValue ω (pcPair s (x, i)) / coupling p d
    exact (pcBondValue_continuous (pcPair s (x, i))).div_const _

public theorem pcReadContinuous : Parisi.pcReadContinuousStatement := by
  unfold Parisi.pcReadContinuousStatement
  intro p d V _ s
  apply continuous_pi
  intro x
  apply continuous_pi
  intro j
  exact pcReadCoord_continuous p d V s x j

end Parisi.PeriodicCompactness.Proofs
