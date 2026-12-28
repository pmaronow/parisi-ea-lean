module
public import Parisi.GibbsSpecification.Statements.Lift

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Filter

public theorem GSSelect : Parisi.GSSelectStatement := by
  unfold Parisi.GSSelectStatement
  intro hproj p d P
  have hP := P.property
  unfold Parisi.IsPeriodicLimit at hP
  obtain ⟨L, hL, hconv⟩ := hP
  have hlt : ∀ m, (L m).val < (L (m + 1)).val := fun m =>
    Subtype.coe_lt_coe.mpr (hL (Nat.lt_succ_self m))
  have hge : ∀ m, 3 ≤ (L m).val := fun m => (L m).property
  have hpos : ∀ m, 0 < (L m).val - 2 := fun m => by
    have := hge m
    omega
  have hside : ∀ m, Parisi.gsSide ((L m).val - 2) (hpos m) = L m := fun m =>
    Subtype.ext (by
      show (L m).val - 2 + 2 = (L m).val
      have := hge m
      omega)
  have key : ∀ m, ((Parisi.gsPhysicalLaw p d ((L m).val - 2)).map
      (Parisi.gsProject p d)).toMeasure = (Parisi.periodicLaw p d (L m)).toMeasure := by
    intro m
    have h := hproj p d ((L m).val - 2) (hpos m)
    rw [hside m] at h
    exact h
  refine ⟨fun m => (L m).val - 2, strictMono_nat_of_lt_succ fun m => ?_, fun f => ?_⟩
  · show (L m).val - 2 < (L (m + 1)).val - 2
    have := hlt m
    have := hge m
    have := hge (m + 1)
    omega
  · refine Filter.Tendsto.congr (fun m => ?_) (hconv f)
    exact congrArg (fun μ : Measure (Parisi.Joint d) => ∫ z, f z ∂μ) (key m).symm

end Parisi.GibbsSpecification.Proofs
