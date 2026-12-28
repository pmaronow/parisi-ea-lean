module
public import Parisi.PeriodicCompactness.Statements.Limits

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory Set
open scoped ENNReal

private theorem pcTight_of_admissible (p : Parameters) (d : Dim)
    (ha : SpinGlass.IsAdmissible (pcK d) (pcB d)) : pcTight p d :=
  SpinGlass.torusJointLaw_tight (d := d.val) (K := pcK d) (Ks := pcB d) p.ht.le ha

private theorem pcContain_of_tight (p : Parameters) (d : Dim) [BorelSpace (Joint d)]
    (hT : pcTight p d) (hcont : Continuous (pcProject p d))
    (hJ : ∀ n : ℕ, (SpinGlass.liftedTorusLaw (pcB d (n + 1)) p.t p.γ).map (pcProject p d) =
      periodicLaw p d (pcSide n))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set (Joint d), IsCompact K ∧ ∀ L : Side, (periodicLaw p d L).toMeasure Kᶜ ≤ ε := by
  have hI : IsTightMeasureSet (Measure.map (pcProject p d) ''
      Set.range (fun k => SpinGlass.torusJointLaw (pcB d k) p.t p.γ)) :=
    IsTightMeasureSet.map hT hcont
  obtain ⟨K, hKc, hK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hI ε hε
  refine ⟨K, hKc, fun L => ?_⟩
  have hLn : periodicLaw p d L = periodicLaw p d (pcSide (L.val - 3)) :=
    congrArg (periodicLaw p d) (Subtype.ext (show L.val = L.val - 3 + 3 by
      have := L.property
      omega))
  rw [hLn, ← hJ (L.val - 3), ProbabilityMeasure.toMeasure_map]
  exact hK _ (Set.mem_image_of_mem (Measure.map (pcProject p d))
    (Set.mem_range_self (f := fun k => SpinGlass.torusJointLaw (pcB d k) p.t p.γ)
      (L.val - 3 + 1)))

public theorem pcTightAdapter : Parisi.pcTightAdapterStatement := by
  intro p d hB ha hcont hJ
  have hT : pcTight p d := pcTight_of_admissible p d ha
  exact ⟨hT, fun ε hε => pcContain_of_tight p d hT hcont hJ ε hε⟩

end Parisi.PeriodicCompactness.Proofs
