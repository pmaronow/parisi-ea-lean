module
public import Parisi.PeriodicCompactness.Statements.Limits
public import Parisi.Main.Interface

public section
open MeasureTheory Filter Topology TopologicalSpace
namespace Parisi
open Contracts

theorem pcTightness_of_projection (hw : WeakLawsStatement) (hSpace : pcSpacesStatement)
    (ha : pcAdmissibleStatement) (hr : pcProjectRegularStatement)
    (hj : pcJointLawStatement) (ht : pcTightAdapterStatement) : pcTightnessStatement := by
  have both (p : Parameters) (d : Dim) :=
    @ht p d (hSpace hw d).2.2 (ha d) (hr p d).1 (hj p d)
  exact ⟨fun p d => (both p d).1, fun p d => (both p d).2⟩

theorem pcProjectedLimit_of_jointLaw (hr : pcProjectRegularStatement)
    (hj : pcJointLawStatement) : pcProjectedLimitStatement := by
  intro p d inst u Q hc
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun m => SpinGlass.liftedTorusLaw (pcB d (u m + 1)) p.t p.γ) Q hc (hr p d).1
  exact hm.congr' (Eventually.of_forall fun m => hj p d (u m))

theorem pcExists_of_extract (hw : WeakLawsStatement) (hSpace : pcSpacesStatement)
    (ht : pcTightnessStatement) (hex : pcExtractStatement) (hwit : pcWitnessStatement)
    (hp : pcProjectedLimitStatement) : Targets.periodic_existsStatement := by
  intro p d
  have hb := (hSpace hw d).2.2
  obtain ⟨u, Q, hu, hc⟩ := hex p d (ht.1 p d)
  exact ⟨⟨Q.map (pcProject p d), (hwit p d _).2 ⟨u, hu, hp p d u Q hc⟩⟩⟩

private theorem pcWeakSeq_eq_of_subseq {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] {F : ℕ → Law X} {P Q : Law X} {j : ℕ → ℕ}
    (hP : pcWeakSeq F P) (hj : StrictMono j) (hQ : pcWeakSeq (F ∘ j) Q) : Q = P := by
  unfold pcWeakSeq at hP hQ
  exact tendsto_nhds_unique hQ (hP.comp hj.tendsto_atTop)

theorem pcLiftWitness_of_refinement (hw : WeakLawsStatement) (hSpace : pcSpacesStatement)
    (ht : pcTightnessStatement) (href : pcRefineStatement) (hwit : pcWitnessStatement)
    (hp : pcProjectedLimitStatement) : pcLiftWitnessStatement := by
  intro p d P
  obtain ⟨hD, hJ, hB⟩ := hSpace hw d
  obtain ⟨u, hu, hc⟩ := (hwit p d P.val).1 P.property
  obtain ⟨j, Q, hj, hQ⟩ := href p d (ht.1 p d) u
  have hproj := hp p d (u ∘ j) Q hQ
  exact ⟨u ∘ j, Q, hu.comp hj, hQ,
    pcWeakSeq_eq_of_subseq hc hj hproj⟩

theorem pcAllMarginals_of_witness (ha : pcAdmissibleStatement)
    (hr : pcReadContinuousStatement) (hp : pcProjectRegularStatement)
    (hl : pcLatticeLawStatement) (hLift : pcLiftWitnessStatement)
    (hm : pcDonorMarginalStatement) : pcAllMarginalsStatement := by
  intro p d P
  obtain ⟨u, Q, hu, hQ, he⟩ := hLift p d P
  rw [← he]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst (hp p d).2]
  have hread := (hr p d _ (pcLatticeSteps d)).measurable
  refine (Measure.map_map hread measurable_fst).symm.trans ?_
  rw [hm p d (ha d) u Q hu hQ]
  exact hl p d

theorem pcCompactness_of_limits (hw : WeakLawsStatement) (hSpace : pcSpacesStatement)
    (ha : pcAdmissibleStatement) (hr : pcReadContinuousStatement)
    (hp : pcProjectRegularStatement) (hl : pcLatticeLawStatement) (hj : pcJointLawStatement)
    (hTight : pcTightAdapterStatement) (hex : pcExtractStatement)
    (href : pcRefineStatement) (hwit : pcWitnessStatement) (hm : pcDonorMarginalStatement) :
    PeriodicCompactnessStatement := by
  have ht := pcTightness_of_projection hw hSpace ha hp hj hTight
  have hproj := pcProjectedLimit_of_jointLaw hp hj
  have hLift := pcLiftWitness_of_refinement hw hSpace ht href hwit hproj
  exact ⟨pcExists_of_extract hw hSpace ht hex hwit hproj,
    pcAllMarginals_of_witness ha hr hp hl hLift hm⟩

end Parisi
