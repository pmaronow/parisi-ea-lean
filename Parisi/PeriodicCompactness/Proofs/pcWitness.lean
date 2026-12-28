module
public import Parisi.PeriodicCompactness.Statements.Limits

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory Filter Topology

private theorem pcSide_sub_three (L : Side) : pcSide (L.val - 3) = L := by
  apply Subtype.ext
  show L.val - 3 + 3 = L.val
  have h := L.property
  omega

private theorem pcSide_lt {a b : ℕ} (h : a < b) : pcSide a < pcSide b := by
  show a + 3 < b + 3
  omega

private theorem sub_three_strictMono (L : ℕ → Side) (hL : StrictMono L) :
    StrictMono (fun m => (L m).val - 3) := by
  intro a b hab
  have hLab : L a < L b := hL hab
  have h1 : (L a).val < (L b).val := hLab
  have h2 := (L a).property
  show (L a).val - 3 < (L b).val - 3
  omega

public theorem pcWitness : Parisi.pcWitnessStatement := by
  intro p d hB P
  constructor
  · rintro ⟨L, hL, htest⟩
    refine ⟨fun m => (L m).val - 3, sub_three_strictMono L hL, ?_⟩
    unfold pcWeakSeq
    simp only [pcSide_sub_three]
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    exact htest f
  · rintro ⟨u, hu, htend⟩
    refine ⟨fun m => pcSide (u m), ?_, ?_⟩
    · intro a b hab
      exact pcSide_lt (hu hab)
    · unfold pcWeakSeq at htend
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at htend
      intro f
      exact htend f

end Parisi.PeriodicCompactness.Proofs
