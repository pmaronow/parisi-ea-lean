module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

private lemma plRadius_zero_right (g : ℝ) : Parisi.plRadius g 0 = 0 := by
  simp [Parisi.plRadius]

private lemma plMoment_zero_right (q : ℝ) : Parisi.plMoment q 0 = 1 := by
  simp [Parisi.plMoment]

private lemma plRadii_of_mem {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (B : Finset (Parisi.Torus d L)) {y : Parisi.Torus d L} (hy : y ∈ B) :
    Parisi.plRadii p B y = 0 := by
  simp [Parisi.plRadii, Parisi.plV, hy, plRadius_zero_right]

private lemma plRadii_of_not_mem {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (B : Finset (Parisi.Torus d L)) {y : Parisi.Torus d L} (hy : y ∉ B) :
    Parisi.plRadii p B y = Parisi.plExterior p B y := by
  simp [Parisi.plRadii, Parisi.plExterior, Parisi.plV, hy]

public theorem plUnmask : Parisi.plUnmaskStatement := by
  intro p d L B q
  constructor
  · constructor
    · intro h y
      by_cases hy : y ∈ B
      · rw [plRadii_of_mem p B hy, mul_zero]
        exact zero_lt_one
      · rw [plRadii_of_not_mem p B hy]
        exact h y hy
    · intro h y hy
      rw [← plRadii_of_not_mem p B hy]
      exact h y
  · have hsub : Bᶜ ⊆ (Finset.univ : Finset (Parisi.Torus d L)) :=
      Finset.subset_univ _
    have hone : ∀ y ∈ (Finset.univ : Finset (Parisi.Torus d L)), y ∉ Bᶜ →
        Parisi.plMoment q (Parisi.plRadii p B y) = 1 := by
      intro y _ hy
      have hyB : y ∈ B := by simpa using hy
      rw [plRadii_of_mem p B hyB, plMoment_zero_right]
    refine (Finset.prod_subset hsub hone).symm.trans (Finset.prod_congr rfl fun y hy => ?_)
    rw [plRadii_of_not_mem p B (Finset.mem_compl.mp hy)]

end Parisi.PinLikelihood.Proofs
