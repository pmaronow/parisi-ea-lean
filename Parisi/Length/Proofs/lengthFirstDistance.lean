module
public import Parisi.Length.Statements.Distance

namespace Parisi.Length.Proofs

public theorem lengthFirstDistance : Parisi.lengthFirstDistanceStatement := by
  unfold Parisi.lengthFirstDistanceStatement
  intro p d P
  by_cases hS : ∃ z : Lattice d, 0 < latticeDist 0 z ∧ corrSq (infinite P) 0 z ≤ variance p / 6
  ·
    right
    obtain ⟨z0, hz0, hc0⟩ := hS
    have hne : Set.Nonempty {r : WithTop ℕ | ∃ z : Lattice d, 0 < latticeDist 0 z ∧
        corrSq (infinite P) 0 z ≤ variance p / 6 ∧ r = (latticeDist 0 z : WithTop ℕ)} :=
      ⟨(latticeDist 0 z0 : WithTop ℕ), ⟨z0, hz0, hc0, rfl⟩⟩
    have hleast : IsLeast {r : WithTop ℕ | ∃ z : Lattice d, 0 < latticeDist 0 z ∧
        corrSq (infinite P) 0 z ≤ variance p / 6 ∧ r = (latticeDist 0 z : WithTop ℕ)}
        (sInf {r : WithTop ℕ | ∃ z : Lattice d, 0 < latticeDist 0 z ∧
          corrSq (infinite P) 0 z ≤ variance p / 6 ∧ r = (latticeDist 0 z : WithTop ℕ)}) :=
      ⟨csInf_mem hne, fun _ hr => csInf_le (OrderBot.bddBelow _) hr⟩
    obtain ⟨⟨z, hz, hc, heq⟩, hlow⟩ := hleast
    refine ⟨z, hz, hc, heq, ?_⟩
    intro w hw hcw
    have hmem : (latticeDist 0 w : WithTop ℕ) ∈ {r : WithTop ℕ | ∃ z : Lattice d,
        0 < latticeDist 0 z ∧ corrSq (infinite P) 0 z ≤ variance p / 6 ∧
          r = (latticeDist 0 z : WithTop ℕ)} :=
      ⟨w, hw, hcw, rfl⟩
    have hle := hlow hmem
    rw [heq] at hle
    exact WithTop.coe_le_coe.mp hle
  ·
    left
    have hempty : {r : WithTop ℕ | ∃ z : Lattice d, 0 < latticeDist 0 z ∧
        corrSq (infinite P) 0 z ≤ variance p / 6 ∧ r = (latticeDist 0 z : WithTop ℕ)} = ∅ := by
      ext r
      constructor
      · rintro ⟨z, hz, hc, _⟩
        exact (hS ⟨z, hz, hc⟩).elim
      · intro hr
        exact hr.elim
    refine ⟨?_, ?_⟩
    · show sInf {r : WithTop ℕ | ∃ z : Lattice d, 0 < latticeDist 0 z ∧
          corrSq (infinite P) 0 z ≤ variance p / 6 ∧ r = (latticeDist 0 z : WithTop ℕ)} = ⊤
      rw [hempty]
      exact WithTop.sInf_empty
    · intro z hz
      by_contra hc
      exact hS ⟨z, hz, not_lt.mp hc⟩

end Parisi.Length.Proofs
