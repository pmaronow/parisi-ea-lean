module
public import Parisi.TorusProfile.Statements.Bonds

namespace Parisi.TorusProfile.Proofs

open Parisi

private theorem tpo_torusDist_comm {d : Dim} {L : Side} (x y : Torus d L) :
    torusDist y x = torusDist x y := by
  unfold torusDist
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

public theorem tpOutside : Parisi.tpOutsideStatement := by
  intro d L b _ hN hc e he
  have hN' : ∀ x y : Torus d L, y ∈ (neighbors x).val ↔ torusDist x y = 1 := hN
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ x y =>
    by_cases h1 : torusDist x y = 1
    · obtain ⟨q, hq⟩ := hc x y ((hN' x y).2 h1)
      exact absurd ⟨q, Subtype.ext hq⟩ he
    · have hK1 : torusK d L x y = 0 := by
        simp [torusK, h1]
      have hK2 : torusK d L y x = 0 := by
        have h2 : torusDist y x ≠ 1 := by
          rw [tpo_torusDist_comm]
          exact h1
        simp [torusK, h2]
      simp only [edgeEntry, Sym2.lift_mk, hK1, hK2]
      norm_num

end Parisi.TorusProfile.Proofs
