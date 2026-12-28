module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

public theorem XsCentered : Parisi.XsCenteredStatement := by
  intro hprod d L B hF h y j hD n U hU
  dsimp only
  set G := Parisi.xsCond B (Parisi.xsEnergy h y)
  have hline0 : Parisi.xsLine y j 0 = y := by
    simp [Parisi.xsLine]

  have hFirstC : Parisi.Spatial.First n (Parisi.xsCentered n j G U) := by
    intro σ τ hστ
    have hU' : U σ = U τ := hU σ τ hστ
    have hs : Parisi.xsSum n j σ = Parisi.xsSum n j τ := by
      unfold Parisi.xsSum
      exact Finset.sum_congr rfl (fun a ha => by rw [hστ a (Finset.mem_range.mp ha)])
    simp only [Parisi.xsCentered]
    rw [hU', hs]

  have hRHS : Parisi.xsMean G (Parisi.xsCentered n j G U) =
      ∑ c : Fin n → Parisi.XsSpin d L,
        Parisi.xsCentered n j G U (Parisi.xsExtend c) * ∏ a, Parisi.xsQ B (Parisi.xsEnergy h y) (c a) :=
    hF (Parisi.xsEnergy h y) n _ hFirstC

  have hLHS : (fun r => Parisi.xsEval B h U (Parisi.xsLine y j r)) =
      fun r => ∑ c : Fin n → Parisi.XsSpin d L,
        U (Parisi.xsExtend c) * ∏ a, Parisi.xsQ B (Parisi.xsEnergy h (Parisi.xsLine y j r)) (c a) := by
    funext r
    exact hF (Parisi.xsEnergy h (Parisi.xsLine y j r)) n U hU

  have hsum : ∀ c : Fin n → Parisi.XsSpin d L,
      Parisi.xsSum n j (Parisi.xsExtend c) = ∑ a : Fin n, Parisi.feature (c a) j := by
    intro c
    unfold Parisi.xsSum
    calc ∑ a ∈ Finset.range n, Parisi.feature (Parisi.xsExtend c a) j
        = ∑ a : Fin n, Parisi.feature (Parisi.xsExtend c a) j :=
          (Fin.sum_univ_eq_sum_range (fun a => Parisi.feature (Parisi.xsExtend c a) j) n).symm
      _ = ∑ a : Fin n, Parisi.feature (c a) j :=
          Finset.sum_congr rfl (fun a _ => by simp [Parisi.xsExtend])

  have hm : ∀ c : Fin n → Parisi.XsSpin d L,
      ∑ a : Fin n, (Parisi.feature (c a) j - Parisi.xsMag G j) =
        (∑ a : Fin n, Parisi.feature (c a) j) - n * Parisi.xsMag G j := by
    intro c
    rw [Finset.sum_sub_distrib]
    simp
  rw [hRHS, hLHS]
  apply HasDerivAt.fun_sum
  intro c _

  have hp : HasDerivAt (fun r => ∏ a, Parisi.xsQ B (Parisi.xsEnergy h (Parisi.xsLine y j r)) (c a))
      ((∏ a, Parisi.xsQ B (Parisi.xsEnergy h y) (c a)) *
        ∑ a : Fin n, (Parisi.feature (c a) j - Parisi.xsMag G j)) 0 := by
    have key := hprod n
      (fun a r => Parisi.xsQ B (Parisi.xsEnergy h (Parisi.xsLine y j r)) (c a))
      (fun a => Parisi.feature (c a) j - Parisi.xsMag G j)
      (by
        intro i
        simpa only [hline0] using hD (c i))
    simpa only [hline0] using key
  convert hp.const_mul (U (Parisi.xsExtend c)) using 1
  simp only [Parisi.xsCentered]
  rw [hsum c, hm c]
  ring

end Parisi.ExchangeScore.Proofs
