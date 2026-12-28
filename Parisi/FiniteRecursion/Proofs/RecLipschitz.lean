module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

private theorem recLipschitz_aux
    (hT : Parisi.FiniteRecursion.TerminalBoundStatement)
    (hS : Parisi.Contracts.ScalarSmoothingStatement)
    (hL : Parisi.FiniteRecursion.ConsLinearStatement)
    (hC : Parisi.FiniteRecursion.CoshStepStatement) :
    ∀ (r : ℕ) (m d : Fin r → ℝ), Parisi.Cascade.ValidLevels m → (∀ i, 0 ≤ d i) →
      LipschitzWith 1 (Parisi.FiniteRecursion.recursion m d) := by
  intro r
  induction r with
  | zero =>
    intro m d _ _
    have h0 : Parisi.FiniteRecursion.recursion m d = Parisi.Cascade.terminal := by
      funext u
      simp [Parisi.FiniteRecursion.recursion, Parisi.FiniteRecursion.offer,
        Parisi.FiniteRecursion.linear, Parisi.Cascade.markRec]
    rw [h0]
    exact hT.1
  | succ r ih =>
    intro m d hm hd
    have htail : Parisi.Cascade.ValidLevels (Fin.tail m) :=
      ⟨hm.1.comp Fin.strictMono_succ, fun i => hm.2 i.succ⟩
    have hdtail : ∀ i, 0 ≤ Fin.tail d i := fun i => hd i.succ
    have hpos : 0 < m 0 := (hm.2 0).1
    have hstep : Parisi.FiniteRecursion.recursion m d =
        Parisi.smooth (m 0) (d 0)
          (Parisi.FiniteRecursion.recursion (Fin.tail m) (Fin.tail d)) :=
      hC hL r m d hpos.ne'
    have hθ : m 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hpos.le, (hm.2 0).2.le⟩
    have hf : LipschitzWith 1 (Parisi.FiniteRecursion.recursion (Fin.tail m) (Fin.tail d)) :=
      ih (Fin.tail m) (Fin.tail d) htail hdtail
    rw [hstep]
    exact (hS.2 (m 0) hθ (d 0) (hd 0) _ hf).1

public theorem RecLipschitz : Parisi.FiniteRecursion.RecLipschitzStatement := by
  unfold Parisi.FiniteRecursion.RecLipschitzStatement
  intro hT hS hL hC
  exact recLipschitz_aux hT hS hL hC

end Parisi.FiniteRecursion.Proofs
