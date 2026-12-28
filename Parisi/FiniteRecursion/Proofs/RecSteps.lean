module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

private theorem recSteps_induct
    (hS : Parisi.Contracts.ScalarSmoothingStatement)
    (hC : Parisi.FiniteRecursion.ConsLinearStatement)
    (hCS : Parisi.FiniteRecursion.CoshStepStatement)
    (hL : ∀ (r : ℕ) (m d : Fin r → ℝ), Parisi.Cascade.ValidLevels m → (∀ i, 0 ≤ d i) →
      LipschitzWith 1 (Parisi.FiniteRecursion.recursion m d)) :
    ∀ (r : ℕ) (m d : Fin r → ℝ), Parisi.Cascade.ValidLevels m → (∀ i, 0 ≤ d i) →
      ∀ (V : Fin (r + 1) → ℝ → ℝ) (b : ℝ),
        (∀ i : Fin r, V i.castSucc = Parisi.smooth (m i) (d i) (V i.succ)) →
        V (Fin.last r) = (fun x => Parisi.Cascade.terminal x + b) →
        V 0 = (fun x => Parisi.FiniteRecursion.recursion m d x + b) := by
  intro r
  induction r with
  | zero =>
    intro m d _ _ V b _ hlast
    funext x
    have e : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
    have h := congrFun hlast x
    rw [e] at h
    have hlin : Parisi.FiniteRecursion.linear d Fin.elim0 = 0 := by
      simp [Parisi.FiniteRecursion.linear]
    have hrec : Parisi.FiniteRecursion.recursion m d x = Parisi.Cascade.terminal x := by
      show Parisi.Cascade.terminal (x + Parisi.FiniteRecursion.linear d Fin.elim0) = _
      rw [hlin, add_zero]
    show V 0 x = Parisi.FiniteRecursion.recursion m d x + b
    rw [hrec]
    exact h
  | succ r ih =>
    intro m d hm hd V b hV hlast
    obtain ⟨hmono, hmem⟩ : StrictMono m ∧ ∀ i, m i ∈ Set.Ioo (0 : ℝ) 1 := hm
    have hmt : Parisi.Cascade.ValidLevels (Fin.tail m) := by
      unfold Parisi.Cascade.ValidLevels
      exact ⟨hmono.comp Fin.strictMono_succ, fun i => hmem i.succ⟩
    have hV' : ∀ i : Fin r, (fun j : Fin (r + 1) => V j.succ) i.castSucc
        = Parisi.smooth (Fin.tail m i) (Fin.tail d i)
            ((fun j : Fin (r + 1) => V j.succ) i.succ) := by
      intro i
      show V i.castSucc.succ = Parisi.smooth (m i.succ) (d i.succ) (V i.succ.succ)
      rw [Fin.succ_castSucc]
      exact hV i.succ
    have hlast' : V (Fin.last r).succ = (fun x => Parisi.Cascade.terminal x + b) := by
      rw [Fin.succ_last]
      exact hlast
    have IH : V (Fin.succ 0)
        = (fun x => Parisi.FiniteRecursion.recursion (Fin.tail m) (Fin.tail d) x + b) :=
      ih (Fin.tail m) (Fin.tail d) hmt (fun i => hd i.succ) (fun j => V j.succ) b hV' hlast'
    have e0 : (Fin.castSucc (0 : Fin (r + 1))) = (0 : Fin (r + 1 + 1)) := Fin.ext (by simp)
    have hV0 : V 0 = Parisi.smooth (m 0) (d 0) (V (Fin.succ 0)) := by
      have h := hV 0
      rw [e0] at h
      exact h
    rw [IH] at hV0
    have hne : m 0 ≠ 0 := (hmem 0).1.ne'
    have hrec := hCS hC r m d hne
    have hLt : LipschitzWith 1 (Parisi.FiniteRecursion.recursion (Fin.tail m) (Fin.tail d)) :=
      hL r (Fin.tail m) (Fin.tail d) hmt (fun i => hd i.succ)
    have hθ : m 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨(hmem 0).1.le, (hmem 0).2.le⟩
    have htr := (hS.2 (m 0) hθ (d 0) (hd 0) _ hLt).2.2.1 b
    funext u
    show V 0 u = Parisi.FiniteRecursion.recursion m d u + b
    rw [hV0, htr u, hrec]

public theorem RecSteps : Parisi.FiniteRecursion.RecStepsStatement := by
  unfold Parisi.FiniteRecursion.RecStepsStatement
  intro hS hC hCS hL r m d hm hd V b hV hlast
  exact recSteps_induct hS hC hCS hL r m d hm hd V b hV hlast

end Parisi.FiniteRecursion.Proofs
