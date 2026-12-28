module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local MeasureTheory

private lemma branchTerm_continuous {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (i : V) {n : ℕ} (F : Test n) (ω : ℝ) (b : Bool)
    (τ : ℕ → Spin {j : V // j ≠ i}) :
    Continuous (fun g : {j : V // j ≠ i} → ℝ => branchTerm p K i F ω b g τ) := by
  cases b <;> simp only [branchTerm, incident, phase, Bool.false_eq_true, ↓reduceIte] <;>
    fun_prop

public theorem BranchNormMeas : Parisi.BranchNormMeasStatement := by
  intro n x _ hw b _ hpre
  have hfun : Function.uncurry (x.absMean b) =
      fun p : x.A × x.G => ∑ u : Fin (n + 1) → Spin (Outside x.i),
        (∏ j, x.w p.1 p.2 (u j)) * ‖x.term b p.2 (pad u)‖ := by
    funext p
    rcases p with ⟨a, g⟩
    obtain ⟨_, _, h3⟩ := hpre a g
    exact h3
  rw [hfun]
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_sum Finset.univ
  intro u _
  have hA : Measurable (fun p : x.A × x.G => ∏ j, x.w p.1 p.2 (u j)) :=
    Finset.measurable_prod Finset.univ (fun j _ => hw (u j))
  have hB : Measurable (fun p : x.A × x.G => ‖x.term b p.2 (pad u)‖) :=
    (branchTerm_continuous x.d.p x.D.K x.i x.d.F x.d.ω b (pad u)).measurable.norm.comp
      measurable_snd
  exact hA.mul hB

end Parisi.Branch.Proofs
