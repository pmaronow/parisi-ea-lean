module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace Parisi.SingleTransfer.Proofs

private lemma st_sm_contDiff_nat (I : Type) [Fintype I]
    (hins : ∀ g : (I → ℝ) → ℝ, Parisi.ST.Sm.Growth g → ∀ v : I → ℝ,
      Parisi.ST.Sm.Growth (Parisi.ST.Sm.insert v g))
    (hlap : ∀ g : (I → ℝ) → ℝ, Parisi.ST.Sm.Growth g → Parisi.ST.Sm.LaplaceFacts g) :
    ∀ (n : ℕ) (g : (I → ℝ) → ℝ), Parisi.ST.Sm.Growth g →
      ContDiff ℝ (n : WithTop ℕ∞) (Parisi.ST.Sm.laplace g) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [Nat.cast_zero, contDiff_zero]
    exact (hlap g hg).2.1.continuous
  | succ n ih =>
    intro g hg
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨(hlap g hg).2.1, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · intro v
      have hfd : (fun x => fderiv ℝ (Parisi.ST.Sm.laplace g) x v) =
          fun x => Parisi.ST.Sm.laplace (Parisi.ST.Sm.insert v g) x := by
        funext x
        exact ((hlap g hg).2.2 x v).2
      rw [hfd]
      exact ih (Parisi.ST.Sm.insert v g) (hins g hg v)

public theorem StSmBootstrap : Parisi.StSmBootstrapStatement := by
  intro I _ hins hlap g hg
  refine contDiff_infty.mpr ?_
  intro n
  exact st_sm_contDiff_nat I hins hlap n g hg

end Parisi.SingleTransfer.Proofs
