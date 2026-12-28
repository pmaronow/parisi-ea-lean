module
public import Parisi.RetentionIdentity.Statements.Scale
import Mathlib.Tactic.Ring

@[expose] public section
namespace Parisi
open Local Contracts

theorem riScaleDerivative_of_leaves (fin : riFiniteStatement) (edges : riEdgesStatement)
    (conc : ConcavityStatement) (mid : riMidpointStepStatement) (chain : riChainStepStatement)
    (sgn : riVarianceSignStatement) (path : riScalePathStatement) : riScaleDerivativeStatement := by
  intro p V _ _ K hK s a ha
  have hv := fin.2.2.2.1 V K hK a ha s
  cases isEmpty_or_nonempty s with
  | inl he =>
    have hc : s.card = 0 := (Fintype.card_coe s).symm.trans Fintype.card_eq_zero
    simpa only [fin.2.1 s p, hc, Nat.cast_zero, neg_zero, zero_mul, zero_div] using
      (hasDerivAt_const a (0 : ℝ))
  | inr hn =>
    have h := chain (mid conc) s (fun _ => p.γ) (riVariance p (retained K a s))
      (fun _ => p.hγ.le) (sgn s p _ hv) a ha
    rw [funext (path p V K s a ha)]
    refine h.congr_deriv ?_
    rw [edges.1 s p _ hv, Fintype.card_coe]
    ring

end Parisi
