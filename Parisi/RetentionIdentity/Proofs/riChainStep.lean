module
public import Parisi.RetentionIdentity.Statements.Scale

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private lemma reciprocal_path_deriv (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => a / (2 * x)) (-(1 / (2 * a))) a := by
  have ha0 : a ≠ 0 := ha.ne'
  have hcst : HasDerivAt (fun _ : ℝ => a) 0 a := by
    apply hasDerivAt_const
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 a := by
    apply hasDerivAt_const_mul
  have hne : (2 : ℝ) * a ≠ 0 := by
    apply mul_ne_zero <;> norm_num [ha0]
  have hd := hcst.fun_div h2 hne
  refine hd.congr_deriv ?_
  field_simp
  ring

private lemma reciprocal_of_midpoint {V : Type} [Fintype V] [DecidableEq V]
    (h : V → ℝ) (v : Edge V → ℝ)
    (hmid : HasDerivAt (fun u => free h (fun e => u * (2 * v e))) (riRate h v) (1 / 2 : ℝ))
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x => free h (fun e => a / x * v e)) (-(riRate h v) / (2 * a)) a := by
  have ha0 : a ≠ 0 := ha.ne'
  have hval : a / (2 * a) = (1 / 2 : ℝ) := by
    field_simp
  have hmid' : HasDerivAt (fun u => free h (fun e => u * (2 * v e))) (riRate h v)
      (a / (2 * a)) := by
    rw [hval]
    exact hmid
  have hc : HasDerivAt ((fun u => free h (fun e => u * (2 * v e))) ∘ (fun x : ℝ => a / (2 * x)))
      (riRate h v * -(1 / (2 * a))) a :=
    HasDerivAt.comp a hmid' (reciprocal_path_deriv a ha)
  have hfun : (fun x : ℝ => free h (fun e => a / x * v e))
      = (fun u => free h (fun e => u * (2 * v e))) ∘ (fun x : ℝ => a / (2 * x)) := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    funext e
    ring
  rw [hfun]
  exact hc.congr_deriv (by ring)

public theorem riChainStep : Parisi.riChainStepStatement := by
  unfold Parisi.riChainStepStatement Parisi.riMidpointStatement Parisi.riReciprocalStatement
  intro hmid V _ _ h v hh hv a ha
  exact reciprocal_of_midpoint h v (hmid V h v hh hv) a ha

end Parisi.RetentionIdentity.Proofs
