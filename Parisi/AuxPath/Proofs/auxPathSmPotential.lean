module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Set
open scoped ContDiff

private theorem sumSq_contDiff {I : Type} [Fintype I] :
    ContDiff ℝ ∞ (fun z : I → ℝ => (∑ i, z i ^ 2) / 2) := by
  fun_prop

private theorem line_contDiff {I : Type} [Fintype I] (z v : I → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => z + t • v) := by
  fun_prop

private theorem convexOn_line {I : Type} [Fintype I] (G : (I → ℝ) → ℝ)
    (hG : ConvexOn ℝ univ G) (z v : I → ℝ) :
    ConvexOn ℝ univ (fun t : ℝ => G (z + t • v)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have e : z + (a • x + b • y) • v = a • (z + x • v) + b • (z + y • v) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    module
  show G (z + (a • x + b • y) • v) ≤ a • G (z + x • v) + b • G (z + y • v)
  rw [e]
  exact hG.2 (mem_univ _) (mem_univ _) ha hb hab

private theorem deriv_deriv_add_of_contDiff (q p : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hp : ContDiff ℝ ∞ p) :
    deriv (deriv (fun t => q t + p t)) 0 = deriv (deriv q) 0 + deriv (deriv p) 0 := by
  have hqd : Differentiable ℝ q := hq.differentiable (by simp)
  have hpd : Differentiable ℝ p := hp.differentiable (by simp)
  have hdq : Differentiable ℝ (deriv q) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hq).2).1
  have hdp : Differentiable ℝ (deriv p) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hp).2).1
  have e : deriv (fun t => q t + p t) = fun t => deriv q t + deriv p t :=
    funext fun t => deriv_add (hqd t) (hpd t)
  rw [e]
  exact deriv_add (hdq 0) (hdp 0)

private theorem second_deriv_nonneg_of_convex (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hc : ConvexOn ℝ univ p) :
    0 ≤ deriv (deriv p) 0 := by
  have hd : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ p x := fun x _ =>
    (hp.differentiable (by simp)) x
  have hm : MonotoneOn (deriv p) univ := hc.monotoneOn_deriv hd
  exact Monotone.deriv_nonneg (fun a b hab => hm (mem_univ a) (mem_univ b) hab)

public theorem auxPathSmPotential : Parisi.auxPathSmPotentialStatement := by
  unfold Parisi.auxPathSmPotentialStatement
  intro hQ I _ F hG hconv
  refine ⟨?_, ?_⟩
  · have hF : ContDiff ℝ ∞ F := by simpa using hG.neg
    exact (sumSq_contDiff (I := I)).sub hF
  · intro z v
    have hφ : ContDiff ℝ ∞ (fun t : ℝ => -F (z + t • v)) :=
      hG.comp (line_contDiff z v)
    have hq : ContDiff ℝ ∞ (fun t : ℝ => (∑ i, ((z + t • v) i) ^ 2) / 2) :=
      (sumSq_contDiff (I := I)).comp (line_contDiff z v)
    have hconvφ : ConvexOn ℝ univ (fun t : ℝ => -F (z + t • v)) :=
      convexOn_line (fun w => -F w) hconv z v
    have hsplit : (fun t : ℝ => (∑ i, ((z + t • v) i) ^ 2) / 2 - F (z + t • v)) =
        fun t => (∑ i, ((z + t • v) i) ^ 2) / 2 + -F (z + t • v) := by
      funext t
      ring
    have hQz := hQ I z v
    have hnn := second_deriv_nonneg_of_convex _ hφ hconvφ
    rw [hsplit, deriv_deriv_add_of_contDiff _ _ hq hφ, hQz]
    linarith

end Parisi.AuxPath.Proofs
