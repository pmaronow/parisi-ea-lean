module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem trace_scalar_bound (lv k S H : ℝ) (hl : 0 < lv) (hk : 0 ≤ k) (hS : 0 ≤ S)
    (h : (k + 1) / lv * S ≤ H) : S ≤ lv * H := by
  have hne : lv ≠ 0 := hl.ne'
  have e : lv * ((k + 1) / lv * S) = (k + 1) * S := by
    field_simp
  have h1 : lv * ((k + 1) / lv * S) ≤ lv * H := mul_le_mul_of_nonneg_left h hl.le
  have h2 : S ≤ (k + 1) * S := by nlinarith [mul_nonneg hk hS]
  linarith

public theorem ALTraceOrder : Parisi.ALTraceOrderStatement := by
  intro p d L hpf htr k hk z σ
  obtain ⟨_, _, hv⟩ := hpf.2.1 k hk z
  have hC := htr σ (levelCov p z k)
  have hH := htr σ (levelHessian p z k)
  change 0 ≤ projectedTrace σ (levelCov p z k) ∧
    projectedTrace σ (levelCov p z k) ≤ (levels d : ℝ) * projectedTrace σ (levelHessian p z k)
  rw [hC, hH]
  have hnn : 0 ≤ ∑ x, ip (alRow σ x) (act (levelCov p z k) (alRow σ x)) :=
    Finset.sum_nonneg fun x _ => (hv (alRow σ x)).1
  have hsum : ((k : ℝ) + 1) / (levels d : ℝ) *
      ∑ x, ip (alRow σ x) (act (levelCov p z k) (alRow σ x)) ≤
      ∑ x, ip (alRow σ x) (act (levelHessian p z k) (alRow σ x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (hv (alRow σ x)).2
  have hlev : (0 : ℝ) < (levels d : ℝ) := by
    unfold levels
    positivity
  exact ⟨hnn, trace_scalar_bound _ _ _ _ hlev (Nat.cast_nonneg k) hnn hsum⟩

end Parisi.AuxLevel.Proofs
