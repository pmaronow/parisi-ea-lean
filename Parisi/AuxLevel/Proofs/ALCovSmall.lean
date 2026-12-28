module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma alCov_measurable (p : Parameters) (d : Dim) (L : Side)
    (hR : alRegular p d L) (k : ℕ) (hk : k ≤ depth d) (σ : ALSpin d L) :
    Measurable (fun z : ALInput d L => alCov p k z σ) := by
  unfold alCov projectedTrace
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
  have hm : Measurable (fun z : ALInput d L => levelCov p z k y x) :=
    hR.2.2.2.1 k hk y x
  exact (hm.const_mul (centered d L x y * sign (σ y))).mul_const (sign (σ x))

private lemma alCov_abs_le (p : Parameters) (d : Dim) (L : Side)
    (hP : pathFacts p d L) (hT : alTraceOrder p d L) (k : ℕ) (hk : k ≤ depth d)
    (σ : ALSpin d L) (z : ALInput d L) :
    |alCov p k z σ| ≤ ((Fintype.card (Torus d L) : ℝ) + 1) * (1 + ‖z‖) ^ 2 := by
  have hTr : ∀ k ≤ depth d, ∀ (z : ALInput d L) (σ : ALSpin d L),
      projectedTrace σ (levelCov p z k) ≤ (Fintype.card (Torus d L) : ℝ) :=
    hP.2.2.2.2.1
  have hlo : 0 ≤ alCov p k z σ := (hT k hk z σ).1
  have hhi : alCov p k z σ ≤ (Fintype.card (Torus d L) : ℝ) := hTr k hk z σ
  have hN : (0 : ℝ) ≤ (Fintype.card (Torus d L) : ℝ) := Nat.cast_nonneg _
  have hq : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
    nlinarith
  rw [abs_of_nonneg hlo]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (Fintype.card (Torus d L) : ℝ) + 1)
    (sub_nonneg.mpr hq)]

public theorem ALCovSmall : Parisi.ALCovSmallStatement := by
  intro p d L hP hR hT k hk σ
  exact ⟨alCov_measurable p d L hR k hk σ,
    ⟨(Fintype.card (Torus d L) : ℝ) + 1, by positivity,
      fun z => alCov_abs_le p d L hP hT k hk σ z⟩⟩

end Parisi.AuxLevel.Proofs
