module
public import Parisi.AuxPath.Statements.Levels

namespace Parisi.AuxPath.Proofs

private theorem second_moment_expand {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (s : ι → Ω → ℝ) (v : ι → ℝ) :
    ∑ σ, w σ * (∑ i, v i * s i σ) ^ 2
      = ∑ x, ∑ y, v x * (∑ σ, w σ * (s x σ * s y σ)) * v y := by
  have h : ∀ σ, w σ * (∑ i, v i * s i σ) ^ 2
      = ∑ x, ∑ y, v x * (w σ * (s x σ * s y σ)) * v y := by
    intro σ
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  calc ∑ σ, w σ * (∑ i, v i * s i σ) ^ 2
      = ∑ σ, ∑ x, ∑ y, v x * (w σ * (s x σ * s y σ)) * v y :=
        Finset.sum_congr rfl fun σ _ => h σ
    _ = ∑ x, ∑ σ, ∑ y, v x * (w σ * (s x σ * s y σ)) * v y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ σ, v x * (w σ * (s x σ * s y σ)) * v y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, v x * (∑ σ, w σ * (s x σ * s y σ)) * v y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [Finset.mul_sum, Finset.sum_mul]

private theorem first_moment_squared {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (s : ι → Ω → ℝ) (v : ι → ℝ) :
    (∑ σ, w σ * ∑ i, v i * s i σ) ^ 2
      = ∑ x, ∑ y, v x * ((∑ σ, w σ * s x σ) * (∑ σ, w σ * s y σ)) * v y := by
  have hB : ∑ σ, w σ * ∑ i, v i * s i σ = ∑ i, v i * ∑ σ, w σ * s i σ := by
    simp only [Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hB, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem variance_covariance {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (s : ι → Ω → ℝ) (v : ι → ℝ) :
    ∑ σ, w σ * (∑ i, v i * s i σ) ^ 2 - (∑ σ, w σ * ∑ i, v i * s i σ) ^ 2
      = ∑ x, v x * ∑ y, ((∑ σ, w σ * (s x σ * s y σ))
          - (∑ σ, w σ * s x σ) * (∑ σ, w σ * s y σ)) * v y := by
  rw [second_moment_expand, first_moment_squared, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

public theorem auxPathVarianceForm : Parisi.auxPathVarianceFormStatement := by
  intro d L H j x hfl v
  unfold Parisi.AuxPath.firstLaw at hfl
  obtain ⟨w, -, -, hlin⟩ := hfl
  unfold Parisi.AuxPath.varianceAt
  rw [hlin (Parisi.AuxPath.sqTest (Parisi.AuxPath.direction v)),
    hlin (Parisi.AuxPath.direction v)]
  simp only [hlin]
  exact variance_covariance w (fun i σ => Parisi.sign (σ i)) v

end Parisi.AuxPath.Proofs
