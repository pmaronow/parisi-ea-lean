module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

private theorem feature_inl_eq {V : Type} (σ : Spin V) (i : V) :
    feature σ (Sum.inl i) = Parisi.sign (σ i) := rfl

private theorem odd_sign_mul (ψ : ℝ → ℝ) (hodd : ∀ x, ψ (-x) = -ψ x)
    (b : Bool) (x : ℝ) : ψ (Parisi.sign b * x) = ψ x * Parisi.sign b := by
  cases b
  · have h : Parisi.sign false = -1 := by simp [Parisi.sign]
    rw [h, neg_one_mul, hodd x, mul_neg_one]
  · have h : Parisi.sign true = 1 := by simp [Parisi.sign]
    rw [h, one_mul, mul_one]

private theorem thermal_const_mul {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) (k : ℝ) (G : Spin V → ℝ) :
    sensThermal a z (fun σ => k * G σ) = k * sensThermal a z G := by
  unfold sensThermal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

private theorem thermal_sign_sum {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) (c : V → ℝ) :
    sensThermal a z (fun σ => ∑ i, c i * Parisi.sign (σ i)) =
      ∑ i, c i * sensMag a (Sum.inl i) z := by
  simp only [sensThermal, sensMag, feature_inl_eq, Finset.mul_sum]
  refine Eq.trans Finset.sum_comm ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

private theorem thermal_mean_sign {V : Type} [Fintype V] [DecidableEq V]
    (a z : Noise V) (c : V → ℝ) :
    sensThermal a z (fun σ => Parisi.mean (fun i => c i * Parisi.sign (σ i))) =
      Parisi.mean (fun i => c i * sensMag a (Sum.inl i) z) := by
  have hfun : (fun σ : Spin V => Parisi.mean (fun i => c i * Parisi.sign (σ i))) =
      fun σ => (1 / (Fintype.card V : ℝ)) * ∑ i, c i * Parisi.sign (σ i) :=
    funext fun σ => by unfold Parisi.mean; ring
  rw [hfun, thermal_const_mul, thermal_sign_sum]
  unfold Parisi.mean
  ring

public theorem SensExpandPoint : Parisi.SensExpandPointStatement := by
  unfold Parisi.SensExpandPointStatement
  intro hLaw hK p V _ _ K ψ hψ z
  have hodd : ∀ x, ψ (-x) = -ψ x := hψ.1
  have hR : (profileKernel p K).realized z =
      boltzmann (amplitudeEnergy (amplitudes p K) z) := rfl
  constructor
  · have hF := hLaw hK V (amplitudes p K) z
      (fun σ => Parisi.mean (fun i => ψ (Real.sqrt p.γ * z (Sum.inl i)) * Parisi.sign (σ i)))
    rw [hR]
    refine Eq.trans hF ?_
    exact thermal_mean_sign (amplitudes p K) z (fun i => ψ (Real.sqrt p.γ * z (Sum.inl i)))
  · have hfun : (fun σ : Spin V => sensFieldFun p ψ (Local.gaugeNoise σ z)) =
        fun σ => ∑ i, ψ (Real.sqrt p.γ * z (Sum.inl i)) * Parisi.sign (σ i) := by
      funext σ
      unfold sensFieldFun
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Local.gaugeNoise σ z (Sum.inl i) = Parisi.sign (σ i) * z (Sum.inl i) := rfl
      rw [e, show Real.sqrt p.γ * (Parisi.sign (σ i) * z (Sum.inl i)) =
        Parisi.sign (σ i) * (Real.sqrt p.γ * z (Sum.inl i)) by ring, odd_sign_mul ψ hodd]
    have h2 : sensAvg (amplitudes p K) (sensFieldFun p ψ) z =
        sensThermal (amplitudes p K) z
          (fun σ => ∑ i, ψ (Real.sqrt p.γ * z (Sum.inl i)) * Parisi.sign (σ i)) :=
      congrArg (sensThermal (amplitudes p K) z) hfun
    exact h2.trans (thermal_sign_sum (amplitudes p K) z (fun i => ψ (Real.sqrt p.γ * z (Sum.inl i))))

end Parisi.Sensitivity.Proofs
