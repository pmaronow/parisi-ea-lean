module
public import Parisi.Sensitivity.Statements.Row

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private theorem sens_id_odd : Parisi.SensOdd id := by
  refine ⟨fun x => rfl, fun x y => ?_⟩
  show |x - y| ≤ 2 * |x - y|
  linarith [abs_nonneg (x - y)]

private theorem sens_site_id {V : Type} [Fintype V] [DecidableEq V] (p : Parisi.Parameters)
    (K : Parisi.Profile V) (hIBP : Parisi.SensIBPStatement) (i : V) :
    ∫ z, Parisi.sensSiteTerm p K id i z ∂Parisi.sensNoise V =
      p.γ * (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i)) := by
  have h1 : ∀ z : Parisi.Noise V, Parisi.sensSiteTerm p K id i z =
      Real.sqrt p.γ * (z (Sum.inl i) * Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i) z) := by
    intro z
    simp only [Parisi.sensSiteTerm, id]
    ring
  simp only [h1]
  rw [MeasureTheory.integral_const_mul, hIBP V (Parisi.amplitudes p K) (Sum.inl i)]
  show Real.sqrt p.γ * (Real.sqrt p.γ * (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i))) =
    p.γ * (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i))
  rw [← mul_assoc, Real.mul_self_sqrt p.hγ.le]

private theorem sens_mean_identity {V : Type} [Fintype V] [Nonempty V] (γ : ℝ) (hγ : γ ≠ 0)
    (q : V → ℝ) :
    1 - Parisi.mean (fun i => γ * (1 - q i)) / γ = Parisi.mean q := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := V)).ne'
  unfold Parisi.mean
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp
  ring

public theorem SensIdentityStep : Parisi.SensIdentityStepStatement := by
  intro hExpand hIBP p V _ _ _ K
  have hfield : Parisi.Local.oddField p K id =
      Parisi.mean (fun i => p.γ * (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i))) := by
    rw [(hExpand p V K id sens_id_odd).1]
    congr 1
    funext i
    exact sens_site_id p K hIBP i
  show 1 - Parisi.Local.oddField p K id / p.γ =
    Parisi.mean (fun i => Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i))
  rw [hfield]
  exact sens_mean_identity p.γ p.hγ.ne' (fun i => Parisi.sensQ (Parisi.amplitudes p K) (Sum.inl i))

end Parisi.Sensitivity.Proofs
