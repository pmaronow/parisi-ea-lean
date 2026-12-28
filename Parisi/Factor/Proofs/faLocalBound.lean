module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

private theorem abs_sign_le_one (s : Bool) : |Parisi.sign s| ≤ 1 := by
  unfold Parisi.sign
  split_ifs <;> norm_num

private theorem abs_edgeSign_le_one {V : Type} [Fintype V] [DecidableEq V]
    (σ : Parisi.Spin V) (e : Parisi.Edge V) : |Parisi.edgeSign σ e| ≤ 1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn
  next a b =>
    simp only [Parisi.edgeSign, Sym2.lift_mk]
    rw [abs_mul]
    nlinarith [abs_sign_le_one (σ a), abs_sign_le_one (σ b),
      abs_nonneg (Parisi.sign (σ a)), abs_nonneg (Parisi.sign (σ b))]

private theorem abs_feature_le_one {V : Type} [Fintype V] [DecidableEq V]
    (σ : Parisi.Spin V) (k : Parisi.Features V) : |Parisi.feature σ k| ≤ 1 := by
  cases k with
  | inl i =>
    change |Parisi.sign (σ i)| ≤ 1
    exact abs_sign_le_one (σ i)
  | inr e =>
    change |Parisi.edgeSign σ e| ≤ 1
    exact abs_edgeSign_le_one σ e

private theorem abs_le_envelope {V : Type} [Fintype V] [DecidableEq V]
    (z : Parisi.Noise V) (k : Parisi.Features V) :
    |z k| ≤ Parisi.Local.envelope 1 z := by
  have h1 : |z k| ≤ ∑ j, |z j| :=
    Finset.single_le_sum (f := fun j => |z j|) (fun j _ => abs_nonneg (z j))
      (Finset.mem_univ k)
  have h2 := Real.add_one_le_exp (1 * (1 + ∑ j, |z j|))
  unfold Parisi.Local.envelope
  linarith

private theorem envelope_nonneg' {V : Type} [Fintype V] [DecidableEq V]
    (z : Parisi.Noise V) : 0 ≤ Parisi.Local.envelope 1 z := by
  unfold Parisi.Local.envelope
  exact (Real.exp_pos _).le

private theorem abs_gauge_le {V : Type} [Fintype V] [DecidableEq V]
    (σ : Parisi.Spin V) (z : Parisi.Noise V) (k : Parisi.Features V) :
    |Parisi.Local.gaugeNoise σ z k| ≤ Parisi.Local.envelope 1 z := by
  simp only [Parisi.Local.gaugeNoise]
  rw [abs_mul]
  exact (mul_le_mul (abs_feature_le_one σ k) (abs_le_envelope z k)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem abs_faBond_le {V : Type} [Fintype V] [DecidableEq V]
    (x : Parisi.Noise V) (E : ℝ) (hE : 0 ≤ E) (hx : ∀ k, |x k| ≤ E) (i j : V) :
    |Parisi.faBond x i j| ≤ E := by
  unfold Parisi.faBond
  split_ifs
  · exact hx _
  · rw [abs_zero]
    exact hE

private theorem abs_faY_le {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (x : Parisi.Noise V) (E : ℝ)
    (hE : 0 ≤ E) (hx : ∀ k, |x k| ≤ E) (i : V) :
    |Parisi.faY p K x i| ≤ (∑ j, Real.sqrt (p.t * K i j)) * E := by
  unfold Parisi.faY
  calc |∑ j, Real.sqrt (p.t * K i j) * Parisi.faBond x i j|
      ≤ ∑ j, |Real.sqrt (p.t * K i j) * Parisi.faBond x i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, Real.sqrt (p.t * K i j) * E := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_faBond_le x E hE hx i j)
          (Real.sqrt_nonneg _)
    _ = (∑ j, Real.sqrt (p.t * K i j)) * E := by
        rw [Finset.sum_mul]

public theorem faLocalBound : Parisi.faLocalBoundStatement := by
  intro V _ _ p K i z σ
  have hE0 : 0 ≤ Parisi.Local.envelope 1 z := envelope_nonneg' z
  have hX : |Real.sqrt p.γ * Parisi.Local.gaugeNoise σ z (Sum.inl i)|
      ≤ Real.sqrt p.γ * Parisi.Local.envelope 1 z := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_gauge_le σ z _) (Real.sqrt_nonneg _)
  have hY := abs_faY_le p K (Parisi.Local.gaugeNoise σ z) (Parisi.Local.envelope 1 z) hE0
    (abs_gauge_le σ z) i
  rw [add_mul]
  exact add_le_add hX hY

end Parisi.Factor.Proofs
