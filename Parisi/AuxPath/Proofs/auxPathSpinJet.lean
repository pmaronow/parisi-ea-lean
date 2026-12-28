module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma exp_sum_pos (H : Parisi.Spin V → ℝ) :
    0 < ∑ σ : Parisi.Spin V, Real.exp (H σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

private lemma exp_sum_hasDerivAt (E B : Parisi.Spin V → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ σ : Parisi.Spin V, Real.exp (E σ + u * B σ))
      (∑ σ : Parisi.Spin V, Real.exp (E σ + t * B σ) * B σ) t := by
  refine HasDerivAt.fun_sum (fun σ _ => ?_)
  have h1 : HasDerivAt (fun u : ℝ => E σ + u * B σ) (B σ) t :=
    (hasDerivAt_mul_const (B σ)).const_add (E σ)
  exact h1.exp

private lemma exp_wsum_hasDerivAt (E B : Parisi.Spin V → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ σ : Parisi.Spin V, Real.exp (E σ + u * B σ) * B σ)
      (∑ σ : Parisi.Spin V, Real.exp (E σ + t * B σ) * B σ * B σ) t := by
  refine HasDerivAt.fun_sum (fun σ _ => ?_)
  have h1 : HasDerivAt (fun u : ℝ => E σ + u * B σ) (B σ) t :=
    (hasDerivAt_mul_const (B σ)).const_add (E σ)
  exact h1.exp.mul_const (B σ)

private lemma abs_wsum_le {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ b) :
    |∑ i, w i * x i| ≤ b * ∑ i, w i := by
  calc |∑ i, w i * x i| ≤ ∑ i, |w i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * b := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hx i) (hw i)
    _ = b * ∑ i, w i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma quot_eq (M N Z : ℝ) (hZ : Z ≠ 0) :
    (M * Z - N * N) / Z ^ 2 = M / Z - (N / Z) ^ 2 := by
  field_simp

public theorem auxPathSpinJet : Parisi.auxPathSpinJetStatement := by
  intro d L E B b hb hB
  dsimp only
  unfold Parisi.AuxPath.jet
  intro t
  simp only [Parisi.partition, Parisi.AuxPath.spinAvg]
  have hZ : 0 < ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) :=
    exp_sum_pos (fun σ => E σ + t * B σ)
  have hZ' : ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) ≠ 0 := hZ.ne'
  have hw : ∀ σ : Parisi.Spin (Parisi.Torus d L), 0 ≤ Real.exp (E σ + t * B σ) :=
    fun σ => (Real.exp_pos _).le

  have hN : |∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ|
      ≤ b * ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) :=
    abs_wsum_le _ _ b hw hB

  have hM0 : 0 ≤ ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2 :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hw σ) (sq_nonneg _)
  have hB2 : ∀ σ : Parisi.Spin (Parisi.Torus d L), |B σ ^ 2| ≤ b ^ 2 := fun σ => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hB σ)).1 (abs_le.mp (hB σ)).2
  have hM : |∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2|
      ≤ b ^ 2 * ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) :=
    abs_wsum_le _ _ (b ^ 2) hw hB2

  have hf := (exp_sum_hasDerivAt E B t).log hZ'

  have hMM : ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ * B σ
      = ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2 :=
    Finset.sum_congr rfl fun σ _ => by ring
  have hg : HasDerivAt
      (fun u : ℝ => (∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + u * B σ) * B σ)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + u * B σ))
      ((∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)
        - ((∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ)
          / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)) ^ 2) t := by
    refine ((exp_wsum_hasDerivAt E B t).fun_div (exp_sum_hasDerivAt E B t) hZ').congr_deriv ?_
    rw [hMM]
    exact quot_eq _ _ _ hZ'

  have hgb : |(∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ)
      / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)| ≤ b := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact hN

  have hhb : |(∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2)
      / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)
      - ((∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)) ^ 2| ≤ 2 * b ^ 2 := by
    have hq0 : 0 ≤ (∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) :=
      div_nonneg hM0 hZ.le
    have hq1 : (∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ ^ 2)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) ≤ b ^ 2 := by
      rw [div_le_iff₀ hZ]
      exact (abs_le.mp hM).2
    have hr : |(∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)| ≤ b := hgb
    have hr2 : ((∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ)) ^ 2 ≤ b ^ 2 :=
      sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2
    have hr0 := sq_nonneg ((∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ) * B σ)
        / ∑ σ : Parisi.Spin (Parisi.Torus d L), Real.exp (E σ + t * B σ))
    rw [abs_le]
    constructor
    · linarith [sq_nonneg b]
    · linarith [sq_nonneg b]
  exact ⟨hf, hg, hgb, hhb⟩

end Parisi.AuxPath.Proofs
