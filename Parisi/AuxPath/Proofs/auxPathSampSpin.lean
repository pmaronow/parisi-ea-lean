module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

private lemma card_spin_pos (V : Type) [Fintype V] [DecidableEq V] :
    0 < Fintype.card (Parisi.Spin V) :=
  Fintype.card_pos_iff.mpr ⟨fun _ => true⟩

private lemma partition_bounds (V : Type) [Fintype V] [DecidableEq V]
    (E : Parisi.Spin V → ℝ) (B : ℝ) (hE : ∀ σ, |E σ| ≤ B) :
    Real.exp (-B) ≤ Parisi.partition E ∧
      Parisi.partition E ≤ (Fintype.card (Parisi.Spin V) : ℝ) * Real.exp B := by
  constructor
  · have h0 : Real.exp (-B) ≤ Real.exp (E (fun _ => true)) := by
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp (hE (fun _ => true))).1
      linarith
    have h1 : Real.exp (E (fun _ => true)) ≤ Parisi.partition E :=
      Finset.single_le_sum (f := fun σ => Real.exp (E σ))
        (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ _)
    exact h0.trans h1
  · calc Parisi.partition E
          = ∑ σ : Parisi.Spin V, Real.exp (E σ) := rfl
      _ ≤ ∑ _σ : Parisi.Spin V, Real.exp B :=
          Finset.sum_le_sum (fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (hE σ)).2)
      _ = (Fintype.card (Parisi.Spin V) : ℝ) * Real.exp B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

public theorem auxPathSampSpin : Parisi.auxPathSampSpinStatement := by
  unfold Parisi.auxPathSampSpinStatement
  intro V _ _ E B hE
  obtain ⟨hlo, hhi⟩ := partition_bounds V E B hE
  have hMpos : (0 : ℝ) < (Fintype.card (Parisi.Spin V) : ℝ) := by
    exact_mod_cast card_spin_pos V
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Parisi.Spin V) : ℝ) := by
    exact_mod_cast card_spin_pos V
  have hpos : 0 < Parisi.partition E := lt_of_lt_of_le (Real.exp_pos _) hlo
  refine ⟨hpos, ?_⟩
  have hlogM : 0 ≤ Real.log (Fintype.card (Parisi.Spin V) : ℝ) := Real.log_nonneg hM1
  have hup : Real.log (Parisi.partition E)
      ≤ Real.log (Fintype.card (Parisi.Spin V) : ℝ) + B := by
    have h := Real.log_le_log hpos hhi
    rwa [Real.log_mul hMpos.ne' (Real.exp_pos B).ne', Real.log_exp] at h
  have hlow : -B ≤ Real.log (Parisi.partition E) := by
    have h := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at h
  rw [abs_le]
  constructor <;> linarith

end Parisi.AuxPath.Proofs
