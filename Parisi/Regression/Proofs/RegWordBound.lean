module
public import Parisi.Regression.Statements.Tests

@[expose] public section
noncomputable section
open MeasureTheory

namespace Parisi.Regression.Proofs

private lemma fourier_norm_one (p : Parisi.Parameters) (ω x : ℝ) :
    ‖Parisi.Local.fourier p ω x‖ = 1 := by
  unfold Parisi.Local.fourier
  exact Complex.norm_exp_ofReal_mul_I _

private lemma fourier_continuous (p : Parisi.Parameters) (ω : ℝ) :
    Continuous (fun x : ℝ => Parisi.Local.fourier p ω x) := by
  unfold Parisi.Local.fourier
  fun_prop

private lemma regWord_norm_le (n : ℕ) (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    ‖Parisi.regWord n z‖ ≤ 2 * (n : ℝ) := by
  unfold Parisi.regWord
  have hsum : ‖∑ j ∈ Finset.Ico 1 n, z j‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hz, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (show (Finset.Ico 1 n).card ≤ n by rw [Nat.card_Ico]; omega)
  have hlast : ‖(n : ℂ) * z n‖ = (n : ℝ) := by
    rw [norm_mul, hz, Complex.norm_natCast, mul_one]
  calc ‖(∑ j ∈ Finset.Ico 1 n, z j) - (n : ℂ) * z n‖
      ≤ ‖∑ j ∈ Finset.Ico 1 n, z j‖ + ‖(n : ℂ) * z n‖ := norm_sub_le _ _
    _ ≤ (n : ℝ) + (n : ℝ) := by rw [hlast]; linarith
    _ = 2 * (n : ℝ) := by ring

private lemma measurable_weighted_entry {V : Type} [Fintype V] (w : V → ℝ) (a b : ℕ) :
    Measurable (fun τ : ℕ → Parisi.Spin V => Parisi.weighted w τ a b) := by
  have hsg : Measurable Parisi.sign := Measurable.of_discrete
  have hcoord : ∀ c : ℕ, ∀ x : V, Measurable (fun τ : ℕ → Parisi.Spin V => τ c x) :=
    fun c x => (measurable_pi_apply x).comp (measurable_pi_apply c)
  unfold Parisi.weighted Parisi.u
  refine Finset.measurable_sum _ (fun x _ => ?_)
  exact measurable_const.mul ((hsg.comp (hcoord a x)).mul (hsg.comp (hcoord b x)))

private lemma measurable_word_of {X : Type} [MeasurableSpace X] (n : ℕ)
    (g : ℕ → X → ℂ) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun x => Parisi.regWord n (fun a => g a x)) := by
  unfold Parisi.regWord
  exact (Finset.measurable_sum _ (fun j _ => hg j)).sub (measurable_const.mul (hg n))

public theorem RegWordBound : Parisi.RegWordBoundStatement := by
  unfold Parisi.RegWordBoundStatement
  intro p C s n ω
  unfold Parisi.regBounded
  refine ⟨?_, by positivity, ?_⟩
  · have hmeas : Measurable (fun τ : Parisi.RegSample s.U =>
        Parisi.regWord n (fun a => Parisi.Local.fourier p ω (Parisi.regR s τ 0 a))) :=
      measurable_word_of n (fun a τ => Parisi.Local.fourier p ω (Parisi.regR s τ 0 a))
        (fun a => (fourier_continuous p ω).measurable.comp (measurable_weighted_entry _ _ _))
    exact hmeas
  · intro τ
    exact regWord_norm_le n _ (fun j => fourier_norm_one p ω _)

end Parisi.Regression.Proofs
