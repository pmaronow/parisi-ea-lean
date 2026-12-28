module
public import Parisi.Profile.Statements.Bounds

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma integral_eq_sum_toReal {T : Type} [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (G : Law T) (g : T → ℝ) :
    ∫ τ, g τ ∂G.toMeasure = ∑ τ, (G.toMeasure {τ}).toReal * g τ := by
  have hi : Integrable g G.toMeasure := Integrable.of_finite
  rw [integral_fintype hi]
  simp only [smul_eq_mul]
  rfl

private lemma sum_singleton_toReal_eq_one {T : Type} [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (G : Law T) :
    ∑ τ, (G.toMeasure {τ}).toReal = 1 := by
  have h := integral_eq_sum_toReal G (fun _ => (1 : ℝ))
  simpa using h.symm

public theorem profileMixFinite : Parisi.profileMixFiniteStatement := by
  intro T B _ _ _ _ G ρ _ f m hpos hf
  have hmean : ∀ b, ∫ τ, f τ b ∂G.toMeasure
      = ∑ τ, (G.toMeasure {τ}).toReal * f τ b :=
    fun b => integral_eq_sum_toReal G (fun τ => f τ b)
  have hint : ∀ τ, Integrable (fun b => (G.toMeasure {τ}).toReal * f τ b) ρ :=
    fun τ => (hf τ).1.const_mul _
  refine ⟨fun b => ?_, ?_, ?_⟩
  · have hnn : (0 : T → ℝ) ≤ fun τ => f τ b := fun τ => (hpos τ b).le
    have hi : Integrable (fun τ => f τ b) G.toMeasure := Integrable.of_finite
    rw [integral_pos_iff_support_of_nonneg hnn hi]
    have hsupp : Function.support (fun τ => f τ b) = Set.univ :=
      Set.eq_univ_of_forall (fun τ => (hpos τ b).ne')
    rw [hsupp, measure_univ]
    norm_num
  · simp only [hmean]
    exact integrable_finsetSum Finset.univ (fun τ _ => hint τ)
  · simp only [hmean]
    rw [integral_finsetSum Finset.univ (fun τ _ => hint τ)]
    have hterm : ∀ τ, ∫ b, (G.toMeasure {τ}).toReal * f τ b ∂ρ
        = (G.toMeasure {τ}).toReal * m :=
      fun τ => by rw [integral_const_mul, (hf τ).2]
    rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.sum_mul,
      sum_singleton_toReal_eq_one G, one_mul]

end Parisi.Profile.Proofs
