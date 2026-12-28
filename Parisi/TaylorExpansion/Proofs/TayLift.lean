module
public import Parisi.TaylorExpansion.Statements.Expectation

namespace Parisi.TaylorExpansion.Proofs

open MeasureTheory

private def freezeCfg {d : Parisi.Dim} {L : Parisi.Side} (n : ℕ)
    (σ : Parisi.Spatial.Config d L) : Parisi.Spatial.Config d L :=
  fun j => if j < n then σ j else fun _ => true

private theorem freezeCfg_first {d : Parisi.Dim} {L : Parisi.Side} (n : ℕ)
    (U : Parisi.Spatial.Test d L) :
    Parisi.Spatial.First n (fun σ => U (freezeCfg n σ)) := by
  intro σ τ h
  have hστ : freezeCfg n σ = freezeCfg n τ := by
    funext j
    by_cases hj : j < n
    · simp only [freezeCfg, hj, ↓reduceIte]
      exact h j hj
    · simp only [freezeCfg, hj, ↓reduceIte]
  show U (freezeCfg n σ) = U (freezeCfg n τ)
  rw [hστ]

private theorem freezeCfg_eq {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {U : Parisi.Spatial.Test d L} (hU : Parisi.Spatial.First n U)
    (σ : Parisi.Spatial.Config d L) : U (freezeCfg n σ) = U σ :=
  hU (freezeCfg n σ) σ fun i hi => by simp only [freezeCfg, hi, ↓reduceIte]

private theorem tay_functional {d : Parisi.Dim} {L : Parisi.Side}
    (G : Parisi.Spatial.Env d L → Parisi.Law (Parisi.Spin (Parisi.Torus d L)))
    (hG : Measurable G) (hP : IsProbabilityMeasure (Parisi.Spatial.ambient d L))
    (hI : Parisi.tayIntegrals d L) (n : ℕ) :
    ∃ E : Parisi.Spatial.Test d L →ₗ[ℝ] ℝ,
      (∀ U : Parisi.Spatial.Test d L, Parisi.Spatial.First n U →
        E U = ∫ ω, ∫ σ, U σ ∂(Parisi.replicas (G ω)).toMeasure ∂Parisi.Spatial.ambient d L) ∧
      (∀ (U : Parisi.Spatial.Test d L) (c : ℝ), (∀ σ, |U σ| ≤ c) → |E U| ≤ c) := by
  have hint : ∀ U : Parisi.Spatial.Test d L,
      (∀ ω, Integrable (fun σ => U (freezeCfg n σ)) (Parisi.replicas (G ω)).toMeasure) ∧
      Integrable (fun ω => ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure)
        (Parisi.Spatial.ambient d L) :=
    fun U => hI G hG n (fun σ => U (freezeCfg n σ)) (freezeCfg_first n U)
  refine ⟨{ toFun := fun U : Parisi.Spatial.Test d L =>
              ∫ ω, ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure
                ∂Parisi.Spatial.ambient d L
            map_add' := ?_
            map_smul' := ?_ }, ?_, ?_⟩
  · intro U V
    have h1 : ∀ ω, ∫ σ, (U + V) (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure =
        ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure +
          ∫ σ, V (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure := fun ω =>
      integral_add (f := fun σ => U (freezeCfg n σ)) (g := fun σ => V (freezeCfg n σ))
        ((hint U).1 ω) ((hint V).1 ω)
    simp only [h1]
    exact integral_add (hint U).2 (hint V).2
  · intro c U
    simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, integral_const_mul]
  · intro U hU
    have h : ∀ ω, ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure =
        ∫ σ, U σ ∂(Parisi.replicas (G ω)).toMeasure := fun ω => by
      simp only [freezeCfg_eq hU]
    show (∫ ω, ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure
      ∂Parisi.Spatial.ambient d L) = _
    simp only [h]
  · intro U c hc
    have hinner : ∀ ω, ‖∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure‖ ≤ c := by
      intro ω
      have h := norm_integral_le_of_norm_le_const
        (μ := (Parisi.replicas (G ω)).toMeasure) (f := fun σ => U (freezeCfg n σ)) (C := c)
        (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hc _)
      rw [probReal_univ, mul_one] at h
      exact h
    have houter := norm_integral_le_of_norm_le_const
      (μ := Parisi.Spatial.ambient d L)
      (f := fun ω => ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure) (C := c)
      (ae_of_all _ hinner)
    rw [probReal_univ, mul_one] at houter
    show |∫ ω, ∫ σ, U (freezeCfg n σ) ∂(Parisi.replicas (G ω)).toMeasure
      ∂Parisi.Spatial.ambient d L| ≤ c
    rw [← Real.norm_eq_abs]
    exact houter

public theorem TayLift : Parisi.TayLiftStatement := by
  intro p d L hA hP hI
  unfold Parisi.tayLinear
  intro i B n
  obtain ⟨-, -, -, -, -, hK, -, -⟩ := hA
  have hG : Measurable
      ((Parisi.Spatial.auxSpin p (Parisi.torusK d L) (Parisi.Spatial.amp d L i ∅)).conditionPlus B) :=
    (hK (Parisi.torusK d L) (Parisi.Spatial.amp d L i ∅) B).1
  obtain ⟨E, hE1, hE2⟩ := tay_functional _ hG hP hI n
  exact ⟨E, fun U hU => hE1 U hU, hE2⟩

end Parisi.TaylorExpansion.Proofs
