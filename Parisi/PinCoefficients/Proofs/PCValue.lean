module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

private theorem pcValue_den_pos {d : Dim} {L : Side} (h : Spin (Torus d L) → ℝ) :
    0 < ∑ σ : Spin (Torus d L), Real.exp (h σ) := by
  have hne : (Finset.univ : Finset (Spin (Torus d L))).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne

private theorem pcValue_num_le {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (h : Spin (Torus d L) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    |∑ σ, F σ * Real.exp (h σ)| ≤ ∑ σ, Real.exp (h σ) := by
  calc |∑ σ, F σ * Real.exp (h σ)|
      ≤ ∑ σ, |F σ * Real.exp (h σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, Real.exp (h σ) := by
      refine Finset.sum_le_sum (fun σ _ => ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hF σ)

private theorem pcValue_bound {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (h : Spin (Torus d L) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    |(∑ σ, F σ * Real.exp (h σ)) / ∑ σ, Real.exp (h σ)| ≤ 1 := by
  have hD := pcValue_den_pos h
  have hN := pcValue_num_le F h hF
  rw [abs_div, abs_of_pos hD, div_le_one hD]
  exact hN

private theorem pcValue_meas {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    {Ω : Type} [MeasurableSpace Ω] (h : Ω → Spin (Torus d L) → ℝ)
    (hh : ∀ σ, Measurable (fun e => h e σ)) :
    Measurable (fun e => (∑ σ, F σ * Real.exp (h e σ)) / ∑ σ, Real.exp (h e σ)) := by
  have hexp : ∀ σ, Measurable (fun e => Real.exp (h e σ)) := fun σ => (hh σ).exp
  have hnum : Measurable (fun e => ∑ σ, F σ * Real.exp (h e σ)) :=
    Finset.measurable_sum Finset.univ (fun σ _ => (hexp σ).const_mul (F σ))
  have hden : Measurable (fun e => ∑ σ, Real.exp (h e σ)) :=
    Finset.measurable_sum Finset.univ (fun σ _ => hexp σ)
  exact hnum.div hden

public theorem PCValue : Parisi.PCValueStatement := by
  intro hH p d L B i F
  refine ⟨?_, ?_⟩
  · exact pcValue_meas F (fun e σ => (Parisi.Spatial.auxSpin p (Parisi.torusK d L)
      (Parisi.Spatial.amp d L i B)).hamiltonian e σ) (fun σ => hH p d L _ σ)
  · intro hF e
    exact pcValue_bound F (fun σ => (Parisi.Spatial.auxSpin p (Parisi.torusK d L)
      (Parisi.Spatial.amp d L i B)).hamiltonian e σ) hF

end Parisi.PinCoefficients.Proofs
