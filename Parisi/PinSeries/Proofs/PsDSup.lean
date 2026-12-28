module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

open MeasureTheory Parisi Parisi.Spatial

private lemma first_abs_of_first {d : Dim} {L : Side} {n : ℕ} {U : Test d L}
    (h : First n U) : First n (fun σ => |U σ|) := by
  intro σ τ hστ
  simp only [h σ τ hστ]

private lemma psEval_abs_le {d : Dim} {L : Side} (G : Law (Spin (Torus d L)))
    (U : Test d L) (M : ℝ) (hM : ∀ σ, |U σ| ≤ M)
    (hI : Integrable U (replicas G).toMeasure) :
    psEval G (fun σ => |U σ|) ≤ M := by
  unfold psEval
  have hIa : Integrable (fun σ => |U σ|) (replicas G).toMeasure := hI.abs
  calc ∫ σ, |U σ| ∂(replicas G).toMeasure
      ≤ ∫ _σ, M ∂(replicas G).toMeasure :=
        integral_mono hIa (integrable_const M) (fun σ => hM σ)
    _ = M := by simp

public theorem PsDSup : Parisi.PsDSupStatement := by
  intro hTest hAmb d L n U hU
  obtain ⟨-, ⟨M, hM0, hMb⟩, hI, -⟩ := hTest d L n U hU
  obtain ⟨hprob, -, hIntAmb⟩ := hAmb d L
  have : IsProbabilityMeasure (ambient d L) := hprob
  refine ⟨M, hM0, ?_⟩
  intro p i x s θ
  show ∫ ω, psEval ((auxSpin p (swappedProfile x s θ) (amp d L i ∅)).conditionPlus ∅ ω)
      (fun σ => |U σ|) ∂(ambient d L) ≤ M
  have hInt := hIntAmb p (swappedProfile x s θ) (amp d L i ∅) ∅ n
    (fun σ => |U σ|) (first_abs_of_first hU)
  calc ∫ ω, psEval ((auxSpin p (swappedProfile x s θ) (amp d L i ∅)).conditionPlus ∅ ω)
        (fun σ => |U σ|) ∂(ambient d L)
      ≤ ∫ _ω, M ∂(ambient d L) :=
        integral_mono hInt (integrable_const M)
          (fun ω => psEval_abs_le _ U M hMb (hI _))
    _ = M := by simp

end Parisi.PinSeries.Proofs
