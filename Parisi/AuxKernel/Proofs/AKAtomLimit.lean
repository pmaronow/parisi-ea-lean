module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

open Filter Topology
open scoped Classical

private lemma tendsto_pinRatio {V : Type} [Fintype V] [DecidableEq V]
    (P : Set (Spin V)) (σ : Spin V) (hP : ∃ s, s ∈ P)
    (J : ℕ → Spin V → ℝ) (H : Spin V → ℝ)
    (hJ : ∀ s, Tendsto (fun n => J n s) atTop (𝓝 (H s))) :
    Tendsto (fun n => (if σ ∈ P then Real.exp (J n σ) else 0) /
        ∑ s, if s ∈ P then Real.exp (J n s) else 0)
      atTop (𝓝 ((if σ ∈ P then Real.exp (H σ) else 0) /
        ∑ s, if s ∈ P then Real.exp (H s) else 0)) := by
  have hden : Tendsto (fun n => ∑ s, if s ∈ P then Real.exp (J n s) else 0) atTop
      (𝓝 (∑ s, if s ∈ P then Real.exp (H s) else 0)) := by
    apply tendsto_finsetSum
    intro s _
    by_cases hs : s ∈ P
    · simp only [hs, ↓reduceIte]
      exact (Real.continuous_exp.tendsto _).comp (hJ s)
    · simp only [hs, ↓reduceIte]
      exact tendsto_const_nhds
  have hpos : 0 < ∑ s, if s ∈ P then Real.exp (H s) else 0 := by
    obtain ⟨s0, hs0⟩ := hP
    apply Finset.sum_pos'
    · intro s _
      by_cases hs : s ∈ P
      · simp only [hs, ↓reduceIte]
        exact (Real.exp_pos _).le
      · simp only [hs, ↓reduceIte, le_refl]
    · refine ⟨s0, Finset.mem_univ _, ?_⟩
      simp only [hs0, ↓reduceIte]
      exact Real.exp_pos _
  by_cases hσ : σ ∈ P
  · simp only [hσ, ↓reduceIte]
    exact Filter.Tendsto.div ((Real.continuous_exp.tendsto _).comp (hJ σ)) hden hpos.ne'
  · simp only [hσ, ↓reduceIte, zero_div]
    exact tendsto_const_nhds

public theorem AKAtomLimit : Parisi.AKAtomLimitStatement := by
  intro V _ _ B H J hJ hformula σ
  have hP : ∃ s : Spin V, s ∈ Parisi.pinEvent B := by
    refine ⟨fun _ => true, ?_⟩
    simp [Parisi.pinEvent]
  simp only [hformula]
  exact tendsto_pinRatio (Parisi.pinEvent B) σ hP J H hJ

end Parisi.AuxKernel.Proofs
