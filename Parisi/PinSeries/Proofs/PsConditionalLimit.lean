module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open Parisi MeasureTheory Filter Set Topology
open scoped Classical

variable {d : Dim} {L : Side}

private lemma pin_real_sum (G : PsLaw d L) (B : Finset (Torus d L)) :
    G.toMeasure.real (pinEvent B) =
      ∑ σ ∈ Finset.univ.filter (fun σ : PsSpin d L => σ ∈ pinEvent B), G.toMeasure.real {σ} := by
  have hS : pinEvent B = ↑(Finset.univ.filter (fun σ : PsSpin d L => σ ∈ pinEvent B)) := by
    ext σ
    simp
  rw [sum_measureReal_singleton]
  exact congrArg (fun s => G.toMeasure.real s) hS

private lemma pin_ne_zero (G : PsLaw d L) (B : Finset (Torus d L))
    (hG : 0 < G.toMeasure.real (pinEvent B)) : G.toMeasure (pinEvent B) ≠ 0 := by
  intro h
  have h0 : G.toMeasure.real (pinEvent B) = 0 := by
    simp [measureReal_def, h]
  linarith

private lemma pinned_atom (G : PsLaw d L) (B : Finset (Torus d L)) (σ : PsSpin d L)
    (hG : 0 < G.toMeasure.real (pinEvent B)) :
    (pinned G B).toMeasure.real {σ} =
      if σ ∈ pinEvent B then G.toMeasure.real {σ} / G.toMeasure.real (pinEvent B) else 0 := by
  have hne : G.toMeasure (pinEvent B) ≠ 0 := pin_ne_zero G B hG
  have hpin : pinned G B =
      ⟨ProbabilityTheory.cond G.toMeasure (pinEvent B), ProbabilityTheory.cond_isProbabilityMeasure hne⟩ := by
    unfold pinned
    simp only [hne, ↓reduceDIte]
    rfl
  have hms : MeasurableSet (pinEvent B) := (Set.toFinite _).measurableSet
  have hc : (pinned G B).toMeasure.real {σ} =
      (ProbabilityTheory.cond G.toMeasure (pinEvent B)).real {σ} := by
    rw [hpin]
    rfl
  rw [hc]
  simp only [measureReal_def]
  rw [ProbabilityTheory.cond_apply hms]
  split_ifs with hσ
  · have hinter : pinEvent B ∩ {σ} = {σ} := Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hσ)
    rw [hinter, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  · have hinter : pinEvent B ∩ {σ} = ∅ := by
      ext τ
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hτ rfl
      exact hσ hτ
    rw [hinter, measure_empty, mul_zero, ENNReal.toReal_zero]

public theorem PsConditionalLimit : Parisi.PsConditionalLimitStatement := by
  intro d L G H B hG hpos
  have hmass : Tendsto (fun r => (G r).toMeasure.real (pinEvent B)) atTop
      (𝓝 (H.toMeasure.real (pinEvent B))) := by
    have h := tendsto_finsetSum (Finset.univ.filter (fun σ : PsSpin d L => σ ∈ pinEvent B))
      (fun σ _ => hG σ)
    rw [pin_real_sum H B]
    exact Tendsto.congr (fun r => (pin_real_sum (G r) B).symm) h
  refine ⟨hmass, ?_⟩
  have hev : ∀ᶠ r in atTop, 0 < (G r).toMeasure.real (pinEvent B) :=
    (tendsto_order.1 hmass).1 0 hpos
  have hHne : H.toMeasure.real (pinEvent B) ≠ 0 := hpos.ne'
  intro σ
  by_cases hσ : σ ∈ pinEvent B
  · have hlim : Tendsto (fun r => (G r).toMeasure.real {σ} / (G r).toMeasure.real (pinEvent B)) atTop
        (𝓝 (H.toMeasure.real {σ} / H.toMeasure.real (pinEvent B))) :=
      (hG σ).div hmass hHne
    rw [pinned_atom H B σ hpos]
    simp only [hσ, ↓reduceIte]
    exact hlim.congr' (hev.mono fun r hr => by simp only [pinned_atom (G r) B σ hr, hσ, ↓reduceIte])
  · have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    rw [pinned_atom H B σ hpos]
    simp only [hσ, ↓reduceIte]
    exact hlim.congr' (hev.mono fun r hr => by simp only [pinned_atom (G r) B σ hr, hσ, ↓reduceIte])

end Parisi.PinSeries.Proofs
