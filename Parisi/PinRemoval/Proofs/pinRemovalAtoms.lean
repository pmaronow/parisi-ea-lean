module
public import Parisi.PinRemoval.Statements.Limit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Parisi.PinRemoval.Proofs

private lemma allowed_sum_eq {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) (P : Finset V) :
    ∑ σ, PinRemoval.allowed P H σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Spin V => σ ∈ pinEvent P), Real.exp (H σ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  unfold PinRemoval.allowed
  by_cases h : σ ∈ pinEvent P <;> simp [h]

private lemma filter_coe_eq {V : Type} [Fintype V] [DecidableEq V] (P : Finset V) :
    (↑(Finset.univ.filter (fun σ : Spin V => σ ∈ pinEvent P)) : Set (Spin V)) =
      pinEvent P := by
  ext σ
  simp

public theorem pinRemovalAtoms : Parisi.pinRemovalAtomsStatement := by
  unfold Parisi.pinRemovalAtomsStatement
  intro V inst1 inst2 H P hZ hsing hpos
  have hE := filter_coe_eq P
  have hA := allowed_sum_eq H P

  have hev : ((boltzmann H).toMeasure (pinEvent P)).toReal =
      (∑ σ ∈ Finset.univ.filter (fun σ : Spin V => σ ∈ pinEvent P), Real.exp (H σ)) /
        partition H := by
    have h := (sum_measureReal_singleton (μ := (boltzmann H).toMeasure)
      (Finset.univ.filter (fun σ : Spin V => σ ∈ pinEvent P)))
    rw [hE] at h
    change (boltzmann H).toMeasure.real (pinEvent P) = _
    rw [← h, Finset.sum_div]
    exact Finset.sum_congr rfl (fun σ _ => hsing σ)

  have hEpos : 0 < ∑ σ, PinRemoval.allowed P H σ := by
    have h1 : 0 < ((boltzmann H).toMeasure (pinEvent P)).toReal :=
      ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    rw [hev] at h1
    rw [hA]
    exact (div_pos_iff_of_pos_right hZ).mp h1
  have hEne : ∑ σ ∈ Finset.univ.filter (fun σ : Spin V => σ ∈ pinEvent P), Real.exp (H σ) ≠ 0 := by
    rw [← hA]
    exact hEpos.ne'

  have hpin : (pinned (boltzmann H) P).toMeasure =
      ProbabilityTheory.cond (boltzmann H).toMeasure (pinEvent P) := by
    simp only [pinned, hpos.ne', ↓reduceDIte]
    rfl
  refine ⟨hEpos, ?_⟩
  funext σ
  rw [hpin]
  unfold PinRemoval.normed
  rw [hA, measureReal_def, cond_apply' (measurableSet_singleton σ), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  by_cases hσ : σ ∈ pinEvent P
  · have hs : pinEvent P ∩ {σ} = {σ} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hσ)
    have hsig : ((boltzmann H).toMeasure {σ}).toReal = Real.exp (H σ) / partition H := hsing σ
    rw [hs, hev, hsig]
    unfold PinRemoval.allowed
    simp only [hσ, ↓reduceIte]
    have hZne : partition H ≠ 0 := hZ.ne'
    field_simp
  · have hs : pinEvent P ∩ {σ} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hxs
      subst hxs
      exact hσ hx
    rw [hs, measure_empty, ENNReal.toReal_zero, mul_zero]
    unfold PinRemoval.allowed
    simp only [hσ, ↓reduceIte, zero_div]

end Parisi.PinRemoval.Proofs
